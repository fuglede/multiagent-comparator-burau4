#include "jet_common.hpp"

std::array<Matrix,cols> compute_first_jet(const std::vector<Factor>& word,
                                          const std::vector<Matrix>& prefix) {
    std::vector<Matrix> suffix(word.size()+1);
    suffix.back()=identity();
    for (int i=word.size()-1;i>=0;--i)
        suffix[i]=multiply(word[i].value,suffix[i+1]);
    const Matrix Tprime=turn(true);
    std::array<Matrix,cols> derivative{};
    for (std::size_t i=0;i<word.size();++i) {
        const Factor& factor=word[i];
        if (factor.kind==Kind::axis) continue;
        Matrix partial=factor.kind==Kind::reflection?Tprime:diagonal(factor.exponent,true);
        Matrix composed=multiply(multiply(prefix[i],partial),suffix[i+1]);
        if (factor.kind==Kind::reflection) {
            accumulate(derivative[unknowns],composed);
        } else {
            accumulate(derivative[factor.parameter], composed, factor.sign);
        }
    }
    for (Matrix& value : derivative) {
        Matrix left=multiply(value,prefix.back());
        accumulate(left,multiply(prefix.back(),value));
        value=left;
    }
    return derivative;
}

struct LinearSystem {
    std::array<ExactRow,unknowns> basis{};
    int rank=0;
    bool consistent=true;

    void push(ExactRow row) {
        if (!consistent) return;
        for (int k=0;k<unknowns;++k) {
            if (row[k]==0) continue;
            if (basis[k][k]==0) {
                basis[k]=std::move(row);
                ++rank;
                return;
            }
            mpz_class left=row[k],right=basis[k][k];
            for (int j=k;j<cols;++j) row[j]=right*row[j]-left*basis[k][j];
            reduce_content(row, k + 1);
        }
        if (row[unknowns]!=0) consistent=false;
    }

    std::array<Expression,unknowns> solve() const {
        std::array<Expression,unknowns> output{};
        for (int k=unknowns-1;k>=0;--k) {
            if (basis[k][k]==0) {
                output[k][k]=1;
                continue;
            }
            output[k][unknowns]=-Rational(basis[k][unknowns]);
            for (int j=k+1;j<unknowns;++j)
                if (basis[k][j]!=0)
                    for (int m=j;m<cols;++m)
                        output[k][m]-=Rational(basis[k][j])*output[j][m];
            for (int m=k+1;m<cols;++m) output[k][m]/=Rational(basis[k][k]);
        }
        return output;
    }
};

bool is_constant(const Expression& e) {
    for (int i=0;i<unknowns;++i) if (e[i]!=0) return false;
    return true;
}

void emit(const Parameters& p, const std::array<Expression,unknowns>& solution) {
    for (int x:p) std::cout<<x<<' ';
    std::cout<<"->";
    for (const auto& row:solution) {
        std::cout<<" [";
        for (const auto& term:row) std::cout<<term<<' ';
        std::cout<<']';
    }
    std::cout<<'\n';
}

int main(int argc,char** argv) {
    if (argc != 2) return 1;
    std::ifstream file(argv[1]);
    if (!file) return 1;
    std::map<std::pair<std::string,int>, std::uint64_t> counts;
    std::string line;
    std::uint64_t input=0;
    while (std::getline(file,line)) {
        Parameters profile{};
        std::istringstream parser(line);
        for (int& x : profile) if (!(parser >> x) || x < 0 || x >= order) return 1;
        ++input;
        const auto word=factors(profile);
        std::vector<Matrix> prefix(word.size()+1);
        prefix[0]=identity();
        for (std::size_t i=0;i<word.size();++i)
            prefix[i+1]=multiply(prefix[i],word[i].value);
        Matrix square=multiply(prefix.back(),prefix.back());
        accumulate(square,identity(),-1);
        if (square != Matrix{}) {
            ++counts[{"field_only",0}];
            continue;
        }
        const auto jets=compute_first_jet(word,prefix);
        LinearSystem system;
        for (int r=0;r<3;++r)
            for (int c=0;c<3;++c)
                for (int i=0;i<order;++i) {
                    ExactRow row;
                    for (int k=0;k<cols;++k)
                        row[k]=jets[k][r][c][i];
                    system.push(std::move(row));
                }
        if (!system.consistent) {
            ++counts[{"affine_inconsistent",system.rank}];
            continue;
        }
        const auto solution=system.solve();
        bool obstruction=false;
        for (int k=0;k<unknowns;++k) {
            if (!is_constant(solution[k])) continue;
            Rational value=solution[k][unknowns];
            if (k == 0 && value == 0) {
                ++counts[{"forces_zero",system.rank}];
                obstruction=true;
                break;
            }
            if (value.get_den()!=1 || (value.get_num()-profile[k])%order!=0) {
                ++counts[{"residue_inconsistent",system.rank}];
                obstruction=true;
                break;
            }
        }
        if (obstruction) continue;
        ++counts[{"survives",system.rank}];
        emit(profile,solution);
    }
    std::cerr << "First derivative checked " << input << " profiles\n";
    for (const auto& [key, total] : counts)
        std::cerr << key.first << ' ' << key.second << ' ' << total << '\n';
    const decltype(counts) expected{
        {{"affine_inconsistent", 7}, 2},
        {{"affine_inconsistent", 8}, 11},
        {{"affine_inconsistent", 9}, 679},
        {{"affine_inconsistent", 10}, 1098},
        {{"forces_zero", 6}, 16806},
        {{"survives", 5}, 1},
        {{"survives", 10}, 4},
    };
    return input != 18601 || counts != expected;
}
