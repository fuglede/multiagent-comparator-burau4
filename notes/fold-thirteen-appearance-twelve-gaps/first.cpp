#include "jet_common.hpp"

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
            content_reduce(row,k+1);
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
    if (argc!=3 && argc!=4) return 1;
    const std::string shape_label(argv[1]);
    if (shape_label.size()!=arc_count) return 1;
    Shape shape;
    for (int i=0;i<arc_count;++i) shape[i]=shape_label[i]-'0';
    std::ifstream file(argv[2]);
    if (!file) return 1;
    const auto arcs=describe(shape);
    const auto canned=cache(arcs);
    std::vector<ExactRow> priors;
    if (argc==4) {
        std::ifstream constraints(argv[3]);
        if (!constraints) return 1;
        for (std::string row;std::getline(constraints,row);) {
            ExactRow data;
            std::istringstream tokens(row);
            for (mpz_class& number:data) if (!(tokens>>number)) return 1;
            priors.push_back(std::move(data));
        }
    }
    std::map<std::pair<std::string,int>, std::uint64_t> counts;
    std::string line;
    std::uint64_t input=0;
    while (std::getline(file,line)) {
        Parameters profile{};
        std::istringstream parser(line);
        for (int& x:profile) if (!(parser>>x) || x < 0 || x >= order) return 1;
        ++input;
        std::array<const ArcJet*,arc_count> selected{};
        std::array<Matrix,arc_count+1> prefix{},suffix{};
        prefix[0]=identity();
        suffix[arc_count]=identity();
        for (int i=0;i<arc_count;++i) {
            int index=0;
            for (int parameter:arcs[i].variables) index=order*index+profile[parameter];
            selected[i]=&canned[i][index];
            prefix[i+1]=multiply(prefix[i],selected[i]->value);
        }
        Matrix square=multiply(prefix.back(),prefix.back());
        accumulate(square,identity(),-1);
        if (square!=Matrix{}) {
            ++counts[{"field_only",0}];
            continue;
        }
        for (int i=arc_count-1;i>=0;--i) suffix[i]=multiply(selected[i]->value,suffix[i+1]);
        std::array<Matrix,cols> jets{};
        for (int i=0;i<arc_count;++i) {
            const auto& local=selected[i]->derivative;
            auto append=[&](int parameter) {
                Matrix left=multiply(prefix[i],local[parameter]);
                accumulate(jets[parameter],multiply(left,suffix[i+1]));
            };
            append(unknowns);
            for (int parameter:arcs[i].variables) append(parameter);
        }
        for (Matrix& jet:jets) {
            Matrix left=multiply(jet,prefix.back());
            accumulate(left,multiply(prefix.back(),jet));
            jet=left;
        }
        LinearSystem system;
        for (const auto& row:priors) system.push(row);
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
            if (k<interior_count && value==0) {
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
        if (palindromic_tail(arcs,solution)) {
            ++counts[{"palindromic_tail",system.rank}];
            continue;
        }
        ++counts[{"survives",system.rank}];
        emit(profile,solution);
    }
    std::cerr<<"Shape "<<argv[1]<<" scanned "<<input<<" profiles\n";
    for (const auto& [key,total]:counts)
        std::cerr<<key.first<<' '<<key.second<<' '<<total<<'\n';
    return 0;
}
