#include <array>
#include <atomic>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <mutex>
#include <stdexcept>
#include <string>
#include <thread>
#include <vector>

namespace {

using Residue = std::uint32_t;
using Vector = std::array<Residue,3>;
using Matrix = std::array<Vector,3>;
constexpr std::array<int,13> first_word{3,3,4,3,2,1,-3,4,3,2,-1,-1,4};
constexpr std::array<int,16> second_word{1,1,-2,4,1,-3,2,-4,3,1,4,1,-2,-4,-4,3};
constexpr std::array<int,4> inverse_letter{1,0,3,2};
constexpr char spelling[] = "aAbB";

int rotate_letter(int letter,int shift) {
    return (letter<0 ? -1 : 1)*(1+(std::abs(letter)-1+shift)%4);
}

struct Pairing {
    explicit Pairing(int shift)
        : first(rotate_letter(3,shift)),second(rotate_letter(2,shift)) {
        const auto append=[&](int letter) {
            const auto rotated=rotate_letter(letter,shift);
            if (!relative.empty() && relative.back()==-rotated) relative.pop_back();
            else relative.push_back(rotated);
        };
        for (auto i=first_word.rbegin();i!=first_word.rend();++i) append(-*i);
        for (int letter : second_word) append(letter);
    }
    int first,second;
    std::vector<int> relative;
};

template<Residue prime>
struct Screen {
    struct State {
        Vector axis;
        Vector functional;
    };

    explicit Screen(Residue t) : inverse_t(power(t,prime-2)) {
        rank_part={Vector{prime-1-t,1,0},Vector{t,prime-1-t,1},Vector{0,t,prime-1-t}};
        const Matrix identity{Vector{1,0,0},Vector{0,1,0},Vector{0,0,1}};
        std::array<Matrix,3> ordinary=rank_part_matrices(identity,false);
        auto inverse=rank_part_matrices(identity,true);
        fold[0]=multiply(ordinary[2],inverse[0]);
        fold[1]=multiply(ordinary[0],inverse[2]);
        fold[2]=multiply(multiply(ordinary[1],fold[0]),inverse[1]);
        fold[3]=multiply(multiply(ordinary[1],fold[1]),inverse[1]);
    }

    static Residue power(Residue value,Residue exponent) {
        Residue result=1;
        while (exponent) {
            if (exponent&1) result=std::uint64_t(result)*value%prime;
            value=std::uint64_t(value)*value%prime;
            exponent>>=1;
        }
        return result;
    }

    static Residue dot(const Vector& a,const Vector& b) {
        return (std::uint64_t(a[0])*b[0]+std::uint64_t(a[1])*b[1]+std::uint64_t(a[2])*b[2])%prime;
    }

    static Vector column(const Matrix& m,int index) {
        return {m[0][index],m[1][index],m[2][index]};
    }

    static Matrix multiply(const Matrix& a,const Matrix& b) {
        Matrix result;
        for (int i=0;i<3;++i) for (int j=0;j<3;++j) result[i][j]=dot(a[i],column(b,j));
        return result;
    }

    std::array<Matrix,3> rank_part_matrices(const Matrix& identity,bool inverse) const {
        std::array<Matrix,3> output{identity,identity,identity};
        for (int i=0;i<3;++i) for(int j=0;j<3;++j) {
            const auto part = inverse ? std::uint64_t(rank_part[i][j])*inverse_t%prime : rank_part[i][j];
            output[i][i][j]=(part+identity[i][j])%prime;
        }
        return output;
    }

    State initial() const { return {Vector{0,1,0},rank_part[1]}; }

    State prepend(const State& state, int letter) const {
        const auto& forward=fold[letter];
        const auto& backward=fold[inverse_letter[letter]];
        return {{dot(forward[0],state.axis),dot(forward[1],state.axis),dot(forward[2],state.axis)},
                {dot(state.functional,column(backward,0)),dot(state.functional,column(backward,1)),
                 dot(state.functional,column(backward,2))}};
    }

    State from_word(const std::vector<int>& reverse_word) const {
        auto state=initial();
        for (int letter : reverse_word) state=prepend(state,letter);
        return state;
    }

    char test(const State& state,const Pairing& test) const {
        Vector value{};
        if (test.second==4) value=state.axis;
        else value[test.second-1]=1;
        for(auto i=test.relative.rbegin();i!=test.relative.rend();++i) {
            const int index=std::abs(*i)-1;
            if (index==3) {
                auto scale=dot(state.functional,value);
                if (*i<0) scale=std::uint64_t(scale)*inverse_t%prime;
                for (int j=0;j<3;++j)
                    value[j]=(value[j]+std::uint64_t(scale)*state.axis[j])%prime;
            } else {
                auto scale=dot(rank_part[index],value);
                if (*i<0) scale=std::uint64_t(scale)*inverse_t%prime;
                value[index]=(value[index]+scale)%prime;
            }
        }
        const auto& covector=test.first==4 ? state.functional : rank_part[test.first-1];
        if (dot(covector,value)==0) return 'O';
        auto axis=state.axis;
        if (test.first!=4) {
            axis={};
            axis[test.first-1]=1;
        }
        if (std::uint64_t(value[0])*axis[1]%prime==std::uint64_t(value[1])*axis[0]%prime
             && std::uint64_t(value[0])*axis[2]%prime==std::uint64_t(value[2])*axis[0]%prime
             && std::uint64_t(value[1])*axis[2]%prime==std::uint64_t(value[2])*axis[1]%prime) return 'P';
        return 0;
    }

    Residue inverse_t;
    Matrix rank_part;
    std::array<Matrix,4> fold;
};

constexpr Residue first_prime=2147483647, second_prime=998244353;
using First=Screen<first_prime>;
using Second=Screen<second_prime>;

struct Search {
    Search(int minimum, int maximum) : minimum(minimum), bound(maximum) {}

    int minimum;
    int bound;
    First first{first_prime-2};
    Second second{37};
    std::array<Pairing,4> pairings{Pairing(0),Pairing(1),Pairing(2),Pairing(3)};
    std::mutex output;
    std::atomic<std::uint64_t> hits{0};

    void check(const First::State& state,const std::vector<int>& word) {
        for (int shift=0;shift<4;++shift) {
            const auto& pair=pairings[shift];
            const auto kind=first.test(state,pair);
            if (!kind || second.test(second.from_word(word),pair)!=kind) continue;
            ++hits;
            std::lock_guard lock(output);
            std::cout<<"candidate "<<shift<<' '<<kind<<' ';
            for (auto letter=word.rbegin();letter!=word.rend();++letter) std::cout<<spelling[*letter];
            if (word.empty()) std::cout<<'.';
            std::cout<<'\n'<<std::flush;
        }
    }

    std::uint64_t descend(const First::State& state,std::vector<int>& word) {
        if (word.size() >= static_cast<std::size_t>(minimum)) {
            check(state,word);
        }
        std::uint64_t visited=1;
        if (word.size()==std::size_t(bound)) return visited;
        for(int next=0;next<4;++next) {
            if (next==inverse_letter[word.back()]) continue;
            word.push_back(next);
            visited+=descend(first.prepend(state,next),word);
            word.pop_back();
        }
        return visited;
    }

    void run() {
        if (minimum == 0) check(first.initial(),{});
        std::array<std::uint64_t,4> counts{};
        std::vector<std::thread> workers;
        for(int letter=0;letter<4;++letter) {
            workers.emplace_back([&,letter] {
                std::vector<int> word{letter};
                counts[letter]=descend(first.prepend(first.initial(),letter),word);
                std::lock_guard lock(output);
                std::cerr<<"branch "<<spelling[letter]<<' '<<counts[letter]<<'\n';
            });
        }
        for(auto& worker:workers) worker.join();
        std::cerr<<"finished "<<minimum<<' '<<bound<<' '
                 <<1+counts[0]+counts[1]+counts[2]+counts[3]<<' '<<hits<<'\n';
    }
};

}  // namespace

int main(int argc,char** argv) {
    if (argc<2 || argc>3) throw std::invalid_argument("Supply maximum and optional minimum depth.");
    const int radius=std::stoi(argv[1]);
    const int minimum=argc==3 ? std::stoi(argv[2]) : 0;
    if (radius<1 || radius>20) throw std::invalid_argument("Use depths 1–20.");
    if (minimum<0 || minimum>radius) throw std::invalid_argument("Use an ordered depth interval.");
    Search search{minimum,radius};
    search.run();
}
