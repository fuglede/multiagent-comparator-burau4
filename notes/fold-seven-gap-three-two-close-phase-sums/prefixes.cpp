#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>

struct Coefficient {
    uint16_t exponent;
    int8_t value;
};

struct Polynomial {
    std::array<Coefficient,20> terms{};
    int size=0;
    int degree() const { return terms[size-1].exponent; }
    void append(int exponent, int value) {
        assert(value && size<20);
        terms[size++]={static_cast<uint16_t>(exponent),static_cast<int8_t>(value)};
    }
    void append_key(std::string& key) const {
        key.push_back(static_cast<char>(size));
        for (int i=0;i<size;++i) {
            key.push_back(static_cast<char>(terms[i].exponent & 255));
            key.push_back(static_cast<char>(terms[i].exponent >> 8));
            key.push_back(static_cast<char>(terms[i].value));
        }
    }
};

struct State {
    Polynomial a,b;
    int used;
};

std::string key(const Polynomial& a,const Polynomial& b) {
    std::string value;
    value.reserve(2+3*(a.size+b.size));
    a.append_key(value);
    b.append_key(value);
    return value;
}

Polynomial read_polynomial() {
    int n; std::cin>>n;
    Polynomial p;
    for (int i=0;i<n;++i) {
        int value; std::cin>>value;
        if (value) p.append(i,value);
    }
    return p;
}

int convolution(const State& state,int exponent) {
    int i=1,j=state.b.size-1, value=0;
    while (i<state.a.size && j>0) {
        auto a=state.a.terms[i],b=state.b.terms[j];
        int sum=a.exponent+b.exponent;
        if (sum<exponent) ++i;
        else if (sum>exponent) --j;
        else {
            value+=a.value*b.value;
            ++i;
            --j;
        }
    }
    return value;
}

struct PairTests {
    int product_degree;
    std::unordered_map<std::string,int> threshold;
};

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    int k,sign,length,weight,target_count,test_count;
    while (std::cin>>k>>sign>>length>>weight>>target_count>>test_count) {
        std::vector<int> target(target_count);
        for (auto& value:target) std::cin>>value;
        std::vector<PairTests> tests(test_count);
        for (auto& group:tests) {
            int count; std::cin>>group.product_degree>>count;
            for (int i=0;i<count;++i) {
                int quiet; std::cin>>quiet;
                auto a=read_polynomial();
                auto b=read_polynomial();
                group.threshold.emplace(key(a,b),quiet);
            }
        }
        State base{};
        base.a.append(0,1); base.b.append(0,target.front()); base.used=2;
        std::vector<State> states{base}, extended;
        size_t maximum=1;
        int index=1;
        for (;index<length && !states.empty();++index) {
            extended.clear();
            int want=index<target_count?target[index]:0;
            for (const auto& state:states) {
                const int residual=want-convolution(state,index);
                const int remaining=weight-state.used;
                for (int x=-5;x<=5;++x) {
                    const int y=residual-target.front()*x;
                    const int cost=x*x+y*y;
                    if (cost>remaining) continue;
                    State child=state;
                    if (x) child.a.append(index,x);
                    if (y) child.b.append(index,y);
                    child.used+=cost;
                    bool keep=true;
                    for (const auto& group:tests) {
                        if (child.a.degree()+child.b.degree()!=group.product_degree) continue;
                        auto it=group.threshold.find(key(child.a,child.b));
                        if (it!=group.threshold.end() && index-std::max(child.a.degree(),child.b.degree())>=it->second) {
                            keep=false;
                            break;
                        }
                    }
                    if (keep) extended.push_back(child);
                }
            }
            states.swap(extended);
            maximum=std::max(maximum,states.size());
            if (maximum>2000000) break;
        }
        std::cout<<k<<' '<<sign<<' '<<index<<' '<<states.size()<<' '<<maximum<<std::endl;
    }
}
