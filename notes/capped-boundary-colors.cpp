#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <string>
#include <vector>

bool canonical(const std::vector<int>& colors) {
    const int n = static_cast<int>(colors.size());
    for (int direction : {1,-1}) {
        for (int offset = 0; offset < n; ++offset) {
            std::array<int,3> labels{-1,-1,-1};
            int next=0;
            int index=offset;
            for (int i=0;i<n;++i) {
                int& label=labels[colors[index]];
                if (label<0)
                    label=next++;
                if (label<colors[i])
                    return false;
                if (label>colors[i])
                    break;
                index+=direction;
                if (index==n)
                    index=0;
                else if (index<0)
                    index=n-1;
            }
        }
    }
    return true;
}

void enumerate(std::vector<int>& colors, std::array<int,3>& counts, int position) {
    if (position==static_cast<int>(colors.size())) {
        if (colors.back()==colors.front() || *std::min_element(counts.begin(),counts.end())<3)
            return;
        if (canonical(colors)) {
            for (int c:colors)
                std::cout<<c;
            std::cout<<'\n';
        }
        return;
    }
    for (int c=0;c<3;++c) {
        if (c==colors[position-1])
            continue;
        colors[position]=c;
        ++counts[c];
        enumerate(colors,counts,position+1);
        --counts[c];
    }
}

int main(int argc, char** argv) {
    assert(argc==2);
    const int n=std::stoi(argv[1]);
    assert(n>=2);
    std::vector<int> colors(n);
    colors[1]=1;
    std::array<int,3> counts{1,1,0};
    enumerate(colors,counts,2);
}
