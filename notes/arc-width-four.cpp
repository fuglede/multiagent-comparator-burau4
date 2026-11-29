#include <algorithm>
#include <iostream>
#include <numeric>
#include <stdexcept>

struct Weights {
    int a, b, c, d, h;
};

bool eligible(const Weights& w, int intersections) {
    const auto [a,b,c,d,h] = w;
    const int k = a+b-h;
    return std::min({a,b,c,d,h,k,2*b-k,2*a-k,c+d-h,c-d+h,-c+d+h}) >= 0
        && std::gcd(std::gcd(a,b),std::gcd(c,d)) == 1
        && (a+b)/2-std::min(b,k) == intersections
        && d < h && (b+h < a+c || b < c)
        && (a+c < b+h || a+c < 2*h || a+b+c < 3*h || b+c < 2*h)
        && c < h && b+d < a+h && d < a && (a+b < d+h || b < d);
}

struct Rotation {
    int cut, period, shift;

    bool fixed(int x) const { return x < cut || x >= period+cut; }

    int move(int x) const {
        if (fixed(x)) {
            return x;
        }
        int moved = x-cut+shift;
        if (moved >= period) {
            moved -= period;
        }
        return moved+cut;
    }
};

void test(const Weights& w, int n, int band) {
    if (!eligible(w,n)) {
        return;
    }
    const auto [a,b,c,d,h] = w;
    const int k = a+b-h, left = std::min(k,2*b-k), right = c+d-h;
    if ((left == 0)+(right == 0) != 1 || std::max(left,right) != band) {
        return;
    }
    const Rotation L{left/2,h-left,(k <= b ? a-k : k-b)%(h-left)};
    const Rotation R{right/2,h-right,(c-right)%(h-right)};
    const int start = (c-1)/2, finish = h-1-(d-1)/2;
    int x = start, value = 0, sign = 1, crossings = 0;
    for (int step=0; step<h/2; ++step) {
        const bool left_fixed = L.fixed(x);
        if (!left_fixed) {
            value += sign;
            ++crossings;
        }
        x = L.move(x);
        if (left_fixed || R.fixed(x)) {
            sign = -sign;
        }
        x = R.move(x);
        if (x == finish || x == start) {
            if (step+1 != h/2 || x != finish) {
                return;
            }
            break;
        }
    }
    if (x != finish) {
        return;
    }
    if (crossings != n) {
        throw std::logic_error("The half-cycle crossing count disagrees with the weights.");
    }
    if (value == 0) {
        std::cout << n << ' ' << band << ' ' << a << ' ' << b << ' ' << c << ' ' << d << ' ' << h
                  << ' ' << (left != 0) << '\n';
    }
}

int main(int argc, char** argv) {
    if (argc != 2) {
        std::cerr << "Supply the largest even intersection level.\n";
        return 1;
    }
    constexpr int band = 4;
    const int limit = std::stoi(argv[1]);
    for (int n=2; n<=limit; n+=2) {
        const int h=2*n;
        for (int c=band+1; c<h; c+=2) {
            const int d=h+band-c;
            for (int b=2; b<h; b+=2) {
                test({h-b,b,c,d,h},n,band);
                test({h+b,b,c,d,h},n,band);
            }
        }
        const int extended=h+band;
        for (int c=1; c<extended; c+=2) {
            const int d=extended-c;
            for (int b=band; b<extended; b+=2) {
                test({extended+band-b,b,c,d,extended},n,band);
                if (b != band) {
                    test({extended+b-band,b,c,d,extended},n,band);
                }
            }
        }
    }
}
