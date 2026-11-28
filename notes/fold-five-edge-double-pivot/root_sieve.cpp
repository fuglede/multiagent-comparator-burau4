#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>

namespace {
#ifndef SIEVE_ORDER
#define SIEVE_ORDER 6
#endif
constexpr int Order = SIEVE_ORDER;
static_assert(Order == 6 || Order == 10);
constexpr int P = Order == 6 ? 1009 : 101;
constexpr int Variables = 5;
using Row = std::array<int, 3>;
using Matrix = std::array<Row, 3>;
using State = std::array<Row, 4>;
using Tokens = std::array<int, 10>;

int mod(int n) { n %= P; return n < 0 ? n + P : n; }

int power(int a, int n) {
    int result = 1;
    while (n != 0) {
        if (n & 1) result = result * a % P;
        a = a * a % P;
        n /= 2;
    }
    return result;
}

Row multiply(Row row, const Matrix& matrix) {
    Row result{};
    for (int j = 0; j < 3; ++j)
        for (int i = 0; i < 3; ++i) result[j] += row[i] * matrix[i][j];
    for (int& x : result) x %= P;
    return result;
}

Matrix multiply(const Matrix& a, const Matrix& b) {
    Matrix result{};
    for (int i = 0; i < 3; ++i) result[i] = multiply(a[i], b);
    return result;
}

struct Tables {
    std::array<Matrix, 2> stable{};
    std::array<std::array<Matrix, Order>, 2> vertex{};
};

Tables at_parameter(int t) {
    int ti = power(t, P-2), s = mod(t+ti), p = mod(s-1), q = mod(1-t);
    int sbq = mod(s*(1-ti)), mp = mod(-p);
    Matrix b{{{0,p,sbq},{1,0,0},{0,q,mp}}};
    Matrix bi{{{0,1,0},{p,0,sbq},{q,0,mp}}};
    Matrix identity{{{1,0,0},{0,1,0},{0,0,1}}};
    if (multiply(b,bi) != identity || multiply(bi,b) != identity)
        throw std::logic_error("Invalid stable-letter inverses.");
    Tables tables;
    tables.stable = {bi,b};
    for (int n = 0; n < Order; ++n) {
        Matrix a{{{power(mod(-ti),n),0,0},{0,power(mod(-t),n),0},{0,0,1}}};
        tables.vertex[0][n] = a;
        tables.vertex[1][n] = multiply(multiply(bi,a),b);
    }
    return tables;
}

class Search {
public:
    Search() {
        int z = 2;
        if constexpr (Order == 6) {
            while (z < P && power(z, 3) != 1) ++z;
            if (z == P) throw std::logic_error("No primitive third root.");
            const int zi = power(z, P - 2);
            tables_ = {at_parameter(z), at_parameter(zi), at_parameter(mod(-z)), at_parameter(mod(-zi))};
        } else {
            while (z < P && power(z, 5) != 1) ++z;
            if (z == P) throw std::logic_error("No primitive fifth root.");
            for (int i = 0; i < 4; ++i) tables_[i] = at_parameter(power(z, i + 1));
        }
    }

    void run(int id, const Tokens& tokens) {
        id_ = id;
        tokens_ = tokens;
        State start{};
        start.fill({1,0,0});
        auto old = visited_;
        visit(0,0,start);
        if (visited_-old != Order * Order * Order * Order * Order) throw std::logic_error("Incorrect residue coverage.");
        ++shapes_;
    }

    void report() const {
        std::cerr << "shapes " << shapes_ << " residues " << visited_ << " survivors " << survivors_ << '\n';
    }

private:
    void visit(int position, int used, State state) {
        while (position < static_cast<int>(tokens_.size()) && tokens_[position] < 2) {
            int index = tokens_[position] == 1 ? 1 : 0;
            for (int i = 0; i < 4; ++i) state[i] = multiply(state[i], tables_[i].stable[index]);
            ++position;
        }
        if (position == static_cast<int>(tokens_.size())) {
            ++visited_;
            if (used != Variables) throw std::logic_error("Wrong number of vertex powers.");
            for (int i = 0; i < 4; ++i) if (state[i][0] != 0) return;
            ++survivors_;
            std::cout << id_;
            for (int n : residues_) std::cout << ' ' << n;
            std::cout << '\n';
            return;
        }
        int generator = tokens_[position]-2;
        for (int n = 0; n < Order; ++n) {
            State next{};
            residues_[used] = n;
            for (int i = 0; i < 4; ++i) next[i] = multiply(state[i], tables_[i].vertex[generator][n]);
            visit(position+1,used+1,next);
        }
    }

    std::array<Tables,4> tables_{};
    Tokens tokens_{};
    std::array<int,Variables> residues_{};
    int id_{};
    std::uint64_t shapes_{},visited_{},survivors_{};
};
} // namespace

int main() {
    try {
        Search search;
        int id;
        Tokens tokens;
        while (std::cin >> id) {
            for (int& token : tokens) {
                if (!(std::cin >> token) || (token != -1 && token != 1 && token != 2 && token != 3))
                    throw std::logic_error("Invalid shape row.");
            }
            search.run(id,tokens);
        }
        search.report();
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
