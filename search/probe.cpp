// Search for a few transversals witnessing an empty common intersection.
// Input is a 30x30 matrix of space-separated, zero-based symbols. Each
// output line lists the columns of one transversal in ascending row order.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <random>
#include <vector>

constexpr int N = 30;
using Grid = std::array<std::array<int, N>, N>;
using Perm = std::array<int, N>;

struct Entry {
    int row;
    int col;
    int symbol;
};

struct Probe {
    Grid grid{}, delta{};
    std::array<int, N> maxima{};
    std::vector<int> special;
    std::array<std::vector<Entry>, 3 * N> options;
    int limit;
    int nodes = 0;
    std::mt19937 rng;
    Perm result{};

    explicit Probe(int budget, unsigned seed) : limit(budget), rng(seed) {}

    bool readSquare() {
        int maxSum = 0, minSum = 0;
        for (int r = 0; r < N; ++r) {
            for (int c = 0; c < N; ++c) {
                if (!(std::cin >> grid[r][c]) || grid[r][c] < 0 || grid[r][c] >= N)
                    return false;
                delta[r][c] = (grid[r][c] - r - c + 3*N + N/2) % N - N/2;
            }
            auto bounds = std::minmax_element(delta[r].begin(), delta[r].end());
            minSum += *bounds.first;
            maxSum += maxima[r] = *bounds.second;
            if (std::count(delta[r].begin(), delta[r].end(), maxima[r]) == 1)
                special.push_back(r);
        }
        return maxSum == 16 && minSum > -15 && special.size() >= 3;
    }

    void prepare(int omittedRow, int excludedCell) {
        nodes = 0;
        for (auto& column : options) column.clear();
        for (int r = 0; r < N; ++r) {
            for (int c = 0; c < N; ++c) {
                int required = maxima[r] - (r == omittedRow);
                if (delta[r][c] != required || N*r + c == excludedCell) continue;
                Entry e{r, c, grid[r][c]};
                options[r].push_back(e);
                options[N + c].push_back(e);
                options[2*N + e.symbol].push_back(e);
            }
        }
        for (auto& column : options) std::shuffle(column.begin(), column.end(), rng);
    }

    bool dfs(uint32_t rows, uint32_t cols, uint32_t symbols) {
        if (rows == ((1u << N) - 1)) return true;
        if (++nodes > limit) return false;
        int best = -1;
        int minSize = N + 1;
        const uint32_t used[] = {rows, cols, symbols};
        auto allowed = [&](const Entry& e) {
            return !(rows & (1u << e.row)) && !(cols & (1u << e.col))
                && !(symbols & (1u << e.symbol));
        };
        for (int j = 0; j < 3*N; ++j) {
            if (used[j/N] & (1u << (j % N))) continue;
            int count = 0;
            for (const Entry& e : options[j]) {
                if (allowed(e)) ++count;
                if (count >= minSize) break;
            }
            if (count == 0) return false;
            if (count < minSize) {
                minSize = count;
                best = j;
                if (minSize == 1) break;
            }
        }
        for (const Entry& e : options[best]) {
            if (!allowed(e)) continue;
            result[e.row] = e.col;
            if (dfs(rows | (1u << e.row), cols | (1u << e.col),
                    symbols | (1u << e.symbol))) return true;
            if (nodes > limit) break;
        }
        return false;
    }
};

int main(int argc, char** argv) {
    Probe search(argc > 1 ? std::atoi(argv[1]) : 50000,
                 argc > 2 ? std::atoi(argv[2]) : 376131);
    if (!search.readSquare()) {
        std::cerr << "Invalid matrix input or unexpected row bounds.\n";
        return 2;
    }
    std::vector<Perm> witnesses;
    auto findOne = [&](int omit, int excluded) {
        search.prepare(omit, excluded);
        if (!search.dfs(0, 0, 0)) return false;
        witnesses.push_back(search.result);
        return true;
    };
    for (int r : search.special) {
        if (!findOne(r, -1)) return 1;
    }
    // The first three witnesses can share an incidental cell. Try explicitly
    // excluding every surviving cell over all possible deficit rows.
    for (int r = 0; r < N; ++r) {
        int c = witnesses.front()[r];
        bool shared = std::all_of(witnesses.begin(), witnesses.end(),
                                  [&](const Perm& perm) { return perm[r] == c; });
        if (!shared) continue;
        bool found = false;
        for (int omit = 0; omit < N && !found; ++omit)
            found = findOne(omit, N*r + c);
        if (!found) return 1;
    }
    for (const auto& perm : witnesses) {
        for (int i = 0; i < N; ++i) std::cout << (i ? " " : "") << perm[i];
        std::cout << '\n';
    }
}
