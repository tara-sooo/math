// ROUND-18. Read labels from verify_octagon_pairings.py.
// One material edge is one transfer. Its two flags are 2*e and 2*e+1.
// The graph of material edges and paired flags must be four circles.
#include <algorithm>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <utility>
#include <vector>

using namespace std;
constexpr int MAX_T = 36, Z = 2 * MAX_T;
using Id = unsigned char;
static_assert(Z < 256);

struct Pairing {
    Id angle[Z]{};  // inner angles of folds, indexed by flag
    Id flags[Z]{};  // pairs, then k survivors in circuit order
    Id gap[Z]{};    // width after each survivor
};

struct Circuit {
    vector<pair<int, int>> links; // (exterior vertex, signed link number)
    int n, target, flag[2*Z], slack[2*Z];
    int width[2*Z][2*Z], partner[2*Z][Z], degree[2*Z];
    pair<int, int> pending[Z+1];
    Pairing cur;
    vector<Pairing> match[Z+1];

    int size() const;
    void build(bool disk);
    void fill(int tasks, int z);
    void survivors(int a, int j, int last);
    void enumerate(int low, int high);
};

struct Test {
    int key, longer, llb, lower, square_side, chi[7];
    Circuit D, X, Y;
    int t, len[7], start[8], band[MAX_T], src[Z];
    int mate[Z], angle[Z], coef[Z], owner[MAX_T];
    long long stats[MAX_T+1][7]{};

    bool read();
    void lengths(int i, int left);
    void pairings();
    void check();
} inst;

bool Test::read() {
    if (!(cin >> key)) return false;
    cin >> longer >> llb >> lower >> square_side;
    for (int &v : chi) cin >> v;
    for (Circuit *c : {&D, &X, &Y}) {
        int n;
        cin >> n;
        c->links.resize(n);
        for (auto &[u, i] : c->links) cin >> u >> i;
    }
    assert(cin);
    return true;
}

int Circuit::size() const {
    int d = 0;
    for (auto link : links) d += inst.len[(abs(link.second)-1)/2];
    return d;
}

// Enumerate weak compositions of (t-12)/2. Bands 2,3 are the crosses.
void Test::lengths(int i, int left) {
    if (i < 7) {
        for (int j = (i == 6 ? left : 0); j <= left; ++j) {
            len[i] = (i == 2 || i == 3 ? 1 : 2) + 2*j;
            if (len[i] == 2 && !chi[i]) continue;
            lengths(i+1, left-j);
        }
        return;
    }
    if (square_side == 2 && !chi[3] && len[2] == 1 && len[3] == 1) return;
    for (int b = 4; b < 7; ++b)
        for (int c = 4; c < b; ++c)
            if (len[b] == 2 && len[c] == 2 && chi[b] == chi[c]) return;
    if (X.size() < lower || Y.size() < 8) return;
    if (longer && (len[1] < 4 || len[longer] <= len[1] ||
                   len[longer] < 4 + len[2] + len[3])) return;
    if (llb && len[0] < 6) return;
    int d = D.size();
    for (auto link : D.links)
        if (2 * len[(abs(link.second)-1)/2] > d) return;

    start[0] = 0;
    for (int b = 0; b < 7; ++b) {
        start[b+1] = start[b] + len[b];
        for (int e = start[b]; e < start[b+1]; ++e) band[e] = b;
    }
    assert(start[7] == t);
    ++stats[t][0];
    pairings();
}

// width[a][b] records the sector taken up while folding flags [a,b),
// including the two end gaps. A negative value denotes impossibility.
void Circuit::build(bool disk) {
    n = 0;
    for (auto [u, i] : links) {
        int link = abs(i)-1, b = link/2;
        for (int j = 0; j < inst.len[b]; ++j) {
            int e = inst.start[b] + (i > 0 ? j : inst.len[b]-1-j);
            flag[n] = 2*e + link%2;
            slack[n] = j ? 0 : (u < 8 ? 5 : (u < 12 ? 6 : 4));
            inst.src[flag[n]] = (u < 8) ^ (j%2);
            ++n;
        }
    }
    assert(n % 2 == 0 && n <= Z);
    for (int a = 0; a < n; ++a) {
        flag[n+a] = flag[a];
        slack[n+a] = slack[a];
    }
    if (disk) slack[n] = 0; // charge the starting gap only once
    int end = disk ? n : 2*n-1;
    for (int a = end; a >= 0; --a) {
        width[a][a] = slack[a];
        degree[a] = 0;
        for (int j = a+1; j+1 <= end && j < a+n; j += 2) {
            int w = 8 - width[a+1][j];
            if (w <= 0 || w >= 8) continue;
            int e = flag[a]/2, f = flag[j]/2;
            int x = inst.band[e], y = inst.band[f];
            if (e == f || (x == y && abs(e-f) == 1)) continue;
            // Two arms of one piece must fit in the octagon.
            int limit = x == 1 && y == 1 ? 1 : (x == 1 || y == 1 ? 2 : 4);
            if (min(w, 8-w) <= limit) partner[a][degree[a]++] = j;
        }
        for (int b = a+2; b <= end && b <= a+n; b += 2) {
            width[a][b] = -1;
            for (int p = 0; p < degree[a] && partner[a][p] < b; ++p) {
                int j = partner[a][p];
                if (width[j+1][b] < 0) continue;
                int total = slack[a] + 8 - width[a+1][j] + width[j+1][b];
                if (total <= 8) {
                    assert(width[a][b] < 0 || width[a][b] == total);
                    width[a][b] = total;
                }
            }
        }
    }
}

// Enumerate every split attaining the width, including nested folds.
// Restore the pending intervals on return to the previous recursion level.
void Circuit::fill(int tasks, int z) {
    while (tasks && pending[tasks-1].first == pending[tasks-1].second) --tasks;
    if (!tasks) {
        assert(z + target == n);
        match[target].push_back(cur);
        return;
    }
    auto [a, b] = pending[tasks-1];
    for (int p = 0; p < degree[a] && partner[a][p] < b; ++p) {
        int j = partner[a][p], w = 8 - width[a+1][j];
        if (width[j+1][b] < 0 || slack[a] + w + width[j+1][b] != width[a][b])
            continue;
        cur.flags[z] = flag[a];
        cur.flags[z+1] = flag[j];
        cur.angle[flag[a]] = cur.angle[flag[j]] = w;
        auto saved = pending[tasks];
        pending[tasks-1] = {j+1, b};
        pending[tasks] = {a+1, j};
        fill(tasks+1, z+2);
        pending[tasks] = saved;
        pending[tasks-1] = {a, b};
    }
}

// Choose j-th survivor at a, in increasing order. The last interval
// wraps around to the first survivor in the doubled array.
void Circuit::survivors(int a, int j, int last) {
    cur.flags[n-target+j] = flag[a];
    if (j == target-1) {
        int v = width[a+1][last];
        if (v >= 0 && v < 8) {
            cur.gap[j] = v;
            pending[j] = {a+1, last};
            fill(target, 0);
        }
        return;
    }
    for (int b = a+1; b <= n-(target-j-1); b += 2) {
        int v = width[a+1][b];
        if (v < 0 || v >= 8) continue;
        cur.gap[j] = v;
        pending[j] = {a+1, b};
        survivors(b, j+1, last);
    }
}

void Circuit::enumerate(int low, int high) {
    build(low == 0);
    for (target = low; target <= min(high, n); target += 2) {
        match[target].clear();
        if (target == 0) {
            if (width[0][n] == 8) {
                pending[0] = {0, n};
                fill(1, 0);
            }
        } else {
            if (this == &inst.Y && inst.X.match[target].empty()) continue;
            for (int a = 0; a <= n-target; ++a) survivors(a, 0, n+a);
        }
    }
}

// Pair the two cyclic words. After j steps the floor of the incoming
// sector is u + (-1)^j times the initial floor, which lies in [lo,hi].
bool core(const Pairing &x, const Pairing &y, int k, int r, int step) {
    int u = 0, lo = 0, hi = 7;
    auto a = x.flags + inst.X.n-k, b = y.flags + inst.Y.n-k;
    for (int j = 0; j < k; ++j) {
        if (a[j]/2 == b[r]/2) return false;
        int i = step == 1 ? r : (r+k-1)%k;
        int m = 7 - x.gap[j] - y.gap[i];
        if (j%2) {
            lo = max(lo, u-m);
            hi = min(hi, u);
        } else {
            lo = max(lo, -u);
            hi = min(hi, m-u);
        }
        if (hi < lo) return false;
        u = m-u;
        r = (r+k+step)%k;
    }
    return u == 0;
}

void Test::pairings() {
    D.enumerate(0, 0);
    if (D.match[0].empty()) return;
    ++stats[t][1];
    int upper = min(X.size(), Y.size());
    X.enumerate(6, upper);
    bool nonempty = false;
    for (int k = 6; k <= upper; k += 2)
        if (!X.match[k].empty()) nonempty = true;
    if (!nonempty) return;
    Y.enumerate(6, upper);

    auto assign = [&](int a, int b, int w, int slope) {
        mate[a] = b;
        mate[b] = a;
        angle[a] = angle[b] = w;
        coef[a] = coef[b] = slope;
    };
    auto folds = [&](const Pairing &p, int m) {
        for (int j = 0; j < m; j += 2)
            assign(p.flags[j], p.flags[j+1], p.angle[p.flags[j]], 0);
    };

    for (int k = 6; k <= upper; k += 2) {
        if (X.match[k].empty() || Y.match[k].empty()) continue;
        stats[t][2] += 1LL * D.match[0].size() * X.match[k].size() * Y.match[k].size() * k;
        for (const auto &d : D.match[0]) {
            folds(d, D.n);
            for (const auto &x : X.match[k]) {
                folds(x, X.n-k);
                for (const auto &y : Y.match[k]) {
                    folds(y, Y.n-k);
                    auto a = x.flags + X.n-k, b = y.flags + Y.n-k;
                    for (int r = 0; r < k; ++r) {
                        int step = src[a[0]] == src[b[r]] ? 1 : -1;
                        if (!core(x, y, k, r, step)) continue;
                        int h = r, w = 0;
                        for (int j = 0; j < k; ++j) {
                            int i = step == 1 ? h : (h+k-1)%k;
                            assign(a[j], b[h], w, 1-2*(j%2));
                            w = 8 - x.gap[j] - y.gap[i] - w;
                            h = (h+k+step)%k;
                        }
                        assert(w == 0);
                        check();
                    }
                }
            }
        }
    }
}

void Test::check() {
    // Alternate material edges (xor 1) and corner pairs (mate).
    int first[4], count = 0;
    fill_n(owner, t, -1);
    for (int e = 0; e < t; ++e) if (owner[e] < 0) {
        if (count == 4) return;
        int a = 2*e, m = 0;
        first[count] = a;
        do {
            assert(m < t && mate[mate[a]] == a);
            owner[a/2] = count;
            ++m;
            a = mate[a^1];
        } while (a != 2*e);
        if (m < 3) return;
        ++count;
    }
    if (count != 4) return;
    ++stats[t][3];
    for (int e = 1; e < t; ++e)
        if (band[e] == band[e-1] && owner[e] == owner[e-1]) return;

    for (const Circuit *r : {&X, &Y}) {
        int balance[4]{}, used = 0;
        for (auto link : r->links) {
            int i = link.second, b = (abs(i)-1)/2;
            for (int e = start[b]; e < start[b+1]; ++e) {
                int p = owner[e];
                used |= 1 << p;
                balance[p] += (i > 0 ? 1 : -1) * (b >= 4 ? -1 : 1)
                              * (1 - 2*((e-start[b])%2));
            }
        }
        if (used != 15 || balance[0] || balance[1] || balance[2] || balance[3]) return;
    }
    ++stats[t][4];

    // Close the second cross by reversing the first. Compare the even
    // parity vectors in F_2^4 with the two visible characters.
    int mask[7]{};
    for (int e = 0; e < t; ++e) mask[band[e]] ^= 1 << owner[e];
    mask[3] ^= mask[2];
    mask[2] = 0;
    for (int i = 0; i < 7; ++i)
        for (int j = 0; j < i; ++j)
            if ((mask[i] == mask[j]) != (chi[i] == chi[j])) return;
    ++stats[t][5];

    int turn[4]{}, slope[4]{};
    for (int a = 0; a < 2*t; ++a) if (a < mate[a]) {
        turn[owner[a/2]] += 4 - angle[a];
        slope[owner[a/2]] += coef[a];
    }
    for (int p = 0; p < 4; ++p)
        if (turn[p] != 8 || slope[p]) return;
    ++stats[t][6];

    // The Python verifier only needs the cyclic lists of the four pieces.
    // Each entry gives the starting flag and the angle at the far endpoint.
    cout << "P " << key << ' ' << t;
    for (int n : len) cout << ' ' << n;
    for (int a : first) {
        cout << " |";
        int f = a;
        do {
            cout << ' ' << f << ',' << angle[f^1] << ',' << coef[f^1];
            f = mate[f^1];
        } while (f != a);
    }
    cout << '\n';
}

int main(int argc, char **argv) {
    if (argc != 2) return 1;
    int limit = atoi(argv[1]);
    if (limit < 12 || limit > MAX_T || limit%2) return 1;
    int labels = 0;
    while (inst.read()) {
        ++labels;
        for (int t = 12; t <= limit; t += 2) {
            inst.t = t;
            inst.lengths(0, (t-12)/2);
        }
    }
    cout << "labels " << labels << '\n';
    for (int t = 12; t <= limit; t += 2) {
        cout << t;
        for (long long v : inst.stats[t]) cout << ' ' << v;
        cout << '\n';
    }
}
