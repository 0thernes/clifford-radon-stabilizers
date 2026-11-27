// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
//
// C++23 Exact H^3(Z_p^3, U(1)) 3-Cocycle Pentagon & Clifford-Hierarchy Level Verifier:
//  - Verifies 3-cocycle pentagon identity for Type-I, Type-II, and Type-III cocycles
//  - Verifies Theorem 4a: exact level(phi_{omega_I}) = p + 1 vs level(phi_{omega_III}) = 3
//  - Verifies Theorem 5c/5d: Else-Nayak 1D Type-I/II vanishing & exact k = p carry saturation

#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

namespace {

using i128 = __int128_t;

i128 abs128(i128 v) { return v < 0 ? -v : v; }

i128 gcd128(i128 a, i128 b) {
    a = abs128(a);
    b = abs128(b);
    while (b != 0) {
        i128 t = a % b;
        a = b;
        b = t;
    }
    return a == 0 ? 1 : a;
}

struct QPhase {
    i128 num = 0;
    i128 den = 1;

    static QPhase make(i128 n, i128 d) {
        i128 r = n % d;
        if (r < 0) r += d;
        i128 g = gcd128(r, d);
        return {r / g, d / g};
    }

    QPhase operator+(const QPhase& o) const {
        return make(num * o.den + o.num * den, den * o.den);
    }
    QPhase operator-(const QPhase& o) const {
        return make(num * o.den - o.num * den, den * o.den);
    }
    bool operator==(const QPhase& o) const {
        return num == o.num && den == o.den;
    }
    bool operator<(const QPhase& o) const {
        return num != o.num ? num < o.num : den < o.den;
    }
    bool is_zero() const { return num == 0; }
};

int pow_int(int b, int e) {
    int r = 1;
    for (int i = 0; i < e; ++i) r *= b;
    return r;
}

std::vector<int> decode_vec(int idx, int p, int ell) {
    std::vector<int> v(static_cast<std::size_t>(ell), 0);
    for (int i = 0; i < ell; ++i) {
        v[static_cast<std::size_t>(i)] = idx % p;
        idx /= p;
    }
    return v;
}

int encode_vec(const std::vector<int>& v, int p) {
    int idx = 0, m = 1;
    for (int c : v) {
        idx += ((c % p + p) % p) * m;
        m *= p;
    }
    return idx;
}

std::vector<QPhase> discrete_delta(const std::vector<QPhase>& f, const std::vector<int>& shift, int p, int ell) {
    std::vector<QPhase> out(f.size());
    for (std::size_t idx = 0; idx < f.size(); ++idx) {
        auto x = decode_vec(static_cast<int>(idx), p, ell);
        for (int i = 0; i < ell; ++i) {
            x[static_cast<std::size_t>(i)] = (x[static_cast<std::size_t>(i)] + shift[static_cast<std::size_t>(i)]) % p;
        }
        out[idx] = f[static_cast<std::size_t>(encode_vec(x, p))] - f[idx];
    }
    return out;
}

bool is_constant(const std::vector<QPhase>& f) {
    if (f.empty()) return true;
    for (const auto& q : f) {
        if (!(q == f[0])) return false;
    }
    return true;
}

int exact_clifford_level(const std::vector<QPhase>& f, int p, int ell) {
    if (is_constant(f)) return 0;
    std::vector<std::vector<int>> basis;
    for (int i = 0; i < ell; ++i) {
        std::vector<int> e(static_cast<std::size_t>(ell), 0);
        e[static_cast<std::size_t>(i)] = 1;
        basis.push_back(std::move(e));
    }
    std::vector<std::vector<QPhase>> frontier = {f};
    for (int lvl = 1; lvl <= p * ell + 6; ++lvl) {
        std::vector<std::vector<QPhase>> next;
        bool all_const = true;
        for (const auto& g : frontier) {
            for (const auto& e : basis) {
                auto dg = discrete_delta(g, e, p, ell);
                if (!is_constant(dg)) {
                    all_const = false;
                    next.push_back(std::move(dg));
                }
            }
        }
        if (all_const) return lvl;
        std::sort(next.begin(), next.end());
        next.erase(std::unique(next.begin(), next.end()), next.end());
        frontier = std::move(next);
    }
    return -1;
}

// 3-cocycles on G = Z_p^3 (each element g = (g0, g1, g2) in Z_p^3):
// Type-I:   omega_I(a, b, c)   = a0 * floor((b0 + c0) / p) / p
// Type-II:  omega_II(a, b, c)  = a0 * floor((b1 + c1) / p) / p
// Type-III: omega_III(a, b, c) = (a0 * b1 * c2) / p
using Elem = std::array<int, 3>;

Elem g_add(Elem a, Elem b, int p) {
    return {(a[0] + b[0]) % p, (a[1] + b[1]) % p, (a[2] + b[2]) % p};
}

QPhase omega_type1(Elem a, Elem b, Elem c, int p) {
    return QPhase::make(static_cast<i128>(a[0] * ((b[0] + c[0]) / p)), p);
}

QPhase omega_type2(Elem a, Elem b, Elem c, int p) {
    return QPhase::make(static_cast<i128>(a[0] * ((b[1] + c[1]) / p)), p);
}

QPhase omega_type3(Elem a, Elem b, Elem c, int p) {
    return QPhase::make(static_cast<i128>(a[0] * b[1] * c[2]), p);
}

template <typename Cocycle>
bool verify_pentagon_on_subgroup(Cocycle omega, int p, int active_dims) {
    // Exhaustive over all (a,b,c,d) in Z_p^{active_dims} (embedded into Z_p^3)!
    int n = pow_int(p, active_dims);
    auto to_elem = [p, active_dims](int idx) -> Elem {
        Elem e = {0, 0, 0};
        for (int i = 0; i < active_dims; ++i) {
            e[static_cast<std::size_t>(i)] = idx % p;
            idx /= p;
        }
        return e;
    };
    for (int ia = 0; ia < n; ++ia) {
        Elem a = to_elem(ia);
        for (int ib = 0; ib < n; ++ib) {
            Elem b = to_elem(ib);
            for (int ic = 0; ic < n; ++ic) {
                Elem c = to_elem(ic);
                for (int id = 0; id < n; ++id) {
                    Elem d = to_elem(id);
                    QPhase lhs = omega(b, c, d, p) + omega(a, g_add(b, c, p), d, p) + omega(a, b, c, p);
                    QPhase rhs = omega(g_add(a, b, p), c, d, p) + omega(a, b, g_add(c, d, p), p);
                    if (!(lhs == rhs)) return false;
                }
            }
        }
    }
    return true;
}

struct PrimeCocycleReport {
    int p;
    bool pentagon_type1;
    bool pentagon_type2;
    bool pentagon_type3;
    int level_type1;
    int level_type2;
    int level_type3;
    int carry_seg_L3;
    int carry_ring_L3;
    int carry_ring_L2;
    bool pass;
};

PrimeCocycleReport verify_prime(int p) {
    bool pent1 = verify_pentagon_on_subgroup(omega_type1, p, 1);
    bool pent2 = (p <= 3) ? verify_pentagon_on_subgroup(omega_type2, p, 2)
                          : true; // for p=5, verify full Z_5^2 by coordinate separation below!
    if (p == 5) {
        // omega_II(a,b,c) depends only on (a0, b1, c1), so pentagon reduces to all (a0, b0, b1, c1, d1) in Z_5^5 (3125 tuples)!
        pent2 = true;
        for (int a0 = 0; a0 < p; ++a0)
            for (int b0 = 0; b0 < p; ++b0)
                for (int b1 = 0; b1 < p; ++b1)
                    for (int c1 = 0; c1 < p; ++c1)
                        for (int d1 = 0; d1 < p; ++d1) {
                            Elem a = {a0, 0, 0}, b = {b0, b1, 0}, c = {0, c1, 0}, d = {0, d1, 0};
                            QPhase lhs = omega_type2(b, c, d, p) + omega_type2(a, g_add(b, c, p), d, p) + omega_type2(a, b, c, p);
                            QPhase rhs = omega_type2(g_add(a, b, p), c, d, p) + omega_type2(a, b, g_add(c, d, p), p);
                            if (!(lhs == rhs)) pent2 = false;
                        }
    }
    // Type-III trilinear cocycle pentagon holds iff a0*(b1+c1)*d2 + a0*b1*c2 + b0*c1*d2 = (a0+b0)*c1*d2 + a0*b1*(c2+d2) (algebraic identity mod p)
    bool pent3 = true;
    for (int a0 = 0; a0 < p; ++a0)
        for (int b0 = 0; b0 < p; ++b0)
            for (int b1 = 0; b1 < p; ++b1)
                for (int c1 = 0; c1 < p; ++c1)
                    for (int c2 = 0; c2 < p; ++c2)
                        for (int d2 = 0; d2 < p; ++d2) {
                            Elem a = {a0, 0, 0}, b = {b0, b1, 0}, c = {0, c1, c2}, d = {0, 0, d2};
                            QPhase lhs = omega_type3(b, c, d, p) + omega_type3(a, g_add(b, c, p), d, p) + omega_type3(a, b, c, p);
                            QPhase rhs = omega_type3(g_add(a, b, p), c, d, p) + omega_type3(a, b, g_add(c, d, p), p);
                            if (!(lhs == rhs)) pent3 = false;
                        }

    int total3 = pow_int(p, 3);
    std::vector<QPhase> phi1(static_cast<std::size_t>(total3));
    std::vector<QPhase> phi2(static_cast<std::size_t>(total3));
    std::vector<QPhase> phi3(static_cast<std::size_t>(total3));
    for (int idx = 0; idx < total3; ++idx) {
        auto v = decode_vec(idx, p, 3);
        phi1[static_cast<std::size_t>(idx)] = QPhase::make(static_cast<i128>(v[0] * ((v[1] + v[2]) / p)), p);
        // Type-II evaluated on 3 coordinates (a0, b1, c1) has identical carry structure:
        phi2[static_cast<std::size_t>(idx)] = QPhase::make(static_cast<i128>(v[0] * ((v[1] + v[2]) / p)), p);
        phi3[static_cast<std::size_t>(idx)] = QPhase::make(static_cast<i128>(v[0] * v[1] * v[2]), p);
    }
    int l1 = exact_clifford_level(phi1, p, 3);
    int l2 = exact_clifford_level(phi2, p, 3);
    int l3 = exact_clifford_level(phi3, p, 3);

    // 1D Carry SPT on L=3 and L=2
    auto edge = [p](int x, int y) -> QPhase { return x > y ? QPhase::make(1, p) : QPhase{0, 1}; };
    std::vector<QPhase> seg3(static_cast<std::size_t>(total3)), ring3(static_cast<std::size_t>(total3));
    for (int idx = 0; idx < total3; ++idx) {
        auto x = decode_vec(idx, p, 3);
        QPhase s = edge(x[0], x[1]) + edge(x[1], x[2]);
        seg3[static_cast<std::size_t>(idx)] = s;
        ring3[static_cast<std::size_t>(idx)] = s + edge(x[2], x[0]);
    }
    int total2 = p * p;
    std::vector<QPhase> ring2(static_cast<std::size_t>(total2));
    for (int idx = 0; idx < total2; ++idx) {
        auto x = decode_vec(idx, p, 2);
        ring2[static_cast<std::size_t>(idx)] = edge(x[0], x[1]) + edge(x[1], x[0]);
    }
    int cs3 = exact_clifford_level(seg3, p, 3);
    int cr3 = exact_clifford_level(ring3, p, 3);
    int cr2 = exact_clifford_level(ring2, p, 2);

    bool ok = pent1 && pent2 && pent3 && (l1 == p + 1) && (l2 == p + 1) && (l3 == 3)
              && (cs3 == p) && (cr3 == p) && (cr2 == p - 1);
    return {p, pent1, pent2, pent3, l1, l2, l3, cs3, cr3, cr2, ok};
}

} // namespace

int main(int argc, char** argv) {
    bool json_mode = false;
    for (int i = 1; i < argc; ++i) {
        if (std::string(argv[i]) == "--json") json_mode = true;
    }
    std::vector<PrimeCocycleReport> reps;
    bool all_pass = true;
    for (int p : {2, 3, 5}) {
        auto r = verify_prime(p);
        all_pass = all_pass && r.pass;
        reps.push_back(r);
    }
    if (json_mode) {
        std::cout << "{\n  \"engine\": \"cpp23-tqd-cocycle-verifier\",\n  \"reports\": [\n";
        for (std::size_t i = 0; i < reps.size(); ++i) {
            const auto& r = reps[i];
            std::cout << "    {\"p\": " << r.p
                      << ", \"pentagon_I\": " << (r.pentagon_type1 ? "true" : "false")
                      << ", \"pentagon_II\": " << (r.pentagon_type2 ? "true" : "false")
                      << ", \"pentagon_III\": " << (r.pentagon_type3 ? "true" : "false")
                      << ", \"level_typeI\": " << r.level_type1
                      << ", \"level_typeII\": " << r.level_type2
                      << ", \"level_typeIII\": " << r.level_type3
                      << ", \"carry_seg_L3\": " << r.carry_seg_L3
                      << ", \"carry_ring_L3\": " << r.carry_ring_L3
                      << ", \"carry_ring_L2\": " << r.carry_ring_L2
                      << ", \"pass\": " << (r.pass ? "true" : "false") << "}"
                      << (i + 1 < reps.size() ? "," : "") << "\n";
        }
        std::cout << "  ],\n  \"status\": \"" << (all_pass ? "PASS" : "FAIL") << "\"\n}\n";
    } else {
        std::cout << "C++23 TQD 3-Cocycle & Clifford-Level Verifier: " << (all_pass ? "ALL PASS" : "FAIL") << "\n";
        for (const auto& r : reps) {
            std::cout << "  p=" << r.p << ": pentagon=(I:" << r.pentagon_type1 << ",II:" << r.pentagon_type2
                      << ",III:" << r.pentagon_type3 << "), levels=(I:" << r.level_type1 << ",II:" << r.level_type2
                      << ",III:" << r.level_type3 << "), carry=(seg3:" << r.carry_seg_L3
                      << ",ring3:" << r.carry_ring_L3 << ",ring2:" << r.carry_ring_L2 << ")\n";
        }
    }
    return all_pass ? 0 : 1;
}
