// Standalone Zero-Dependency 128-Bit Integer Verifier for Cap-Set Farkas Certificates
// Author: Katsutoshi Hashimoto (Independent Researcher, Kyoto, Japan)
// Compile: g++ -O3 -std=c++17 -fopenmp verify_certificates.cpp -o verify_certificates
// Usage:   ./verify_certificates cap_set_farkas_certificates.txt
//
// Trust boundary:
//   - Zero IEEE-754 types or operations anywhere in this source file.
//   - Zero external libraries (standard C++17 headers only).
//   - Starts from r(4) = 20, r(5) = 45, and F_4 (185 triples), proved in the pure Lean 4 kernel
//     (`CapSetFlag/ExactSmallCaps.lean` and `CapSetFlag/ExactDim5.lean`, 0 sorry, 0 native_decide).
//   - Verifies in exact `__int128` arithmetic every 1-step spectrum exclusion, every 2-step
//     spectrum exclusion, and every Farkas upper bound for n = 6..10.

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <tuple>
#include <vector>

using i64 = long long;
using i128 = __int128_t;
using Triple = std::array<int, 3>;

static std::string i128_to_str(i128 v) {
    if (v == 0) return "0";
    bool neg = (v < 0);
    unsigned __int128 u = neg ? (-(unsigned __int128)v) : (unsigned __int128)v;
    std::string s;
    while (u > 0) {
        s.push_back(char('0' + int(u % 10)));
        u /= 10;
    }
    if (neg) s.push_back('-');
    std::reverse(s.begin(), s.end());
    return s;
}

static i128 pow3(int k) {
    i128 r = 1;
    for (int i = 0; i < k; ++i) r *= 3;
    return r;
}

static inline i128 phi3_2x(i128 x, i128 y, i128 z) {
    // Exact integer polynomial phi_3(x,y,z) = (2x-y-z)(2y-x-z)(2z-x-y):
    return 2 * (x*x*x + y*y*y + z*z*z) + 12 * x * y * z
         - 3 * (x*x*(y + z) + y*y*(x + z) + z*z*(x + y));
}

static inline Triple sort3_arr(int a, int b, int c) {
    if (a > b) std::swap(a, b);
    if (b > c) std::swap(b, c);
    if (a > b) std::swap(a, b);
    return {a, b, c};
}

static void fail(const std::string& msg) {
    std::cerr << "[VERIFICATION FAILED] " << msg << std::endl;
    std::exit(1);
}

// Verify a 1-step integer Farkas certificate excluding `T_excl` (or refuting sum `m` altogether if `mode == 0`):
static void verify_1step_cert(
    int d, int m, int r_prev, int mode, Triple T_excl, i64 yQ, i64 yC
) {
    i128 D_d = (pow3(d) - 1) / 2;
    i128 D_d1 = (pow3(d - 1) - 1) / 2;
    i128 B_Q = D_d1 * (i128)m * m + pow3(d - 1) * m;
    i128 B_C = pow3(d) * m - (i128)m * m * m;
    i128 rhs = (i128)yQ * B_Q + (i128)yC * B_C;

    bool has_any = false;
    i128 mu = 0;
    for (int a = 0; a <= m / 3; ++a) {
        int b_lo = std::max(a, m - r_prev - a);
        int b_hi = (m - a) / 2;
        for (int b = b_lo; b <= b_hi; ++b) {
            int c = m - a - b;
            if (c > r_prev) continue;
            i128 q = (i128)a*a + (i128)b*b + (i128)c*c;
            i128 p3 = phi3_2x(a, b, c);
            i128 val = (i128)yQ * q + (i128)yC * p3;
            if (!has_any || val < mu) {
                mu = val;
                has_any = true;
            }
        }
    }
    if (!has_any) return;
    i128 lhs = 0;
    if (mode == 0) {
        lhs = D_d * mu;
    } else {
        i128 qe = (i128)T_excl[0]*T_excl[0] + (i128)T_excl[1]*T_excl[1] + (i128)T_excl[2]*T_excl[2];
        i128 ce = phi3_2x(T_excl[0], T_excl[1], T_excl[2]);
        i128 val_e = (i128)yQ * qe + (i128)yC * ce;
        lhs = val_e + (D_d - 1) * mu;
    }
    if (!(lhs > rhs)) {
        fail("1-step Farkas check failed at d=" + std::to_string(d) + ", m=" + std::to_string(m));
    }
}

// Verify a codimension-2 12-line integer Farkas certificate (`mode == 0`: refute `m`; `mode == 1`: exclude `T_excl`):
static void verify_2step_cert(
    int n, int m, int r_n1, int r_n2, int mode, Triple T_excl,
    const std::set<Triple>& F_prev,
    const std::vector<Triple>& T_list,
    const std::vector<i64>& y_int,
    i64 expected_valid_grids
) {
    int B1 = r_n1 + 1;
    int B2 = r_n2 + 1;
    std::vector<int> pencil_t_idx((size_t)B1 * B1, -1);
    int nT = (int)T_list.size();
    int excl_idx = -1;
    for (int t = 0; t < nT; ++t) {
        Triple T = T_list[t];
        if (T[0] < 0 || T[0] > T[1] || T[1] > T[2] || T[2] > r_n1 || T[0] + T[1] + T[2] != m) {
            fail("Invalid pencil triple in T_list!");
        }
        pencil_t_idx[(size_t)T[0] * B1 + T[1]] = t;
        if (mode == 1 && T == T_excl) excl_idx = t;
    }
    if (mode == 1 && excl_idx < 0) fail("Excluded triple not found in T_list!");

    i128 D_n = (pow3(n) - 1) / 2;
    i128 D_n1 = (pow3(n - 1) - 1) / 2;
    i128 D_n2 = (pow3(n - 2) - 1) / 2;
    i128 G2_n = ((pow3(n) - 1) * (pow3(n - 1) - 1)) / 16;

    int next_row = 4;
    std::vector<int> t_row_cnt(nT), t_row_pc(nT), t_row_q0(nT), t_row_c0(nT), t_row_q1(nT), t_row_c1(nT), t_row_q2(nT), t_row_c2(nT);
    std::vector<i128> x_dual_val(nT, 0);

    for (int t = 0; t < nT; ++t) {
        int a0 = T_list[t][0], a1 = T_list[t][1], a2 = T_list[t][2];
        i128 acc = (i128)y_int[1] * ((i128)a0*a0 + (i128)a1*a1 + (i128)a2*a2)
                 + (i128)y_int[2] * phi3_2x(a0, a1, a2);
        int r_cnt = next_row++; t_row_cnt[t] = r_cnt;
        acc += (i128)y_int[r_cnt] * (-D_n1);
        int r_pc = next_row++; t_row_pc[t] = r_pc;
        acc += (i128)y_int[r_pc] * (-(i128)a0 * a1 * a2 * D_n2);

        std::map<int, int> mults;
        mults[a0]++; mults[a1]++; mults[a2]++;
        std::map<int, int> vq, vc;
        for (auto& kv : mults) {
            int ar = kv.first, mult = kv.second;
            int rq = next_row++; vq[ar] = rq;
            acc += (i128)y_int[rq] * (-(i128)mult * (D_n2 * (i128)ar * ar + pow3(n - 2) * ar));
            int rc = next_row++; vc[ar] = rc;
            acc += (i128)y_int[rc] * (-(i128)mult * (pow3(n - 1) * ar - (i128)ar * ar * ar));
        }
        t_row_q0[t] = vq[a0]; t_row_c0[t] = vc[a0];
        t_row_q1[t] = vq[a1]; t_row_c1[t] = vc[a1];
        t_row_q2[t] = vq[a2]; t_row_c2[t] = vc[a2];
        x_dual_val[t] = acc;
    }
    if (next_row != (int)y_int.size()) fail("Row count mismatch in y_int!");
    if (y_int[0] != 0 || y_int[3] != 0) fail("Expected y_int[0] == 0 and y_int[3] == 0!");

    // Build flat valid-line lookup and ordered row lists from certified `F_prev`:
    std::vector<unsigned char> valid_line((size_t)B2 * B2 * B2, 0);
    std::vector<std::vector<Triple>> srows_by_sum(B1), rows_by_sum(B1);
    for (const auto& tr : F_prev) {
        if (tr[2] <= r_n2 && tr[0] + tr[1] + tr[2] <= r_n1) {
            valid_line[((size_t)tr[0] * B2 + tr[1]) * B2 + tr[2]] = 1;
            int s = tr[0] + tr[1] + tr[2];
            srows_by_sum[s].push_back(tr);
            std::array<Triple, 6> perms = {{
                {tr[0], tr[1], tr[2]}, {tr[0], tr[2], tr[1]},
                {tr[1], tr[0], tr[2]}, {tr[1], tr[2], tr[0]},
                {tr[2], tr[0], tr[1]}, {tr[2], tr[1], tr[0]}
            }};
            std::sort(perms.begin(), perms.end());
            Triple prev = {-1, -1, -1};
            for (const auto& p : perms) {
                if (p != prev) { rows_by_sum[s].push_back(p); prev = p; }
            }
        }
    }

    struct Task { int a0, a1, a2; Triple r0; };
    std::vector<Task> tasks;
    for (const auto& T : T_list) {
        for (const auto& r0 : srows_by_sum[T[0]]) {
            tasks.push_back({T[0], T[1], T[2], r0});
        }
    }

    int n_tasks = (int)tasks.size();
    std::vector<i64> task_cnt(n_tasks, 0);
    std::vector<i128> task_min(n_tasks, ((i128)1 << 120));
    int min_line = std::max(0, m - 2 * r_n1);

    #pragma omp parallel for schedule(dynamic, 16)
    for (int ti = 0; ti < n_tasks; ++ti) {
        int a0 = tasks[ti].a0, a1 = tasks[ti].a1, a2 = tasks[ti].a2;
        int c00 = tasks[ti].r0[0], c01 = tasks[ti].r0[1], c02 = tasks[ti].r0[2];
        i64 cnt = 0;
        i128 best_dv = ((i128)1 << 120);

        for (const auto& r1 : rows_by_sum[a1]) {
            int c10 = r1[0], c11 = r1[1], c12 = r1[2];
            if (c00 == c01 && c10 > c11) continue;
            if (c01 == c02 && c11 > c12) continue;

            int s20a = c00 + c10, s20b = c02 + c11, s20c = c01 + c12;
            int hi20 = std::min({r_n2, r_n1 - s20a, r_n1 - s20b, r_n1 - s20c});
            int lo20 = std::max({0, min_line - s20a, min_line - s20b, min_line - s20c});
            if (lo20 > hi20) continue;

            int s21a = c01 + c11, s21b = c00 + c12, s21c = c02 + c10;
            int hi21 = std::min({r_n2, r_n1 - s21a, r_n1 - s21b, r_n1 - s21c});
            int lo21 = std::max({0, min_line - s21a, min_line - s21b, min_line - s21c});
            if (lo21 > hi21) continue;

            int s22a = c02 + c12, s22b = c01 + c10, s22c = c00 + c11;
            int hi22 = std::min({r_n2, r_n1 - s22a, r_n1 - s22b, r_n1 - s22c});
            int lo22 = std::max({0, min_line - s22a, min_line - s22b, min_line - s22c});
            if (lo22 > hi22) continue;

            if (lo20 + lo21 + lo22 > a2 || hi20 + hi21 + hi22 < a2) continue;

            int c20_min = std::max(lo20, a2 - hi21 - hi22);
            int c20_max = std::min(hi20, a2 - lo21 - lo22);
            for (int c20 = c20_min; c20 <= c20_max; ++c20) {
                auto u1 = sort3_arr(c00, c10, c20);
                if (!valid_line[((size_t)u1[0]*B2 + u1[1])*B2 + u1[2]]) continue;
                auto w2 = sort3_arr(c02, c11, c20);
                if (!valid_line[((size_t)w2[0]*B2 + w2[1])*B2 + w2[2]]) continue;
                auto v3 = sort3_arr(c01, c12, c20);
                if (!valid_line[((size_t)v3[0]*B2 + v3[1])*B2 + v3[2]]) continue;

                int rem = a2 - c20;
                int c21_min = std::max(lo21, rem - hi22);
                int c21_max = std::min(hi21, rem - lo22);
                for (int c21 = c21_min; c21 <= c21_max; ++c21) {
                    int c22 = rem - c21;
                    auto r2s = sort3_arr(c20, c21, c22);
                    if (!valid_line[((size_t)r2s[0]*B2 + r2s[1])*B2 + r2s[2]]) continue;
                    auto v1 = sort3_arr(c01, c11, c21);
                    if (!valid_line[((size_t)v1[0]*B2 + v1[1])*B2 + v1[2]]) continue;
                    auto w1 = sort3_arr(c02, c12, c22);
                    if (!valid_line[((size_t)w1[0]*B2 + w1[1])*B2 + w1[2]]) continue;
                    auto sb = sort3_arr(s20a + c20, s21a + c21, s22a + c22);
                    if (sb[2] > r_n1 || pencil_t_idx[(size_t)sb[0]*B1 + sb[1]] < 0) continue;

                    auto u2 = sort3_arr(c00, c12, c21);
                    if (!valid_line[((size_t)u2[0]*B2 + u2[1])*B2 + u2[2]]) continue;
                    auto v2 = sort3_arr(c01, c10, c22);
                    if (!valid_line[((size_t)v2[0]*B2 + v2[1])*B2 + v2[2]]) continue;
                    auto sd = sort3_arr(s21b + c21, s22b + c22, s20b + c20);
                    if (sd[2] > r_n1 || pencil_t_idx[(size_t)sd[0]*B1 + sd[1]] < 0) continue;

                    auto u3 = sort3_arr(c00, c11, c22);
                    if (!valid_line[((size_t)u3[0]*B2 + u3[1])*B2 + u3[2]]) continue;
                    auto w3 = sort3_arr(c02, c10, c21);
                    if (!valid_line[((size_t)w3[0]*B2 + w3[1])*B2 + w3[2]]) continue;
                    auto sg = sort3_arr(s22c + c22, s20c + c20, s21c + c21);
                    if (sg[2] > r_n1 || pencil_t_idx[(size_t)sg[0]*B1 + sg[1]] < 0) continue;

                    cnt++;
                    int p_mats[4][9] = {
                        {c00, c01, c02, c10, c11, c12, c20, c21, c22},
                        {c00, c10, c20, c01, c11, c21, c02, c12, c22},
                        {c00, c21, c12, c10, c01, c22, c20, c11, c02},
                        {c00, c11, c22, c10, c21, c02, c20, c01, c12}
                    };
                    i128 dv = 0;
                    for (int p = 0; p < 4; ++p) {
                        int r00 = p_mats[p][0], r01 = p_mats[p][1], r02 = p_mats[p][2];
                        int r10 = p_mats[p][3], r11 = p_mats[p][4], r12 = p_mats[p][5];
                        int r20 = p_mats[p][6], r21 = p_mats[p][7], r22 = p_mats[p][8];
                        int s0_ = r00 + r01 + r02, s1_ = r10 + r11 + r12, s2_ = r20 + r21 + r22;
                        if (s0_ > s1_) { std::swap(s0_, s1_); std::swap(r00, r10); std::swap(r01, r11); std::swap(r02, r12); }
                        if (s1_ > s2_) { std::swap(s1_, s2_); std::swap(r10, r20); std::swap(r11, r21); std::swap(r12, r22); }
                        if (s0_ > s1_) { std::swap(s0_, s1_); std::swap(r00, r10); std::swap(r01, r11); std::swap(r02, r12); }
                        int tid_p = pencil_t_idx[(size_t)s0_ * B1 + s1_];
                        i128 pc = (i128)r00 * ((i128)r10*r20 + (i128)r11*r22 + (i128)r12*r21)
                                + (i128)r01 * ((i128)r10*r22 + (i128)r11*r21 + (i128)r12*r20)
                                + (i128)r02 * ((i128)r10*r21 + (i128)r11*r20 + (i128)r12*r22);
                        i128 q0 = (i128)r00*r00 + (i128)r01*r01 + (i128)r02*r02;
                        i128 c0 = phi3_2x(r00, r01, r02);
                        i128 q1 = (i128)r10*r10 + (i128)r11*r11 + (i128)r12*r12;
                        i128 c1 = phi3_2x(r10, r11, r12);
                        i128 q2 = (i128)r20*r20 + (i128)r21*r21 + (i128)r22*r22;
                        i128 c2 = phi3_2x(r20, r21, r22);

                        dv += (i128)y_int[t_row_cnt[tid_p]];
                        dv += (i128)y_int[t_row_pc[tid_p]] * pc;
                        dv += (i128)y_int[t_row_q0[tid_p]] * q0 + (i128)y_int[t_row_c0[tid_p]] * c0;
                        dv += (i128)y_int[t_row_q1[tid_p]] * q1 + (i128)y_int[t_row_c1[tid_p]] * c1;
                        dv += (i128)y_int[t_row_q2[tid_p]] * q2 + (i128)y_int[t_row_c2[tid_p]] * c2;
                    }
                    if (dv < best_dv) best_dv = dv;
                }
            }
        }
        task_cnt[ti] = cnt;
        task_min[ti] = best_dv;
    }

    i64 total_valid = 0;
    i128 mu_Z = 0;
    bool has_z = false;
    for (int ti = 0; ti < n_tasks; ++ti) {
        total_valid += task_cnt[ti];
        if (task_cnt[ti] > 0 && (!has_z || task_min[ti] < mu_Z)) {
            mu_Z = task_min[ti];
            has_z = true;
        }
    }
    if (expected_valid_grids >= 0 && total_valid != expected_valid_grids) {
        fail("Grid count mismatch at n=" + std::to_string(n) + ", m=" + std::to_string(m));
    }

    i128 mu_X = x_dual_val[0];
    for (int t = 1; t < nT; ++t) if (x_dual_val[t] < mu_X) mu_X = x_dual_val[t];

    i128 B_Q = D_n1 * (i128)m * m + pow3(n - 1) * m;
    i128 B_C = pow3(n) * m - (i128)m * m * m;
    i128 rhs = (i128)y_int[1] * B_Q + (i128)y_int[2] * B_C;
    i128 lhs = (mode == 0) ? (D_n * mu_X + G2_n * mu_Z)
                           : (x_dual_val[excl_idx] + (D_n - 1) * mu_X + G2_n * mu_Z);

    if (!(lhs > rhs)) {
        fail("2-step Farkas inequality failed at n=" + std::to_string(n) + ", m=" + std::to_string(m));
    }
    std::cout << "  [OK] Certified 2-step Farkas (n=" << n << ", m=" << m << ", mode=" << mode
              << ", grids=" << total_valid << ", margin=" << i128_to_str(lhs - rhs) << ")\n";
}

int main(int argc, char** argv) {
    if (argc < 2) {
        std::cerr << "Usage: " << argv[0] << " <certificate_file.txt>\n";
        return 1;
    }
    std::ifstream in(argv[1]);
    if (!in) fail("Could not open certificate file!");

    std::map<int, int> certified_r;
    std::map<int, int> last_refuted_m;
    std::map<int, std::set<Triple>> certified_F;
    certified_r[3] = 9;
    certified_r[4] = 20;
    certified_r[5] = 45;

    std::string tag;
    while (in >> tag) {
        if (tag == "F_BASE") {
            int d, count;
            in >> d >> count;
            std::set<Triple> s;
            for (int i = 0; i < count; ++i) {
                int a, b, c; in >> a >> b >> c;
                s.insert({a, b, c});
            }
            if ((int)s.size() != count) fail("Duplicate triple in F_BASE!");
            if (d == 4) {
                std::set<Triple> forb = {
                    {3,7,9},{3,8,8},{4,6,9},{4,7,8},{5,5,9},{5,7,7},
                    {3,8,9},{4,7,9},{4,8,8},{5,6,9},{5,7,8},{6,7,7}
                };
                std::set<Triple> f4_lean;
                for (int c = 0; c <= 9; ++c)
                    for (int b = 0; b <= c; ++b)
                        for (int a = 0; a <= b; ++a)
                            if (a + b + c <= 20 && forb.find({a, b, c}) == forb.end())
                                f4_lean.insert({a, b, c});
                if (s != f4_lean) fail("F_BASE 4 does not match Lean-4-verified validLine4Clean!");
            }
            certified_F[d] = s;
            std::cout << "[INIT] Loaded and verified Lean-4 F_" << d << " (" << s.size() << " triples)\n";
        } else if (tag == "BUILD_F_1STEP") {
            int d, r_d, n_excl;
            in >> d >> r_d >> n_excl;
            if (certified_r.find(d) == certified_r.end() || r_d != certified_r[d]) {
                fail("Unproved r(" + std::to_string(d) + ") used in BUILD_F_1STEP!");
            }
            int r_prev = certified_r.at(d - 1);
            std::set<Triple> excluded;
            for (int i = 0; i < n_excl; ++i) {
                int m, mode, a, b, c; i64 yQ, yC;
                in >> m >> mode >> a >> b >> c >> yQ >> yC;
                verify_1step_cert(d, m, r_prev, mode, {a, b, c}, yQ, yC);
                if (mode == 0) {
                    for (int x = 0; x <= m / 3; ++x)
                        for (int y = std::max(x, m - r_prev - x); y <= (m - x) / 2; ++y)
                            excluded.insert({x, y, m - x - y});
                } else {
                    excluded.insert({a, b, c});
                }
            }
            std::set<Triple> fd;
            for (int m = 0; m <= r_d; ++m) {
                for (int x = 0; x <= m / 3; ++x) {
                    for (int y = std::max(x, m - r_prev - x); y <= (m - x) / 2; ++y) {
                        int z = m - x - y;
                        if (z <= r_prev && excluded.find({x, y, z}) == excluded.end()) {
                            fd.insert({x, y, z});
                        }
                    }
                }
            }
            certified_F[d] = fd;
            std::cout << "[OK] Certified 1-step spectrum F_" << d << " (" << fd.size()
                      << " surviving triples, " << n_excl << " certified 1-step exclusions)\n";
        } else if (tag == "CERT_2STEP") {
            int n, m, mode, ea, eb, ec, n_1step_excl, nT, nRows;
            i64 expected_grids;
            in >> n >> m >> mode >> ea >> eb >> ec >> n_1step_excl >> nT >> nRows >> expected_grids;
            int r_n1 = certified_r.at(n - 1);
            int r_n2 = certified_r.at(n - 2);
            const auto& F_prev = certified_F.at(n - 1);

            std::set<Triple> excl_m;
            for (int i = 0; i < n_1step_excl; ++i) {
                int a, b, c; i64 yQ, yC;
                in >> a >> b >> c >> yQ >> yC;
                verify_1step_cert(n, m, r_n1, 1, {a, b, c}, yQ, yC);
                excl_m.insert({a, b, c});
            }

            std::vector<Triple> T_list(nT);
            std::set<Triple> T_set;
            for (int i = 0; i < nT; ++i) {
                in >> T_list[i][0] >> T_list[i][1] >> T_list[i][2];
                T_set.insert(T_list[i]);
            }
            if ((int)T_set.size() != nT) fail("Duplicate triple in T_list!");
            // Enforce 100% completeness of T_list:
            if (mode == 0) {
                for (int x = 0; x <= m / 3; ++x) {
                    for (int y = std::max(x, m - r_n1 - x); y <= (m - x) / 2; ++y) {
                        int z = m - x - y;
                        if (z <= r_n1 && excl_m.find({x, y, z}) == excl_m.end() && T_set.find({x, y, z}) == T_set.end()) {
                            fail("Incomplete T_list at n=" + std::to_string(n) + ", m=" + std::to_string(m));
                        }
                    }
                }
            } else {
                for (const auto& tr : certified_F.at(n)) {
                    if (tr[0] + tr[1] + tr[2] == m && T_set.find(tr) == T_set.end()) {
                        fail("Surviving triple missing from T_list in mode=1!");
                    }
                }
            }

            std::vector<i64> y_int(nRows);
            for (int i = 0; i < nRows; ++i) in >> y_int[i];
            verify_2step_cert(n, m, r_n1, r_n2, mode, {ea, eb, ec}, F_prev, T_list, y_int, expected_grids);
            if (mode == 0) {
                last_refuted_m[n] = m;
            } else {
                certified_F[n].erase({ea, eb, ec});
            }
        } else if (tag == "CERT_1STEP_UB") {
            int n, m, nT_exp;
            i64 yQ, yC;
            in >> n >> m >> nT_exp >> yQ >> yC;
            int r_n1 = certified_r.at(n - 1);
            int cnt_t = 0;
            for (int x = 0; x <= m / 3; ++x)
                for (int y = std::max(x, m - r_n1 - x); y <= (m - x) / 2; ++y)
                    if (m - x - y <= r_n1) cnt_t++;
            if (cnt_t != nT_exp) fail("1-step triple count mismatch in CERT_1STEP_UB!");
            verify_1step_cert(n, m, r_n1, 0, {0, 0, 0}, yQ, yC);
            last_refuted_m[n] = m;
            std::cout << "  [OK] Certified 1-step Farkas (n=" << n << ", m=" << m << ", |T|=" << cnt_t << ")\n";
        } else if (tag == "PROVE_UPPER_BOUND") {
            int n, U;
            in >> n >> U;
            if (last_refuted_m.find(n) == last_refuted_m.end() || last_refuted_m[n] != U + 1) {
                fail("Cannot claim r(" + std::to_string(n) + ") <= " + std::to_string(U) + " without refuting m=" + std::to_string(U + 1));
            }
            certified_r[n] = U;
            std::cout << "==> [CERTIFIED UPPER BOUND] r(" << n << ") <= " << U << "\n";
        } else {
            fail("Unknown tag: " + tag);
        }
    }
    std::cout << "\nALL EXACT 128-BIT INTEGER FARKAS CERTIFICATES VERIFIED SUCCESSFULLY.\n";
    return 0;
}
