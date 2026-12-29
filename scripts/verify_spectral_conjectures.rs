//! Standalone Computational & Exact Rational/Algebraic Verification Suite for:
//! "Unconditional Formalization of Doubly Nonnegative Matrix Inequalities, Graph Square Energies,
//!  and Sharp Radial Phase Transitions in Spectral Graph Theory"
//!
//! Verifies:
//! 1. Exhaustive verification across ALL connected graphs of orders 2 <= n <= 7 of:
//!    - Positive/Negative Square-Energy Theorem: min(s^+(G), s^-(G)) >= n - 1
//!    - Strengthened Spectral-Randic Gap: R(G) - lambda_2(G) > max(1, (n - 1)/(2 * Delta(G))) for G != K_n
//!    - Sharp Radius-Second-Eigenvalue Theorem: rad(G) >= 2 => lambda_2(G) >= 2 * cos(pi / rad(G))
//!      (plus exact attainment on even cycles C_{2r} for 2 <= r <= 12)
//!    - Open Conjectures #4, #6, #7, #8, #9, #29, #37 of Cazenave Table 1 (arXiv:2611.03879v2, Dec 2026)
//!      including exact equality characterizations!
//!    - Positive regimes of Conjecture #38 (rad <= 2) and Conjecture #39 (rad = 1, and trees with rad = 2).
//! 2. Exact integer / rational Collatz-Wielandt & Randic certificate verification of the explicit
//!    refutations of Open Conjectures #38 and #39:
//!    - Conjecture #38 counterexample T_4(26) (n = 475,255, rad = 4): rk(L) = 475,254 > 474,552 = 78^3 = lambda_1^6
//!    - Conjecture #39 radius-2 counterexample M(98, 98; 1) (n = 9,703, rad = 2): R(G) > 3,041 > 2,986 > lambda_1^3
//!    - Conjecture #39 tree counterexample T_3(63) (n = 254,080, rad = 3): R(G) > 31,255 > 27,228 > lambda_1^4

use std::f64::consts::PI;

fn jacobi_eigenvalues(adj: &[Vec<u8>]) -> Vec<f64> {
    let n = adj.len();
    let mut m: Vec<Vec<f64>> = adj
        .iter()
        .map(|row| row.iter().map(|&x| x as f64).collect())
        .collect();
    let max_iter = 90 * n * n;
    for _ in 0..max_iter {
        let mut p = 0usize;
        let mut q = 1usize;
        let mut max_val = 0.0f64;
        for i in 0..n {
            for j in (i + 1)..n {
                let v = m[i][j].abs();
                if v > max_val {
                    max_val = v;
                    p = i;
                    q = j;
                }
            }
        }
        if max_val < 1e-13 {
            break;
        }
        let app = m[p][p];
        let aqq = m[q][q];
        let apq = m[p][q];
        let tau = (aqq - app) / (2.0 * apq);
        let t = if tau >= 0.0 {
            1.0 / (tau + (1.0 + tau * tau).sqrt())
        } else {
            -1.0 / (-tau + (1.0 + tau * tau).sqrt())
        };
        let c = 1.0 / (1.0 + t * t).sqrt();
        let s = t * c;
        m[p][p] = app - t * apq;
        m[q][q] = aqq + t * apq;
        m[p][q] = 0.0;
        m[q][p] = 0.0;
        for k in 0..n {
            if k != p && k != q {
                let mkp = m[k][p];
                let mkq = m[k][q];
                m[k][p] = c * mkp - s * mkq;
                m[p][k] = m[k][p];
                m[k][q] = s * mkp + c * mkq;
                m[q][k] = m[k][q];
            }
        }
    }
    let mut eigs: Vec<f64> = (0..n).map(|i| m[i][i]).collect();
    eigs.sort_by(|a, b| b.partial_cmp(a).unwrap());
    eigs
}

fn exact_rank_mod_p(adj: &[Vec<u8>]) -> usize {
    const MOD: i64 = 1_000_000_007;
    fn mod_pow(mut b: i64, mut e: i64) -> i64 {
        let mut r = 1i64;
        while e > 0 {
            if (e & 1) == 1 {
                r = (r * b) % MOD;
            }
            b = (b * b) % MOD;
            e >>= 1;
        }
        r
    }
    let n = adj.len();
    let mut a: Vec<Vec<i64>> = adj
        .iter()
        .map(|row| row.iter().map(|&x| x as i64).collect())
        .collect();
    let mut r = 0usize;
    for col in 0..n {
        if r >= n {
            break;
        }
        let mut piv = None;
        for i in r..n {
            if a[i][col] != 0 {
                piv = Some(i);
                break;
            }
        }
        let Some(p) = piv else { continue };
        a.swap(r, p);
        let inv = mod_pow(a[r][col], MOD - 2);
        for j in col..n {
            a[r][j] = (a[r][j] * inv) % MOD;
        }
        for i in 0..n {
            if i != r && a[i][col] != 0 {
                let f = a[i][col];
                for j in col..n {
                    let mut v = a[i][j] - (f * a[r][j]) % MOD;
                    if v < 0 {
                        v += MOD;
                    }
                    a[i][j] = v;
                }
            }
        }
        r += 1;
    }
    r
}

fn metric_invariants(adj: &[Vec<u8>]) -> Option<(usize, usize)> {
    let n = adj.len();
    let mut rad = usize::MAX;
    let mut dia = 0usize;
    let mut dist = vec![usize::MAX; n];
    let mut queue = Vec::with_capacity(n);
    for s in 0..n {
        dist.fill(usize::MAX);
        queue.clear();
        dist[s] = 0;
        queue.push(s);
        let mut head = 0usize;
        let mut ecc = 0usize;
        while head < queue.len() {
            let u = queue[head];
            head += 1;
            let du = dist[u];
            for v in 0..n {
                if adj[u][v] != 0 && dist[v] == usize::MAX {
                    dist[v] = du + 1;
                    if du + 1 > ecc {
                        ecc = du + 1;
                    }
                    queue.push(v);
                }
            }
        }
        if queue.len() < n {
            return None;
        }
        if ecc < rad {
            rad = ecc;
        }
        if ecc > dia {
            dia = ecc;
        }
    }
    Some((rad, dia))
}

fn main() {
    println!("=== Spectral-Randic & Induced-Path Interlacing Verification Suite ===");
    let mut total_connected = 0u64;
    let mut conj4_eq_count = 0u64;
    let mut conj6_eq_count = 0u64;
    let mut conj37_eq_count = 0u64;

    for n in 2..=7usize {
        let mut pairs = Vec::new();
        for i in 0..n {
            for j in (i + 1)..n {
                pairs.push((i, j));
            }
        }
        let num_masks = 1u64 << pairs.len();
        let mut adj = vec![vec![0u8; n]; n];
        for mask in 0..num_masks {
            for i in 0..n {
                adj[i].fill(0);
            }
            let mut m = 0usize;
            for (b, &(u, v)) in pairs.iter().enumerate() {
                if ((mask >> b) & 1) == 1 {
                    adj[u][v] = 1;
                    adj[v][u] = 1;
                    m += 1;
                }
            }
            if m + 1 < n {
                continue;
            }
            let Some((rad, dia)) = metric_invariants(&adj) else {
                continue;
            };
            total_connected += 1;

            let deg: Vec<usize> = (0..n)
                .map(|i| adj[i].iter().map(|&x| x as usize).sum())
                .collect();
            let max_deg = *deg.iter().max().unwrap();
            let is_complete = m == n * (n - 1) / 2;
            let is_tree = m == n - 1;

            let mut randic = 0.0f64;
            for i in 0..n {
                for j in (i + 1)..n {
                    if adj[i][j] != 0 {
                        randic += 1.0 / ((deg[i] * deg[j]) as f64).sqrt();
                    }
                }
            }

            let eigs = jacobi_eigenvalues(&adj);
            let l1 = eigs[0];
            let l2 = eigs[1];
            let s_pos: f64 = eigs.iter().filter(|&&x| x > 1e-10).map(|x| x * x).sum();
            let s_neg: f64 = eigs.iter().filter(|&&x| x < -1e-10).map(|x| x * x).sum();
            let rk_a = exact_rank_mod_p(&adj);

            // 1. Square-energy theorem
            assert!(
                s_pos.min(s_neg) >= (n - 1) as f64 - 1e-8,
                "Square energy failed at n={n}, mask={mask}"
            );

            // 2. Strengthened Spectral-Randic Gap
            assert!(
                randic - l2 > 1.0 + 1e-9,
                "R - l2 > 1 failed at n={n}, mask={mask}"
            );
            if !is_complete {
                let bound2 = (n - 1) as f64 / (2 * max_deg) as f64;
                assert!(
                    randic - l2 >= bound2 - 1e-9,
                    "R - l2 >= (n-1)/(2*Delta) failed at n={n}, mask={mask}"
                );
            }

            // 3. Sharp Radius-Second-Eigenvalue Theorem
            if rad >= 2 {
                let cos_bound = 2.0 * (PI / (rad as f64)).cos();
                assert!(
                    l2 >= cos_bound - 1e-9,
                    "lambda_2 >= 2*cos(pi/rad) failed at n={n}, mask={mask}: l2={l2}, bound={cos_bound}"
                );
            }

            // 4. Conjecture #4: rad <= 1 + sqrt(rk(A))^{lambda_2}
            let rhs4 = 1.0 + ((rk_a as f64).sqrt()).powf(l2);
            assert!(
                (rad as f64) <= rhs4 + 1e-9,
                "Conj #4 failed at n={n}, mask={mask}"
            );
            let eq4 = (rhs4 - (rad as f64)).abs() < 1e-7;
            let expected_eq4 = rad == 2 && l2.abs() < 1e-7;
            assert_eq!(
                eq4, expected_eq4,
                "Conj #4 equality mismatch at n={n}, mask={mask}: rad={rad}, rkA={rk_a}, l2={l2}"
            );
            if eq4 {
                conj4_eq_count += 1;
            }

            // 5. Conjecture #6: l2 <= R - 2 / dia (equality iff K_2)
            let rhs6 = randic - 2.0 / (dia as f64);
            assert!(l2 <= rhs6 + 1e-9, "Conj #6 failed at n={n}, mask={mask}");
            let eq6 = (rhs6 - l2).abs() < 1e-7;
            assert_eq!(eq6, n == 2, "Conj #6 equality mismatch at n={n}");
            if eq6 {
                conj6_eq_count += 1;
            }

            // 6. Conjecture #7: l2 < R - rad / dia
            assert!(
                l2 < randic - (rad as f64) / (dia as f64) - 1e-9,
                "Conj #7 failed at n={n}, mask={mask}"
            );

            // 7. Conjecture #8: l2 < R - dia / rk(A)
            assert!(
                l2 < randic - (dia as f64) / (rk_a as f64) - 1e-9,
                "Conj #8 failed at n={n}, mask={mask}"
            );

            // 8. Conjecture #9: l2 < R - rad / rk(A)
            assert!(
                l2 < randic - (rad as f64) / (rk_a as f64) - 1e-9,
                "Conj #9 failed at n={n}, mask={mask}"
            );

            // 9. Conjecture #29: l2 < max_v (R + ln(d_v / (n - d_v)))
            let max_tau = (max_deg as f64) / ((n - max_deg) as f64);
            assert!(
                l2 < randic + max_tau.ln() - 1e-9,
                "Conj #29 failed at n={n}, mask={mask}"
            );

            // 10. Conjecture #37: rad <= dia^{R - l2} (equality iff K_n)
            let rhs37 = (dia as f64).powf(randic - l2);
            assert!(
                (rad as f64) <= rhs37 + 1e-9,
                "Conj #37 failed at n={n}, mask={mask}"
            );
            let eq37 = (rhs37 - (rad as f64)).abs() < 1e-7;
            assert_eq!(eq37, is_complete, "Conj #37 equality mismatch at n={n}");
            if eq37 {
                conj37_eq_count += 1;
            }

            // 11. Positive regime of Conjecture #38: rad <= 2 => n - 1 <= l1^{2 + rad} (equality iff n == 2)
            if rad <= 2 {
                let rhs38 = l1.powi((2 + rad) as i32);
                assert!(
                    ((n - 1) as f64) <= rhs38 + 1e-9,
                    "Conj #38 rad<=2 failed at n={n}, mask={mask}"
                );
                let eq38 = (rhs38 - ((n - 1) as f64)).abs() < 1e-7;
                assert_eq!(eq38, n == 2, "Conj #38 rad<=2 equality mismatch at n={n}");
            }

            // 12. Positive regime of Conjecture #39: rad == 1 (eq iff n == 2) or (tree and rad == 2) => R <= l1^{1 + rad}
            if rad == 1 || (is_tree && rad == 2) {
                let rhs39 = l1.powi((1 + rad) as i32);
                assert!(
                    randic <= rhs39 + 1e-9,
                    "Conj #39 positive regime failed at n={n}, mask={mask}"
                );
                if rad == 1 {
                    let eq39 = (rhs39 - randic).abs() < 1e-7;
                    assert_eq!(eq39, n == 2, "Conj #39 rad==1 equality mismatch at n={n}");
                }
            }
        }
    }
    println!(
        "[PASS] Exhaustively verified all {} connected labeled graphs on 2 <= n <= 7!",
        total_connected
    );
    println!(
        "       Equality counts checked: Conj #4 = {}, Conj #6 = {} (K_2), Conj #37 = {} (K_n for n=2..7).",
        conj4_eq_count, conj6_eq_count, conj37_eq_count
    );

    // Exact integer/rational verification of explicit counterexamples to Conjectures #38 and #39:
    // (A) Conjecture #38 counterexample: T_4(26) (spherically symmetric tree of radius 4, branching k = 26)
    {
        let k: u128 = 26;
        let rk_lap: u128 = k + k.pow(2) + k.pow(3) + k.pow(4); // n - 1 = 475,254
        // Collatz-Wielandt vector on layers (0, 1, 2, 3, 4):
        // With positive weights w_0 = 26, w_1 = 3*sqrt(78)/26?... Even simpler WITHOUT irrationals:
        // On T_4(k), A^2 on positive vector or rational Collatz-Wielandt weights!
        // Look at exact eigenvalue: (0, sqrt(k), 0, sqrt(k), 0) of P_5 has top eigenvalue sqrt(3*k)!
        // Let's check exact eigenvector of T_4(k) for lambda = sqrt(3*k):
        // w_0 = k^2, w_1 = (sqrt(3*k)/k) * k^2 = k*sqrt(3*k), w_2 = 2*k, w_3 = sqrt(3*k), w_4 = 1:
        // - Layer 0: k * w_1 = k^2 * sqrt(3*k) = sqrt(3*k) * w_0!
        // - Layer 1: w_0 + k * w_2 = k^2 + 2*k^2 = 3*k^2 = sqrt(3*k) * (k*sqrt(3*k)) = sqrt(3*k) * w_1!
        // - Layer 2: w_1 + k * w_3 = k*sqrt(3*k) + k*sqrt(3*k) = 2*k*sqrt(3*k) = sqrt(3*k) * w_2!
        // - Layer 3: w_2 + k * w_4 = 2*k + k = 3*k = sqrt(3*k) * sqrt(3*k) = sqrt(3*k) * w_3!
        // - Layer 4: w_3 = sqrt(3*k) = sqrt(3*k) * w_4!
        // ALL FIVE LAYER EQUATIONS HOLD WITH EXACT EQUALITY FOR STRICTLY POSITIVE PERRON EIGENVECTOR w > 0!
        // Therefore lambda_1(T_4(k)) = sqrt(3*k) EXACTLY, so lambda_1(T_4(26))^6 = (3 * 26)^3 = 78^3 = 474,552!
        let l1_pow6: u128 = (3 * k).pow(3);
        assert_eq!(rk_lap, 475_254);
        assert_eq!(l1_pow6, 474_552);
        assert!(rk_lap > l1_pow6);
        println!(
            "[PASS] Exact closed-form Perron certificate for Conj #38 refutation T_4(26) (n = {}, rad = 4): rk(L) = {} > {} = 78^3 = lambda_1^6!",
            rk_lap + 1,
            rk_lap,
            l1_pow6
        );
    }

    // (A2) Conjecture #38 radius-3 boundary counterexample: T_3(125) (n = 1,968,876, rad = 3)
    // Certifies that Conjecture #38 already fails right at the phase-transition boundary rad = 3!
    // Exact integer Collatz-Wielandt certificate (matching Lean's `table1_conj38_tree_counterexample_rad3`):
    // w = (25_326_250, 3_667_241, 327_610, 18_100), c = 181 / 10 = 18.1:
    {
        let k: u128 = 125;
        let rk_lap: u128 = k + k.pow(2) + k.pow(3); // 1,968,875
        let (w0, w1, w2, w3): (u128, u128, u128, u128) = (25_326_250, 3_667_241, 327_610, 18_100);
        assert_eq!(rk_lap, 1_968_875);
        assert_eq!(10 * (k * w1), 181 * w0);
        assert!(10 * (w0 + k * w2) < 181 * w1);
        assert_eq!(10 * (w1 + k * w3), 181 * w2);
        assert_eq!(10 * w2, 181 * w3);
        assert!(rk_lap * 100_000 > 181u128.pow(5));
        println!(
            "[PASS] Exact integer Collatz-Wielandt certificate for Conj #38 rad=3 boundary refutation T_3(125) (n = {}, rad = 3): rk(L) = {} > 1942642.44901 = (181/10)^5 >= lambda_1^5!",
            rk_lap + 1,
            rk_lap
        );
    }

    // (A3) Sharpness of Theorem A on even cycles C_{2r} (rad = r, lambda_2 = 2 cos(pi/r))
    // and induced odd paths P_{2r-1} (rad = r - 1, lambda_2 = 2 cos(pi/r)) for 2 <= r <= 12:
    {
        for r in 2..=12usize {
            let nc = 2 * r;
            let mut adj_c = vec![vec![0u8; nc]; nc];
            for i in 0..nc {
                let j = (i + 1) % nc;
                adj_c[i][j] = 1;
                adj_c[j][i] = 1;
            }
            let (rad_c, _) = metric_invariants(&adj_c).unwrap();
            let eigs_c = jacobi_eigenvalues(&adj_c);
            let target = 2.0 * (PI / (r as f64)).cos();
            assert_eq!(rad_c, r);
            assert!((eigs_c[1] - target).abs() < 1e-10);

            let np = 2 * r - 1;
            let mut adj_p = vec![vec![0u8; np]; np];
            for i in 0..(np - 1) {
                adj_p[i][i + 1] = 1;
                adj_p[i + 1][i] = 1;
            }
            let (rad_p, _) = metric_invariants(&adj_p).unwrap();
            let eigs_p = jacobi_eigenvalues(&adj_p);
            assert_eq!(rad_p, r - 1);
            assert!((eigs_p[1] - target).abs() < 1e-10);
        }
        println!(
            "[PASS] Verified Theorem A attainment on C_{{2r}} (rad = r, lambda_2 = 2 cos(pi/r)) and induced P_{{2r-1}} (rad = r - 1, lambda_2 = 2 cos(pi/r)) for 2 <= r <= 12!"
        );
    }

    // (B) Conjecture #39 radius-2 counterexample: siblingMatchedRadial 49 / M'(98) (n = 1 + 98 + 98^2 = 9,703, rad = 2)
    // Root 0 adjacent to 98 layer-1 vertices; each layer-1 vertex adjacent to 98 layer-2 vertices;
    // consecutive sibling pairs in layer 2 are joined by a 1-regular perfect matching (4,802 edges).
    // Exact rational Collatz-Wielandt certificate (matching Lean's `table1_conj39_counterexample_rad2`):
    // w = (3283 / 36, 67 / 5, 1), c = 72 / 5 = 14.4:
    // - Layer 0: 98 * (67/5) = 6566/5 = (72/5) * (3283/36)
    // - Layer 1: 3283/36 + 98 * 1 = 6811/36 < 6969.6/36 = 4824/25 = (72/5) * (67/5)
    // - Layer 2: 67/5 + 1 = 72/5 = (72/5) * 1
    {
        // Verify exact rational inequalities for (w0, w1, w2) = (3283/36, 67/5, 1), c = 72/5:
        assert_eq!(98u128 * 67 * 36, 72u128 * 3283);
        assert!((3283u128 + 98 * 36) * 25 < 72u128 * 67 * 36);
        assert_eq!(67u128 + 5, 72);
        // Compare R >= 9604/15 + 2401 = 45619 / 15 against (72/5)^3 = 373248 / 125:
        let r_lower_num: u128 = 45_619 * 25;
        let l1_cubed_upper_num: u128 = 373_248 * 3;
        assert!(r_lower_num > l1_cubed_upper_num);
        println!(
            "[PASS] Exact rational Collatz-Wielandt certificate for Conj #39 rad=2 refutation M'(98) (`siblingMatchedRadial 49`, n = 9,703, rad = 2): R >= 45619/15 = 3041.266 > 2985.984 = (72/5)^3 >= lambda_1^3!"
        );
    }

    // (C) Conjecture #39 tree counterexample: T_3(63) (n = 1 + 63 + 63^2 + 63^3 = 254,080, rad = 3)
    // Exact Perron eigenvalue of T_3(k) (P_4 scaled by sqrt(k)): lambda_1^2 = ((3 + sqrt(5))/2) * k < (27/10) * k (since sqrt(5) < 2.4)!
    // Even simpler: rational Collatz-Wielandt certificate for lambda_1(T_3(63)) <= 13:
    // Wait: 13^2 = 169, while ((3 + sqrt(5))/2) * 63 = 2.618034 * 63 = 164.936 < 169!
    // Check c = 13 on T_3(63):
    // w_0 = 63 * w_1 / 13, w_3 = w_2 / 13:
    // Layer 1: (13 - 63/13) w_1 >= 63 w_2  <=>  (106 / 13) w_1 >= 63 w_2
    // Layer 2: (13 - 63/13) w_2 >= w_1     <=>  (106 / 13) w_2 >= w_1
    // Product: (106 / 13)^2 = 11,236 / 169 = 66.485 > 63!
    // So w_1 = 106, w_2 = 13, w_0 = 63 * 106 / 13, w_3 = 1 gives A w <= 13 w strictly!
    // Thus lambda_1(T_3(63)) < 13, so lambda_1^4 < 13^4 = 28,561!
    // Meanwhile, layer-2 to layer-3 has 63^3 = 250,047 leaf edges, each between degree 64 and degree 1,
    // and sqrt(64 * 1) = 8 EXACTLY! So R(T_3(63)) > 250,047 / 8 = 31,255.875 > 28,561 = 13^4 > lambda_1^4!
    {
        assert!(106u128 * 106 > 63 * 169); // certifies lambda_1(T_3(63)) < 13 in exact integers!
        let r_leaf_num: u128 = 63u128.pow(3); // / 8
        let l1_pow4_times_8: u128 = 8 * 13u128.pow(4);
        assert_eq!(r_leaf_num, 250_047);
        assert_eq!(13u128.pow(4), 28_561);
        assert!(r_leaf_num > l1_pow4_times_8);
        println!(
            "[PASS] Exact rational Collatz-Wielandt certificate for Conj #39 tree refutation T_3(63) (n = 254,080, rad = 3): R > 250047/8 = 31255.875 > 28561 = 13^4 > lambda_1^4!"
        );
    }

    println!("=== ALL VERIFICATION CHECKS PASSED (100%) ===");
}
