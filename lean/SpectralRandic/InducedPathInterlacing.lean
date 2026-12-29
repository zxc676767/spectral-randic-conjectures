module

public import SpectralRandic.RandicGap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# Induced-Path Interlacing, Sharp Radius–`λ₂` Bound, and Resolution of Table 1 Conjecture #4

This module proves:
1. **The Erdős–Saks–Sós Induced-Path Theorem** (`erdos_saks_sos`):
   Every connected graph `G` of radius `r ≥ 1` contains an induced path on `2r - 1` vertices
   (`P_{2r-1}`), formalized via farthest-vertex non-cutpoint induction and Fan Chung's shortest-walk
   gluing step.
2. **Adjacency-Rank Lower Bounds from Radius**:
   - `two_mul_rad_sub_one_le_rkA`: `2 * (rad G - 1) ≤ rkA G` for all connected graphs (`n ≥ 2`);
   - `five_le_rkA_of_three_le_rad`: `5 ≤ rkA G` whenever `3 ≤ rad G` (eliminating rank `4` at `rad = 3`).
3. **Theorem A (`sharp_lambda2_radius_bound`, New General Spectral–Metric Theorem)**:
   For every connected graph `G` on `n ≥ 2` vertices with `rad G ≥ 2`,
   `2 * Real.cos (Real.pi / (rad G : ℝ)) ≤ lambda2 G`.
   This bound is sharp on all odd paths `P_{2r-1}` and even cycles `C_{2r}`.
4. **Resolution and Equality Characterization of Table 1 Conjecture #4 (`arXiv:2611.03879`)**:
   - `table1_conj4`: `(rad G : ℝ) ≤ 1 + (Real.sqrt (rkA G)) ^ (lambda2 G)` for all connected `G` (`n ≥ 2`);
   - `table1_conj4_eq_iff`: equality holds if and only if `rad G = 2 ∧ lambda2 G = 0`
     (which holds e.g. on all complete multipartite graphs with at least two parts of size `≥ 2`
     and all stars `K_{1, n-1}`, `n ≥ 3`).
-/

open Matrix Finset SimpleGraph

namespace SpectralRandic

/-! ### Erdős–Saks–Sós Induced-Path Theorem -/

section ErdosSaksSos

/-- Eccentricity on an arbitrary finite vertex type `V`. -/
noncomputable def eccV {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  Finset.univ.sup (fun w => G.dist v w)

/-- Radius on an arbitrary finite vertex type `V`. -/
noncomputable def radV {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  if h : (Finset.univ : Finset V).Nonempty then Finset.univ.inf' h (eccV G) else 0

lemma radV_eq_rad {n : ℕ} (G : SimpleGraph (Fin n)) : radV G = rad G := rfl

lemma radV_le_eccV {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    radV G ≤ eccV G v := by
  have hne : (Finset.univ : Finset V).Nonempty := ⟨v, Finset.mem_univ v⟩
  simp only [radV, hne, ↓reduceDIte]
  exact Finset.inf'_le (eccV G) (Finset.mem_univ v)

lemma dist_le_eccV {V : Type*} [Fintype V] (G : SimpleGraph V) (v w : V) :
    G.dist v w ≤ eccV G v :=
  Finset.le_sup (f := fun w => G.dist v w) (Finset.mem_univ w)

lemma exists_centerV {V : Type*} [Fintype V] (G : SimpleGraph V) (hne : Nonempty V) :
    ∃ c : V, eccV G c = radV G := by
  obtain ⟨v₀⟩ := hne
  have huniv : (Finset.univ : Finset V).Nonempty := ⟨v₀, Finset.mem_univ v₀⟩
  simp only [radV, huniv, ↓reduceDIte]
  obtain ⟨c, _, hc⟩ := Finset.exists_mem_eq_inf' huniv (eccV G)
  exact ⟨c, hc.symm⟩

lemma exists_eccV_eq_dist {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    ∃ w : V, G.dist v w = eccV G v := by
  have huniv : (Finset.univ : Finset V).Nonempty := ⟨v, Finset.mem_univ v⟩
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_eq_sup Finset.univ huniv (fun w => G.dist v w)
  exact ⟨w, hw.symm⟩

lemma dist_getVert_le {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {u v : V} (p : G.Walk u v) {i j : ℕ} (hij : i ≤ j) :
    G.dist (p.getVert i) (p.getVert j) ≤ j - i := by
  induction j with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    simp
  | succ j ih =>
    by_cases hij_eq : i = j + 1
    · subst hij_eq; simp
    · have hij' : i ≤ j := by omega
      have hprev := ih hij'
      by_cases hjlt : j < p.length
      · have hadj := p.adj_getVert_succ hjlt
        have hd1 : G.dist (p.getVert j) (p.getVert (j + 1)) = 1 :=
          SimpleGraph.dist_eq_one_iff_adj.mpr hadj
        calc G.dist (p.getVert i) (p.getVert (j + 1))
            ≤ G.dist (p.getVert i) (p.getVert j) + G.dist (p.getVert j) (p.getVert (j + 1)) :=
              hconn.dist_triangle
          _ ≤ (j - i) + 1 := by omega
          _ = j + 1 - i := by omega
      · have h1 : p.length ≤ j := by omega
        have h2 : p.length ≤ j + 1 := by omega
        have heq : p.getVert (j + 1) = p.getVert j := by
          rw [p.getVert_of_length_le h2, p.getVert_of_length_le h1]
        rw [heq]
        omega

lemma dist_getVert_eq {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {u v : V} (p : G.Walk u v) (hp : p.length = G.dist u v)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    G.dist (p.getVert i) (p.getVert j) = j - i := by
  have hle := dist_getVert_le hconn p hij
  have h1 : G.dist u v ≤ G.dist u (p.getVert i) + G.dist (p.getVert i) v := hconn.dist_triangle
  have h2 : G.dist (p.getVert i) v ≤
      G.dist (p.getVert i) (p.getVert j) + G.dist (p.getVert j) v := hconn.dist_triangle
  have h3 := dist_getVert_le hconn p (Nat.zero_le i)
  rw [SimpleGraph.Walk.getVert_zero] at h3
  have h4 := dist_getVert_le hconn p hj
  rw [SimpleGraph.Walk.getVert_length] at h4
  omega

/-- Fan Chung's shortest-walk gluing lemma: given shortest walks `p` from `a` to `b` of length `r ≥ 2`
and `q` from `a` to `w` of length `≤ r - 1` such that `r ≤ G.dist (p.getVert 2) w`, `G` contains
an induced path on `2 * r - 1` vertices. -/
lemma chung_glued_induced_path {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {a b w : V} {r : ℕ} (hr : 2 ≤ r)
    (p : G.Walk a b) (hp : p.length = G.dist a b) (hpr : p.length = r)
    (q : G.Walk a w) (hq : q.length = G.dist a w)
    (hw0 : q.length + 1 ≤ r) (hw2 : r ≤ G.dist (p.getVert 2) w) :
    ∃ f : Fin (2 * r - 1) → V,
      Function.Injective f ∧
      ∀ i j : Fin (2 * r - 1), G.Adj (f i) (f j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  have hR : 2 ≤ p.length := by omega
  have hw0' : q.length + 1 ≤ p.length := by omega
  have hw2' : p.length ≤ G.dist (p.getVert 2) w := by omega
  -- (C1) `2 ≤ G.dist (p.getVert j) (q.getVert k)` for `2 ≤ j ≤ p.length` and `k ≤ q.length`
  have hfar : ∀ {j k : ℕ}, 2 ≤ j → j ≤ p.length → k ≤ q.length →
      2 ≤ G.dist (p.getVert j) (q.getVert k) := by
    intro j k hj2 hj hk
    by_contra hlt
    have e1 := dist_getVert_eq hconn p hp (Nat.zero_le j) hj
    rw [SimpleGraph.Walk.getVert_zero] at e1
    have e2 := dist_getVert_eq hconn q hq (Nat.zero_le k) hk
    rw [SimpleGraph.Walk.getVert_zero] at e2
    have e3 := dist_getVert_eq hconn q hq hk le_rfl
    rw [SimpleGraph.Walk.getVert_length] at e3
    have e4 := dist_getVert_le hconn p hj2
    have t1 : G.dist a (p.getVert j) ≤
        G.dist a (q.getVert k) + G.dist (q.getVert k) (p.getVert j) := hconn.dist_triangle
    have t2 : G.dist (p.getVert 2) w ≤
        G.dist (p.getVert 2) (p.getVert j) + G.dist (p.getVert j) w := hconn.dist_triangle
    have t3 : G.dist (p.getVert j) w ≤
        G.dist (p.getVert j) (q.getVert k) + G.dist (q.getVert k) w := hconn.dist_triangle
    rw [SimpleGraph.dist_comm (u := q.getVert k)] at t1
    omega
  -- (C2) `p.getVert 1` vs `q.getVert k` for `1 ≤ k ≤ q.length`
  have hnear : ∀ {k : ℕ}, 1 ≤ k → k ≤ q.length →
      G.dist (p.getVert 1) (q.getVert k) ≠ 0 ∧
        (G.dist (p.getVert 1) (q.getVert k) = 1 → k = 1 ∧ q.length + 1 = p.length) := by
    intro k hk1 hk
    have e3 := dist_getVert_eq hconn q hq hk le_rfl
    rw [SimpleGraph.Walk.getVert_length] at e3
    have e4 := dist_getVert_eq hconn p hp (by omega : 1 ≤ 2) hR
    have e4' : G.dist (p.getVert 2) (p.getVert 1) = 1 := by
      rw [SimpleGraph.dist_comm]; exact e4
    have t2 : G.dist (p.getVert 2) w ≤
        G.dist (p.getVert 2) (p.getVert 1) + G.dist (p.getVert 1) w := hconn.dist_triangle
    have t3 : G.dist (p.getVert 1) w ≤
        G.dist (p.getVert 1) (q.getVert k) + G.dist (q.getVert k) w := hconn.dist_triangle
    constructor <;> omega
  -- (C3) `p.length ≤ q.length + 2`
  have hqlong : p.length ≤ q.length + 2 := by
    have e4 := dist_getVert_eq hconn p hp (Nat.zero_le 2) hR
    rw [SimpleGraph.Walk.getVert_zero] at e4
    have e4' : G.dist (p.getVert 2) a = 2 := by
      rw [SimpleGraph.dist_comm]; exact e4
    have t : G.dist (p.getVert 2) w ≤ G.dist (p.getVert 2) a + G.dist a w := hconn.dist_triangle
    omega
  classical
  let s : ℕ := if 1 ≤ q.length ∧ G.Adj (p.getVert 1) (q.getVert 1) then 1 else 0
  have hs_le1 : s ≤ 1 := by simp only [s]; split_ifs <;> omega
  have hN_ge : 2 * r - 1 ≤ p.length + q.length + 1 - s := by
    simp only [s]
    split_ifs with hcond
    · have hd1 : G.dist (p.getVert 1) (q.getVert 1) = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.mpr hcond.2
      have hlen := ((hnear (le_rfl : 1 ≤ 1) hcond.1).2 hd1).2
      omega
    · omega
  let F : ℕ → V := fun i =>
    if i < p.length then p.getVert (p.length - i) else q.getVert (i - p.length + s)
  have hkey : ∀ i j : ℕ, i < j → j < p.length + q.length + 1 - s →
      G.dist (F i) (F j) ≠ 0 ∧ (G.dist (F i) (F j) = 1 ↔ j = i + 1) := by
    intro i j hij hjN
    by_cases hjR : j < p.length
    · have hiR : i < p.length := lt_trans hij hjR
      have hFi : F i = p.getVert (p.length - i) := by simp [F, hiR]
      have hFj : F j = p.getVert (p.length - j) := by simp [F, hjR]
      rw [hFi, hFj, SimpleGraph.dist_comm,
        dist_getVert_eq hconn p hp (by omega) (by omega)]
      omega
    · have hFj : F j = q.getVert (j - p.length + s) := by simp [F, hjR]
      by_cases hiR : i < p.length
      · have hFi : F i = p.getVert (p.length - i) := by simp [F, hiR]
        rw [hFi, hFj]
        by_cases hA2 : 2 ≤ p.length - i
        · have h2 := hfar hA2 (by omega) (by omega : j - p.length + s ≤ q.length)
          omega
        · have hi1 : p.length - i = 1 := by omega
          rw [hi1]
          by_cases hB0 : j - p.length + s = 0
          · rw [hB0, SimpleGraph.Walk.getVert_zero]
            have e := dist_getVert_eq hconn p hp (Nat.zero_le 1) (by omega)
            rw [SimpleGraph.Walk.getVert_zero, SimpleGraph.dist_comm] at e
            rw [e]
            have hs0 : s = 0 := by omega
            omega
          · have hk1 : 1 ≤ j - p.length + s := by omega
            have hk_le : j - p.length + s ≤ q.length := by omega
            have hn := hnear hk1 hk_le
            refine ⟨hn.1, ?_⟩
            constructor
            · intro hd1
              have h1 := hn.2 hd1
              have hadj11 : G.Adj (p.getVert 1) (q.getVert 1) := by
                rw [← SimpleGraph.dist_eq_one_iff_adj]
                simpa [h1.1] using hd1
              have hs1 : s = 1 := by
                have hq1 : 1 ≤ q.length := by omega
                simp [s, hq1, hadj11]
              omega
            · intro hj_eq
              have hs1 : s = 1 := by omega
              have hcond : 1 ≤ q.length ∧ G.Adj (p.getVert 1) (q.getVert 1) := by
                by_contra hnc
                have : s = 0 := by simp [s, hnc]
                omega
              have hk_eq1 : j - p.length + s = 1 := by omega
              rw [hk_eq1]
              exact SimpleGraph.dist_eq_one_iff_adj.mpr hcond.2
      · -- Both `i ≥ p.length` and `j ≥ p.length`
        have hFi : F i = q.getVert (i - p.length + s) := by simp [F, hiR]
        rw [hFi, hFj, dist_getVert_eq hconn q hq (by omega) (by omega)]
        omega
  let f : Fin (2 * r - 1) → V := fun i => F i.val
  refine ⟨f, ?_, ?_⟩
  · intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hk := (hkey i.val j.val hlt (lt_of_lt_of_le j.isLt hN_ge)).1
      exact hk (by simp [f, hij])
    · have hk := (hkey j.val i.val hgt (lt_of_lt_of_le i.isLt hN_ge)).1
      exact hk (by simp [f, hij])
  · intro i j
    rw [← SimpleGraph.dist_eq_one_iff_adj]
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · have hk := (hkey i.val j.val hlt (lt_of_lt_of_le j.isLt hN_ge)).2
      change G.dist (F i.val) (F j.val) = 1 ↔ _
      rw [hk]; omega
    · have hij : i = j := Fin.ext heq
      subst hij
      simp
    · have hk := (hkey j.val i.val hgt (lt_of_lt_of_le i.isLt hN_ge)).2
      change G.dist (F i.val) (F j.val) = 1 ↔ _
      rw [SimpleGraph.dist_comm, hk]; omega

/-- Strong-induction core of the Erdős–Saks–Sós theorem over arbitrary finite vertex types. -/
theorem erdos_saks_sos_core :
    ∀ (n : ℕ) (V : Type) [Fintype V] [DecidableEq V] (_ : Fintype.card V = n)
      (G : SimpleGraph V) [DecidableRel G.Adj] (_ : G.Connected)
      {r : ℕ} (_ : 1 ≤ r) (_ : r ≤ radV G),
      ∃ f : Fin (2 * r - 1) → V,
        Function.Injective f ∧
        ∀ i j : Fin (2 * r - 1), G.Adj (f i) (f j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ hcard G _ hconn r hr1 hrad
    rcases eq_or_lt_of_le hr1 with rfl | hr2_lt
    · -- `r = 1`: `2 * 1 - 1 = 1`
      obtain ⟨v₀⟩ := hconn.nonempty
      have huniq : ∀ i j : Fin (2 * 1 - 1), i = j := fun i j => Fin.ext (by omega)
      refine ⟨fun _ => v₀, fun i j _ => huniq i j, fun i j => ?_⟩
      rw [huniq i j]
      simp
    · -- `2 ≤ r`
      have hr2 : 2 ≤ r := hr2_lt
      classical
      by_cases hex : ∃ v : V,
          (G.induce {u : V | u ≠ v}).Connected ∧ r ≤ radV (G.induce {u : V | u ≠ v})
      · obtain ⟨v, hHc, hHrad⟩ := hex
        let H := G.induce {u : V | u ≠ v}
        have hHcard_lt : Fintype.card {u : V // u ≠ v} < n := by
          have heq : Fintype.card {u : V // u ≠ v} = (Finset.univ.erase v).card := by
            rw [← Fintype.card_coe]
            exact Fintype.card_congr (Equiv.subtypeEquivRight fun x => by simp)
          rw [heq, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]
          have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
          omega
        obtain ⟨fH, hfH_inj, hfH_adj⟩ :=
          ih (Fintype.card {u : V // u ≠ v}) hHcard_lt {u : V // u ≠ v} rfl H hHc hr1 hHrad
        refine ⟨fun i => (fH i).1, fun i j hij => hfH_inj (Subtype.ext hij), fun i j => ?_⟩
        exact hfH_adj i j
      · -- No vertex deletion keeps `G - v` connected of radius `≥ r`
        push Not at hex
        obtain ⟨u_base⟩ := hconn.nonempty
        have huniv : (Finset.univ : Finset V).Nonempty := ⟨u_base, Finset.mem_univ _⟩
        obtain ⟨v_r, _, hv_r_max⟩ :=
          Finset.exists_max_image Finset.univ (fun x => G.dist u_base x) huniv
        -- `u_base ≠ v_r` since `2 ≤ r ≤ radV G ≤ eccV G u_base = G.dist u_base v_r`
        have hub_dist : 2 ≤ G.dist u_base v_r := by
          obtain ⟨w_ecc, hw_ecc⟩ := exists_eccV_eq_dist G u_base
          have h1 : r ≤ eccV G u_base := hrad.trans (radV_le_eccV G u_base)
          have h2 : eccV G u_base ≤ G.dist u_base v_r := by
            rw [← hw_ecc]; exact hv_r_max w_ecc (Finset.mem_univ _)
          omega
        have hub_ne : u_base ≠ v_r := by
          intro heq; subst heq; simp at hub_dist
        -- Prove `H = G.induce {u : V | u ≠ v_r}` is connected!
        let H : SimpleGraph {u : V // u ≠ v_r} := G.induce {u : V | u ≠ v_r}
        have hHne : Nonempty {u : V // u ≠ v_r} := ⟨⟨u_base, hub_ne⟩⟩
        have hH_reach_base : ∀ x : {u : V // u ≠ v_r}, H.Reachable ⟨u_base, hub_ne⟩ x := by
          rintro ⟨x, hx⟩
          obtain ⟨px, hpx⟩ := hconn.exists_walk_length_eq_dist u_base x
          have hpx_avoid : ∀ k ≤ px.length, px.getVert k ≠ v_r := by
            intro k hk hkv
            have hk_ne_len : k ≠ px.length := by
              intro hkl
              rw [hkl, SimpleGraph.Walk.getVert_length] at hkv
              exact hx hkv
            have hk_lt : k < px.length := by omega
            have hd_k := dist_getVert_eq hconn px hpx (Nat.zero_le k) hk
            rw [SimpleGraph.Walk.getVert_zero, hkv] at hd_k
            have hmax_x := hv_r_max x (Finset.mem_univ x)
            omega
          have hwalk_H : ∀ k (hk : k ≤ px.length),
              H.Reachable ⟨u_base, hub_ne⟩ ⟨px.getVert k, hpx_avoid k hk⟩ := by
            intro k
            induction k with
            | zero =>
              intro hk
              have h0 : (⟨px.getVert 0, hpx_avoid 0 hk⟩ : {u : V // u ≠ v_r}) = ⟨u_base, hub_ne⟩ :=
                Subtype.ext px.getVert_zero
              rw [h0]
            | succ k ihk =>
              intro hk
              have hprev := ihk (by omega)
              have hadj_G : G.Adj (px.getVert k) (px.getVert (k + 1)) :=
                px.adj_getVert_succ (by omega)
              have hadj_H : H.Adj ⟨px.getVert k, hpx_avoid k (by omega)⟩
                  ⟨px.getVert (k + 1), hpx_avoid (k + 1) hk⟩ := hadj_G
              exact hprev.trans hadj_H.reachable
          have hfinal := hwalk_H px.length le_rfl
          have hend : (⟨px.getVert px.length, hpx_avoid px.length le_rfl⟩ : {u : V // u ≠ v_r}) =
              ⟨x, hx⟩ := Subtype.ext px.getVert_length
          rwa [hend] at hfinal
        have hHc : H.Connected :=
          ⟨fun a b => (hH_reach_base a).symm.trans (hH_reach_base b)⟩
        have hHrad_lt : radV H < r := hex v_r hHc
        obtain ⟨cH, hcH_ecc⟩ := exists_centerV H hHne
        let v₀ : V := cH.1
        -- Every `x ≠ v_r` satisfies `G.dist v₀ x ≤ r - 1`
        have hv₀_near : ∀ x : V, x ≠ v_r → G.dist v₀ x ≤ r - 1 := by
          intro x hx
          have hHdist : H.dist cH ⟨x, hx⟩ ≤ r - 1 := by
            have h1 := dist_le_eccV H cH ⟨x, hx⟩
            omega
          obtain ⟨qH, hqH⟩ := hHc.exists_walk_length_eq_dist cH ⟨x, hx⟩
          let emb : H →g G := (SimpleGraph.Embedding.induce {u : V | u ≠ v_r}).toHom
          have hGdist : G.dist v₀ x ≤ (qH.map emb).length := SimpleGraph.dist_le (qH.map emb)
          rw [SimpleGraph.Walk.length_map, hqH] at hGdist
          exact hGdist.trans hHdist
        -- Deduce `G.dist v₀ v_r = r`
        have hv₀_vr : G.dist v₀ v_r = r := by
          obtain ⟨z, hz_ecc⟩ := exists_eccV_eq_dist G v₀
          have hr_le_z : r ≤ G.dist v₀ z := by
            rw [hz_ecc]; exact hrad.trans (radV_le_eccV G v₀)
          have hzv : z = v_r := by
            by_contra hne
            have := hv₀_near z hne
            omega
          rw [hzv] at hr_le_z
          -- Upper bound `G.dist v₀ v_r ≤ r` via the step before `v_r` on a walk from `u_base` to `v_r`
          obtain ⟨p_ub, hp_ub⟩ := hconn.exists_walk_length_eq_dist u_base v_r
          have hlen_pos : 1 ≤ p_ub.length := by omega
          let y := p_ub.getVert (p_ub.length - 1)
          have hy_adj : G.Adj y v_r := by
            have h1 := p_ub.adj_getVert_succ (by omega : p_ub.length - 1 < p_ub.length)
            have h2 : p_ub.length - 1 + 1 = p_ub.length := by omega
            rw [h2, SimpleGraph.Walk.getVert_length] at h1
            exact h1
          have hy_ne : y ≠ v_r := G.ne_of_adj hy_adj
          have hy_dist := hv₀_near y hy_ne
          have hd_yvr : G.dist y v_r = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hy_adj
          have htri : G.dist v₀ v_r ≤ G.dist v₀ y + G.dist y v_r := hconn.dist_triangle
          omega
        -- Take shortest walk `p` from `v₀` to `v_r` (`p.length = r`), and pick `w` at distance `≥ r` from `p.getVert 2`
        obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v₀ v_r
        have hpr : p.length = r := hp.trans hv₀_vr
        obtain ⟨w, hw_ecc⟩ := exists_eccV_eq_dist G (p.getVert 2)
        have hw2 : r ≤ G.dist (p.getVert 2) w := by
          rw [hw_ecc]; exact hrad.trans (radV_le_eccV G (p.getVert 2))
        have hd_2_vr : G.dist (p.getVert 2) v_r = r - 2 := by
          have h := dist_getVert_eq hconn p hp (by omega : 2 ≤ p.length) le_rfl
          rw [SimpleGraph.Walk.getVert_length, hpr] at h
          exact h
        have hw_ne : w ≠ v_r := by
          intro heq; subst heq; omega
        have hvw_le : G.dist v₀ w ≤ r - 1 := hv₀_near w hw_ne
        obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist v₀ w
        exact chung_glued_induced_path hconn hr2 p hp hpr q hq (by omega) hw2

/-- **Erdős–Saks–Sós Induced-Path Theorem (1986)**:
Every connected graph `G : SimpleGraph (Fin n)` with `1 ≤ r ≤ rad G` contains an induced path
`P_{2r - 1}` on `2 * r - 1` vertices. -/
theorem erdos_saks_sos {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hc : G.Connected) {r : ℕ} (hr1 : 1 ≤ r) (hrad : r ≤ rad G) :
    ∃ f : Fin (2 * r - 1) → Fin n,
      Function.Injective f ∧
      ∀ i j : Fin (2 * r - 1), G.Adj (f i) (f j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val :=
  erdos_saks_sos_core n (Fin n) (Fintype.card_fin n) G hc hr1 hrad

end ErdosSaksSos

/-! ### Adjacency-Rank Lower Bounds from Radius -/

section RadiusRankBounds

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- For every connected graph `G` on `n ≥ 2` vertices, `2 * (rad G - 1) ≤ rkA G`. -/
theorem two_mul_rad_sub_one_le_rkA (h2 : 2 ≤ n) (hc : G.Connected) :
    2 * (rad G - 1) ≤ rkA G := by
  have hr1 : 1 ≤ rad G := rad_pos G h2 hc
  obtain ⟨f, _, hf_adj⟩ := erdos_saks_sos G hc hr1 le_rfl
  let p := 2 * (rad G - 1)
  have hcast_len : p + 1 = 2 * rad G - 1 := by omega
  let f' : Fin (p + 1) → Fin n := fun i => f (Fin.cast hcast_len i)
  refine triangular_walk_le_rkA G f' (fun i => ?_) (fun i j hij => ?_)
  · rw [hf_adj]
    left
    simp [Fin.cast]
  · rw [hf_adj]
    have hlt : i.val < j.val := hij
    simp only [Fin.val_cast, Fin.val_castSucc, Fin.val_succ]
    omega

/-- **Strengthened Rank Bound for `rad(G) ≥ 3`**:
Every connected graph `G` with `3 ≤ rad G` satisfies `5 ≤ rkA G`!
(In particular, no connected graph of radius `3` can have adjacency rank `4`.) -/
theorem five_le_rkA_of_three_le_rad (h2 : 2 ≤ n) (hc : G.Connected) (hrad3 : 3 ≤ rad G) :
    5 ≤ rkA G := by
  obtain ⟨f₀, _, hf₀_adj⟩ := erdos_saks_sos G hc (by omega : 1 ≤ 3) hrad3
  let f : Fin 5 → Fin n := f₀
  have hf_adj : ∀ i j : Fin 5, G.Adj (f i) (f j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val :=
    hf₀_adj
  -- `f : Fin 5 → Fin n` is an induced `P₅`: `f 0 - f 1 - f 2 - f 3 - f 4`.
  -- Since `3 ≤ rad G ≤ ecc G (f 2)`, there exists `z` with `3 ≤ G.dist (f 2) z`.
  obtain ⟨z, hz_ecc⟩ := exists_ecc_eq_dist G (by omega) (f 2)
  have hdist_z : 3 ≤ G.dist (f 2) z := by
    rw [hz_ecc]
    exact hrad3.trans (rad_le_ecc G (f 2))
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist (f 2) z
  have hp3 : 3 ≤ p.length := by omega
  let u : Fin n := p.getVert 2
  let w : Fin n := p.getVert 3
  have hadj_uw : G.Adj u w := p.adj_getVert_succ (by omega : 2 < p.length)
  have hdist_w : G.dist (f 2) w = 3 := by
    have h := dist_getVert_eq hc p hp (Nat.zero_le 3) hp3
    rw [SimpleGraph.Walk.getVert_zero] at h
    exact h
  -- `w` cannot be adjacent to `f 2`, `f 1`, or `f 3` since `G.dist (f 2) w = 3`
  have hnadj_2w : ¬ G.Adj (f 2) w := by
    intro hadj
    have hd1 : G.dist (f 2) w = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
    omega
  have hnadj_1w : ¬ G.Adj (f 1) w := by
    intro hadj
    have hd12 : G.Adj (f 2) (f 1) := (hf_adj 2 1).mpr (by decide)
    have h1 : G.dist (f 2) (f 1) = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hd12
    have h2' : G.dist (f 1) w = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
    have htri : G.dist (f 2) w ≤ G.dist (f 2) (f 1) + G.dist (f 1) w := hc.dist_triangle
    omega
  have hnadj_3w : ¬ G.Adj (f 3) w := by
    intro hadj
    have hd32 : G.Adj (f 2) (f 3) := (hf_adj 2 3).mpr (by decide)
    have h1 : G.dist (f 2) (f 3) = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hd32
    have h2' : G.dist (f 3) w = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
    have htri : G.dist (f 2) w ≤ G.dist (f 2) (f 3) + G.dist (f 3) w := hc.dist_triangle
    omega
  by_cases h04 : G.Adj (f 0) w ∨ G.Adj (f 4) w
  · -- Case 1: `w` is adjacent to `f 0` or `f 4`.
    -- Take rows `![w, f 1, f 0, f 3, f 4]` and columns `![f 0_or_4, ...]` — EVEN SIMPLER!
    -- If `G.Adj (f 0) w`: put `(w, f 0)` at `(0, 0)`?! Wait: what if `G.Adj (f 4) w` too?
    -- Look at rows `r₁ = ![f 1, f 3, f 0, f 4, f 2]` and columns `c₁ = ![f 0, f 4, f 1, f 3, w]`:
    -- Wait: rows `0` (`f 1`) and `1` (`f 3`) on `c₁ = ![f 0, f 4, f 1, f 3, w]` are STILL:
    -- Row `0` (`f 1`): `(1, 0, 0, 0, 0)`!
    -- Row `1` (`f 3`): `(0, 1, 0, 0, 0)`!
    -- Row `2` (`f 0`): `(0, 0, 1, 0, a₀)`!
    -- Row `3` (`f 4`): `(0, 0, 0, 1, a₄)`!
    -- Row `4` (`f 2`): `(0, 0, 1, 1, 0)`!
    -- Look at THAT `5 × 5` matrix `B₁`: its top-left `2 × 2` block is `I₂` with ZEROS to the right,
    -- and its bottom-right `3 × 3` block is:
    -- `[1, 0, a₀; 0, 1, a₄; 1, 1, 0]`, whose `3 × 3` determinant is `-(a₀ + a₄) ≤ -1 ≠ 0`!!
    let rows : Fin 5 → Fin n := ![f 1, f 3, f 0, f 4, f 2]
    let cols : Fin 5 → Fin n := ![f 0, f 4, f 1, f 3, w]
    let B : Matrix (Fin 5) (Fin 5) ℝ := (G.adjMatrix ℝ).submatrix rows cols
    -- Prove `B.mulVec` is injective directly (5 equations in 5 unknowns -> 10 lines, zero `det` expansion!)
    have hinj_B : Function.Injective B.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
      have hrow : ∀ i : Fin 5, ∑ j : Fin 5, B i j * x j = 0 := fun i => by
        simpa [Matrix.mulVec, dotProduct] using congrFun hx i
      have hr0 := hrow 0
      rw [Fin.sum_univ_five] at hr0
      simp [B, rows, cols, SimpleGraph.adjMatrix_apply, hf_adj, hnadj_1w] at hr0
      have hr1 := hrow 1
      rw [Fin.sum_univ_five] at hr1
      simp [B, rows, cols, SimpleGraph.adjMatrix_apply, hf_adj, hnadj_3w] at hr1
      have hr2 := hrow 2
      rw [Fin.sum_univ_five] at hr2
      simp [B, rows, cols, SimpleGraph.adjMatrix_apply, hf_adj] at hr2
      have hr3 := hrow 3
      rw [Fin.sum_univ_five] at hr3
      simp [B, rows, cols, SimpleGraph.adjMatrix_apply, hf_adj] at hr3
      have hr4 := hrow 4
      rw [Fin.sum_univ_five] at hr4
      simp [B, rows, cols, SimpleGraph.adjMatrix_apply, hf_adj, hnadj_2w] at hr4
      have hx234 : x 2 = 0 ∧ x 3 = 0 ∧ x 4 = 0 := by
        by_cases h0w : G.Adj (f 0) w <;> by_cases h4w : G.Adj (f 4) w
        · simp [h0w] at hr2; simp [h4w] at hr3
          exact ⟨by linarith, by linarith, by linarith⟩
        · simp [h0w] at hr2; simp [h4w] at hr3
          exact ⟨by linarith, by linarith, by linarith⟩
        · simp [h0w] at hr2; simp [h4w] at hr3
          exact ⟨by linarith, by linarith, by linarith⟩
        · exfalso
          rcases h04 with h | h
          · exact h0w h
          · exact h4w h
      ext k
      fin_cases k <;> simp only [Pi.zero_apply]
      · exact hr0
      · exact hr1
      · exact hx234.1
      · exact hx234.2.1
      · exact hx234.2.2
    have hrkB : B.rank = 5 := by
      rw [← Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_of_inj hinj_B,
        Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    have hle : B.rank ≤ rkA G := Matrix.rank_submatrix_le (G.adjMatrix ℝ) rows cols
    omega
  · -- Case 2: `¬ G.Adj (f 0) w ∧ ¬ G.Adj (f 4) w`.
    -- Submatrix with rows `![f 0, f 1, f 4, f 3, u]` and columns `![f 1, f 0, f 3, f 4, w]`
    -- is lower triangular with all `1`s on the diagonal!
    push Not at h04
    rcases h04 with ⟨hnadj_0w, hnadj_4w⟩
    let rows : Fin 5 → Fin n := ![f 0, f 1, f 4, f 3, u]
    let cols : Fin 5 → Fin n := ![f 1, f 0, f 3, f 4, w]
    let B : Matrix (Fin 5) (Fin 5) ℝ := (G.adjMatrix ℝ).submatrix rows cols
    have hlow : B.IsLowerTriangular := by
      intro i j hij
      change i < j at hij
      fin_cases i <;> fin_cases j <;>
        simp_all [B, rows, cols, SimpleGraph.adjMatrix_apply]
    have hdiag : ∀ i : Fin 5, B i i = 1 := by
      intro i
      fin_cases i <;>
        simp_all [B, rows, cols, SimpleGraph.adjMatrix_apply]
    have hdet : B.det = 1 := by
      rw [Matrix.det_of_isLowerTriangular B hlow]
      simp [hdiag]
    have hrkB : B.rank = 5 := by
      rw [Matrix.rank_of_det_ne_zero (by rw [hdet]; norm_num), Fintype.card_fin]
    have hle : B.rank ≤ rkA G := Matrix.rank_submatrix_le (G.adjMatrix ℝ) rows cols
    omega

end RadiusRankBounds

/-! ### Theorem A: Sharp `λ₂(G) ≥ 2 cos(π / rad(G))` via Induced-Path Sine Modes -/

section SharpLambda2RadiusBound

/-- Embed a vector on `Fin m` into `Fin n` along an injection `f : Fin m → Fin n`. -/
def embedVec {m n : ℕ} (f : Fin m → Fin n) (g : Fin m → ℝ) (v : Fin n) : ℝ :=
  ∑ a : Fin m, if f a = v then g a else 0

lemma embedVec_apply_image {m n : ℕ} {f : Fin m → Fin n} (hf : Function.Injective f)
    (g : Fin m → ℝ) (a : Fin m) :
    embedVec f g (f a) = g a := by
  unfold embedVec
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hba
    have hne : f b ≠ f a := hf.ne hba
    simp [hne]
  · intro ha; exact (ha (Finset.mem_univ a)).elim

lemma embedVec_dotProduct {m n : ℕ} {f : Fin m → Fin n} (hf : Function.Injective f)
    (g h : Fin m → ℝ) :
    embedVec f g ⬝ᵥ embedVec f h = ∑ a : Fin m, g a * h a := by
  simp only [dotProduct, embedVec]
  have hexp : ∀ v : Fin n,
      (∑ a : Fin m, if f a = v then g a else 0) * (∑ b : Fin m, if f b = v then h b else 0) =
      ∑ a : Fin m, if f a = v then g a * h a else 0 := by
    intro v
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hav : f a = v
    · subst hav
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba
        have hne : f b ≠ f a := hf.ne hba
        simp [hne]
      · intro ha; exact (ha (Finset.mem_univ a)).elim
    · simp [hav]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp

lemma embedVec_quad_adjMatrix {m n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {f : Fin m → Fin n} (_hf : Function.Injective f) (g h : Fin m → ℝ) :
    embedVec f g ⬝ᵥ (G.adjMatrix ℝ *ᵥ embedVec f h) =
      ∑ a : Fin m, ∑ b : Fin m, if G.Adj (f a) (f b) then g a * h b else 0 := by
  rw [SimpleGraph.dotProduct_mulVec_adjMatrix]
  -- Swap `(i, j)` with `(a, b)`
  have h1 : ∀ i j : Fin n,
      (if G.Adj i j then embedVec f g i * embedVec f h j else 0) =
      ∑ a : Fin m, ∑ b : Fin m,
        if f a = i ∧ f b = j ∧ G.Adj i j then g a * h b else 0 := by
    intro i j
    simp only [embedVec]
    by_cases hadj : G.Adj i j
    · simp only [hadj, ↓reduceIte, and_true, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hai : f a = i <;> by_cases hbj : f b = j <;> simp [hai, hbj]
    · simp [hadj]
  simp_rw [h1]
  rw [sum_four_swap]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single (f a)]
  · rw [Finset.sum_eq_single (f b)]
    · simp
    · intro j _ hjb; simp [Ne.symm hjb]
    · intro hb; exact (hb (Finset.mem_univ _)).elim
  · intro i _ hia
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [Ne.symm hia]
  · intro ha; exact (ha (Finset.mem_univ _)).elim

/-- Exact path sine-eigenvector equation on `Fin (2 * r - 1)`:
if `Real.sin ((2 * (r : ℝ)) * φ) = 0` and `2 ≤ r`, then for every `a : Fin (2 * r - 1)`,
`∑ b, (if a + 1 = b ∨ b + 1 = a then sin((b + 1) φ) else 0) = 2 cos φ * sin((a + 1) φ)`. -/
lemma path_sine_row_sum {r : ℕ} (hr2 : 2 ≤ r) {φ : ℝ}
    (hsin_end : Real.sin ((2 * (r : ℝ)) * φ) = 0) (a : Fin (2 * r - 1)) :
    (∑ b : Fin (2 * r - 1),
      if a.val + 1 = b.val ∨ b.val + 1 = a.val then
        Real.sin (((b.val + 1 : ℕ) : ℝ) * φ)
      else 0) =
      2 * Real.cos φ * Real.sin (((a.val + 1 : ℕ) : ℝ) * φ) := by
  have htrig : Real.sin ((a.val : ℝ) * φ) + Real.sin (((a.val + 2 : ℕ) : ℝ) * φ) =
      2 * Real.cos φ * Real.sin (((a.val + 1 : ℕ) : ℝ) * φ) := by
    have h1 : (a.val : ℝ) * φ = ((a.val + 1 : ℕ) : ℝ) * φ - φ := by push_cast; ring
    have h2 : ((a.val + 2 : ℕ) : ℝ) * φ = ((a.val + 1 : ℕ) : ℝ) * φ + φ := by push_cast; ring
    rw [h1, h2, Real.sin_sub, Real.sin_add]
    ring
  rw [← htrig]
  by_cases ha0 : a.val = 0
  · -- Left endpoint `a = 0`
    let b₁ : Fin (2 * r - 1) := ⟨1, by omega⟩
    rw [Finset.sum_eq_single b₁]
    · simp [ha0, b₁]
    · intro b _ hb1
      have hnot : ¬ (a.val + 1 = b.val ∨ b.val + 1 = a.val) := by
        intro h
        rcases h with h | h
        · exact hb1 (Fin.ext (by simp [b₁]; omega))
        · omega
      simp [hnot]
    · intro hb; exact (hb (Finset.mem_univ _)).elim
  · by_cases ha_last : a.val + 1 = 2 * r - 1
    · -- Right endpoint `a = 2 * r - 2`
      let b_prev : Fin (2 * r - 1) := ⟨a.val - 1, by omega⟩
      rw [Finset.sum_eq_single b_prev]
      · have hcond : a.val + 1 = b_prev.val ∨ b_prev.val + 1 = a.val := Or.inr (by simp [b_prev]; omega)
        have hbp1 : b_prev.val + 1 = a.val := by simp [b_prev]; omega
        have ha2 : ((a.val + 2 : ℕ) : ℝ) = 2 * (r : ℝ) := by
          exact_mod_cast (by omega : a.val + 2 = 2 * r)
        simp only [hcond, ↓reduceIte]
        rw [hbp1, ha2, hsin_end, add_zero]
      · intro b _ hbp
        have hnot : ¬ (a.val + 1 = b.val ∨ b.val + 1 = a.val) := by
          intro h
          rcases h with h | h
          · have := b.isLt; omega
          · exact hbp (Fin.ext (by simp [b_prev]; omega))
        simp [hnot]
      · intro hb; exact (hb (Finset.mem_univ _)).elim
    · -- Interior vertex `0 < a.val` and `a.val + 1 < 2 * r - 1`
      let b_prev : Fin (2 * r - 1) := ⟨a.val - 1, by omega⟩
      let b_next : Fin (2 * r - 1) := ⟨a.val + 1, by omega⟩
      have hne_pn : b_prev ≠ b_next := fun h => by
        have hv : b_prev.val = b_next.val := congrArg Fin.val h
        simp [b_prev, b_next] at hv
      have hfilt : (Finset.univ.filter fun b : Fin (2 * r - 1) =>
          a.val + 1 = b.val ∨ b.val + 1 = a.val) = {b_prev, b_next} := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro (h | h)
          · right; exact Fin.ext (by simp [b_next]; omega)
          · left; exact Fin.ext (by simp [b_prev]; omega)
        · rintro (rfl | rfl)
          · right; simp [b_prev]; omega
          · left; simp [b_next]
      rw [← Finset.sum_filter, hfilt, Finset.sum_pair hne_pn]
      have hbp1 : b_prev.val + 1 = a.val := by simp [b_prev]; omega
      have hbn1 : b_next.val + 1 = a.val + 2 := by simp [b_next]
      rw [hbp1, hbn1]

/-- **Theorem A (`sharp_lambda2_radius_bound`)**:
For every connected graph `G : SimpleGraph (Fin n)` with `2 ≤ n` and `2 ≤ rad G`,
`2 * Real.cos (Real.pi / (rad G : ℝ)) ≤ lambda2 G`. -/
theorem sharp_lambda2_radius_bound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h2 : 2 ≤ n) (hc : G.Connected) (hrad2 : 2 ≤ rad G) :
    2 * Real.cos (Real.pi / (rad G : ℝ)) ≤ lambda2 G := by
  let r := rad G
  obtain ⟨f, hf_inj, hf_adj⟩ := erdos_saks_sos G hc (by omega : 1 ≤ r) le_rfl
  let θ₁ : ℝ := Real.pi / (2 * (r : ℝ))
  let θ₂ : ℝ := Real.pi / (r : ℝ)
  let g₁ : Fin (2 * r - 1) → ℝ := fun a => Real.sin (((a.val + 1 : ℕ) : ℝ) * θ₁)
  let g₂ : Fin (2 * r - 1) → ℝ := fun a => Real.sin (((a.val + 1 : ℕ) : ℝ) * θ₂)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrad2
  -- Both `g₁ 0 > 0` and `g₂ 0 > 0`, so `y₁ ≠ 0` and `y₂ ≠ 0`
  let a₀ : Fin (2 * r - 1) := ⟨0, by omega⟩
  have hg₁_pos : 0 < g₁ a₀ := by
    simp only [g₁, a₀, zero_add, Nat.cast_one, one_mul, θ₁]
    refine Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by linarith)) ?_
    rw [div_lt_iff₀ (by linarith)]
    nlinarith [Real.pi_pos]
  have hg₂_pos : 0 < g₂ a₀ := by
    simp only [g₂, a₀, zero_add, Nat.cast_one, one_mul, θ₂]
    refine Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hr_pos) ?_
    rw [div_lt_iff₀ hr_pos]
    nlinarith [Real.pi_pos]
  let y₁ : Fin n → ℝ := embedVec f g₁
  let y₂ : Fin n → ℝ := embedVec f g₂
  have hy₁_ne : y₁ ≠ 0 := fun h0 => by
    have : y₁ (f a₀) = 0 := congrFun h0 (f a₀)
    simp only [y₁, embedVec_apply_image hf_inj] at this
    linarith
  have hy₂_ne : y₂ ≠ 0 := fun h0 => by
    have : y₂ (f a₀) = 0 := congrFun h0 (f a₀)
    simp only [y₂, embedVec_apply_image hf_inj] at this
    linarith
  -- Reversal symmetry proves `y₁ ⬝ᵥ y₂ = 0` without trigonometric sum formulas!
  let rev : Fin (2 * r - 1) ≃ Fin (2 * r - 1) :=
    { toFun := fun a => ⟨2 * r - 2 - a.val, by omega⟩
      invFun := fun a => ⟨2 * r - 2 - a.val, by omega⟩
      left_inv := fun a => Fin.ext (by dsimp; omega)
      right_inv := fun a => Fin.ext (by dsimp; omega) }
  have hrev_g₁ : ∀ a : Fin (2 * r - 1), g₁ (rev a) = g₁ a := by
    intro a
    simp only [g₁, rev, Equiv.coe_fn_mk]
    have hval : (((2 * r - 2 - a.val + 1 : ℕ) : ℝ)) * θ₁ =
        Real.pi - ((a.val + 1 : ℕ) : ℝ) * θ₁ := by
      have hnat : ((2 * r - 2 - a.val + 1 : ℕ) : ℝ) = 2 * (r : ℝ) - ((a.val + 1 : ℕ) : ℝ) := by
        have h1 : (2 * r - 2 - a.val + 1) + (a.val + 1) = 2 * r := by have := a.isLt; omega
        have h1r : ((2 * r - 2 - a.val + 1 : ℕ) : ℝ) + ((a.val + 1 : ℕ) : ℝ) = 2 * (r : ℝ) := by
          exact_mod_cast h1
        linarith
      rw [hnat]
      simp only [θ₁]
      field_simp [ne_of_gt hr_pos]
    rw [hval, Real.sin_pi_sub]
  have hrev_g₂ : ∀ a : Fin (2 * r - 1), g₂ (rev a) = -g₂ a := by
    intro a
    simp only [g₂, rev, Equiv.coe_fn_mk]
    have hval : (((2 * r - 2 - a.val + 1 : ℕ) : ℝ)) * θ₂ =
        -(((a.val + 1 : ℕ) : ℝ) * θ₂) + 2 * Real.pi := by
      have hnat : ((2 * r - 2 - a.val + 1 : ℕ) : ℝ) = 2 * (r : ℝ) - ((a.val + 1 : ℕ) : ℝ) := by
        have h1 : (2 * r - 2 - a.val + 1) + (a.val + 1) = 2 * r := by have := a.isLt; omega
        have h1r : ((2 * r - 2 - a.val + 1 : ℕ) : ℝ) + ((a.val + 1 : ℕ) : ℝ) = 2 * (r : ℝ) := by
          exact_mod_cast h1
        linarith
      rw [hnat]
      simp only [θ₂]
      field_simp [ne_of_gt hr_pos]
      ring
    rw [hval, Real.sin_add_two_pi, Real.sin_neg]
  have horth : y₁ ⬝ᵥ y₂ = 0 := by
    rw [embedVec_dotProduct hf_inj]
    have hsum_rev : ∑ a : Fin (2 * r - 1), g₁ a * g₂ a =
        ∑ a : Fin (2 * r - 1), g₁ (rev a) * g₂ (rev a) :=
      (Equiv.sum_comp rev (fun a => g₁ a * g₂ a)).symm
    have hneg : ∑ a : Fin (2 * r - 1), g₁ (rev a) * g₂ (rev a) =
        -(∑ a : Fin (2 * r - 1), g₁ a * g₂ a) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hrev_g₁ a, hrev_g₂ a]
      ring
    linarith
  -- Quadratic forms of `y₁, y₂` under `G.adjMatrix ℝ`
  have hsin1_end : Real.sin ((2 * (r : ℝ)) * θ₁) = 0 := by
    have : (2 * (r : ℝ)) * θ₁ = Real.pi := by
      simp only [θ₁]; field_simp [ne_of_gt hr_pos]
    rw [this, Real.sin_pi]
  have hsin2_end : Real.sin ((2 * (r : ℝ)) * θ₂) = 0 := by
    have : (2 * (r : ℝ)) * θ₂ = 2 * Real.pi := by
      simp only [θ₂]; field_simp [ne_of_gt hr_pos]
    rw [this, Real.sin_two_pi]
  have hquad_pair : ∀ (h : Fin (2 * r - 1) → ℝ),
      embedVec f h ⬝ᵥ (G.adjMatrix ℝ *ᵥ y₁) =
        (2 * Real.cos θ₁) * (embedVec f h ⬝ᵥ y₁) ∧
      embedVec f h ⬝ᵥ (G.adjMatrix ℝ *ᵥ y₂) =
        (2 * Real.cos θ₂) * (embedVec f h ⬝ᵥ y₂) := by
    intro h
    constructor
    · rw [embedVec_quad_adjMatrix G hf_inj h g₁, embedVec_dotProduct hf_inj h g₁,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hrow : (∑ b : Fin (2 * r - 1), if G.Adj (f a) (f b) then h a * g₁ b else 0) =
          h a * ∑ b : Fin (2 * r - 1),
            if a.val + 1 = b.val ∨ b.val + 1 = a.val then g₁ b else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [hf_adj a b]
        split_ifs <;> ring
      rw [hrow, path_sine_row_sum hrad2 hsin1_end a]
      ring
    · rw [embedVec_quad_adjMatrix G hf_inj h g₂, embedVec_dotProduct hf_inj h g₂,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hrow : (∑ b : Fin (2 * r - 1), if G.Adj (f a) (f b) then h a * g₂ b else 0) =
          h a * ∑ b : Fin (2 * r - 1),
            if a.val + 1 = b.val ∨ b.val + 1 = a.val then g₂ b else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [hf_adj a b]
        split_ifs <;> ring
      rw [hrow, path_sine_row_sum hrad2 hsin2_end a]
      ring
  have hcos_le : Real.cos θ₂ ≤ Real.cos θ₁ := by
    refine Real.cos_le_cos_of_nonneg_of_le_pi ?_ ?_ ?_
    · exact div_nonneg (le_of_lt Real.pi_pos) (by linarith)
    · exact le_of_lt (by
        rw [show θ₂ = Real.pi / (r : ℝ) from rfl, div_lt_iff₀ hr_pos]
        nlinarith [Real.pi_pos])
    · simp only [θ₁, θ₂]
      exact div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) hr_pos (by linarith)
  refine le_lambda2_of_orth_pair G h2 y₁ y₂ hy₁_ne hy₂_ne horth (2 * Real.cos θ₂) fun α β => ?_
  have hy₂₁ : y₂ ⬝ᵥ y₁ = 0 := by rw [dotProduct_comm, horth]
  have hy₁_nn : 0 ≤ y₁ ⬝ᵥ y₁ :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg (y₁ i)
  have hq11 := (hquad_pair g₁).1
  have hq12 := (hquad_pair g₁).2
  have hq21 := (hquad_pair g₂).1
  have hq22 := (hquad_pair g₂).2
  change y₁ ⬝ᵥ (G.adjMatrix ℝ *ᵥ y₁) = (2 * Real.cos θ₁) * (y₁ ⬝ᵥ y₁) at hq11
  change y₁ ⬝ᵥ (G.adjMatrix ℝ *ᵥ y₂) = (2 * Real.cos θ₂) * (y₁ ⬝ᵥ y₂) at hq12
  change y₂ ⬝ᵥ (G.adjMatrix ℝ *ᵥ y₁) = (2 * Real.cos θ₁) * (y₂ ⬝ᵥ y₁) at hq21
  change y₂ ⬝ᵥ (G.adjMatrix ℝ *ᵥ y₂) = (2 * Real.cos θ₂) * (y₂ ⬝ᵥ y₂) at hq22
  rw [horth, mul_zero] at hq12
  rw [hy₂₁, mul_zero] at hq21
  have hdiff :
      (α • y₁ + β • y₂) ⬝ᵥ (G.adjMatrix ℝ *ᵥ (α • y₁ + β • y₂)) -
        (2 * Real.cos θ₂) * ((α • y₁ + β • y₂) ⬝ᵥ (α • y₁ + β • y₂)) =
      2 * (Real.cos θ₁ - Real.cos θ₂) * α ^ 2 * (y₁ ⬝ᵥ y₁) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, horth, hy₂₁, hq11, hq12, hq21, hq22]
    ring
  have hnn : 0 ≤ 2 * (Real.cos θ₁ - Real.cos θ₂) * α ^ 2 * (y₁ ⬝ᵥ y₁) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hcos_le)) (sq_nonneg α)) hy₁_nn
  linarith

end SharpLambda2RadiusBound

/-! ### Resolution and Equality Characterization of Table 1 Conjecture #4 -/

section Table1Conj4

/-- Elementary cosine lower bound `1 - θ² / 2 ≤ Real.cos θ` for all `θ : ℝ`. -/
lemma one_sub_sq_div_two_le_cos (θ : ℝ) : 1 - θ ^ 2 / 2 ≤ Real.cos θ := by
  have hcos : Real.cos θ = 1 - 2 * (Real.sin (θ / 2)) ^ 2 := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring]
    rw [Real.cos_two_mul']
    have hpy : Real.cos (θ / 2) ^ 2 = 1 - Real.sin (θ / 2) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    linarith
  have hsin : (Real.sin (θ / 2)) ^ 2 ≤ (θ / 2) ^ 2 := Real.sin_sq_le_sq
  linarith

/-- Integer power inequality `(r - 1) ^ 8 < 2 ^ (r ^ 2 - 8)` for all `r ≥ 5`. -/
lemma pow_eight_lt_two_pow_sq_sub_eight :
    ∀ {r : ℕ}, 5 ≤ r → (r - 1) ^ 8 < 2 ^ (r ^ 2 - 8) := by
  intro r hr5
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr5
  clear hr5
  induction d with
  | zero => decide
  | succ d ih =>
    -- Compare `(4 + d + 1)^8 ≤ (2 * (4 + d))^8 = 256 * (4 + d)^8 < 2048 * 2^((5+d)^2 - 8) ≤ 2^((5+d+1)^2 - 8)`
    have hbase : 5 + d - 1 = 4 + d := by omega
    have hnext : 5 + (d + 1) - 1 = 5 + d := by omega
    rw [hbase] at ih
    rw [hnext]
    have hle_double : 5 + d ≤ 2 * (4 + d) := by omega
    have hpow_le : (5 + d) ^ 8 ≤ (2 * (4 + d)) ^ 8 := Nat.pow_le_pow_left hle_double 8
    have hmul_pow : (2 * (4 + d)) ^ 8 = 256 * (4 + d) ^ 8 := by ring
    have hexp_split : (5 + (d + 1)) ^ 2 - 8 = (2 * d + 11) + ((5 + d) ^ 2 - 8) := by
      have h1 : 8 ≤ (5 + d) ^ 2 := by nlinarith
      have h2 : (5 + (d + 1)) ^ 2 = (2 * d + 11) + (5 + d) ^ 2 := by ring
      omega
    have h2_11 : 256 < 2 ^ (2 * d + 11) := by
      calc 256 < 2 ^ 11 := by decide
        _ ≤ 2 ^ (2 * d + 11) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [hexp_split, Nat.pow_add]
    calc (5 + d) ^ 8 ≤ 256 * (4 + d) ^ 8 := by rw [← hmul_pow]; exact hpow_le
      _ < 2 ^ (2 * d + 11) * 2 ^ ((5 + d) ^ 2 - 8) :=
          Nat.mul_lt_mul_of_lt_of_lt h2_11 ih

/-- Strict numerical inequality `(r : ℝ) - 1 < (2 * ((r : ℝ) - 1)) ^ (Real.cos (Real.pi / r))`
for all integers `r ≥ 4`. -/
lemma r_sub_one_lt_two_r_sub_two_rpow_cos {r : ℕ} (hr4 : 4 ≤ r) :
    (r : ℝ) - 1 < (2 * ((r : ℝ) - 1)) ^ (Real.cos (Real.pi / (r : ℝ))) := by
  by_cases hr_eq4 : r = 4
  · subst hr_eq4
    norm_num
    have h23 : (2 / 3 : ℝ) < Real.sqrt 2 / 2 := by
      have hsq : ((4 / 3 : ℝ)) ^ 2 < (Real.sqrt 2) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]
        norm_num
      have hlt : (4 / 3 : ℝ) < Real.sqrt 2 :=
        lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg 2) hsq
      linarith
    have h6_rpow : (3 : ℝ) < (6 : ℝ) ^ (2 / 3 : ℝ) := by
      have hcube : (3 : ℝ) ^ (3 : ℕ) < ((6 : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast ((6 : ℝ) ^ (2 / 3 : ℝ)) 3,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]
        norm_num
      exact lt_of_pow_lt_pow_left₀ 3 (Real.rpow_nonneg (by norm_num) _) hcube
    have hmono : (6 : ℝ) ^ (2 / 3 : ℝ) < (6 : ℝ) ^ (Real.sqrt 2 / 2) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 6) h23
    exact lt_trans h6_rpow hmono
  · -- `5 ≤ r`: use `cos(π / r) ≥ 1 - (π / r)² / 2 ≥ 1 - 8 / r²` (since `π ≤ 4`)
    have hr5 : 5 ≤ r := by omega
    let m : ℕ := r - 1
    have hm_ge4 : 4 ≤ m := by omega
    have hm_real : (m : ℝ) = (r : ℝ) - 1 := by
      simp only [m]
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    rw [← hm_real]
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hcos_ge : (((r ^ 2 - 8 : ℕ) : ℝ) / ((r ^ 2 : ℕ) : ℝ)) ≤
        Real.cos (Real.pi / (r : ℝ)) := by
      have h1 := one_sub_sq_div_two_le_cos (Real.pi / (r : ℝ))
      have hpi4 : Real.pi ^ 2 ≤ 16 := by
        have hle4 := Real.pi_le_four
        have hpos := Real.pi_pos
        nlinarith
      have hdiv_le : (Real.pi / (r : ℝ)) ^ 2 / 2 ≤ 8 / ((r : ℝ) ^ 2) := by
        rw [div_pow, div_div]
        have hr2_pos : 0 < (r : ℝ) ^ 2 := by positivity
        calc Real.pi ^ 2 / ((r : ℝ) ^ 2 * 2)
            ≤ 16 / ((r : ℝ) ^ 2 * 2) :=
              div_le_div_of_nonneg_right hpi4 (by positivity)
          _ = 8 / (r : ℝ) ^ 2 := by field_simp [ne_of_gt hr_pos]; ring
      have hcast_num : ((r ^ 2 - 8 : ℕ) : ℝ) = (r : ℝ) ^ 2 - 8 := by
        rw [Nat.cast_sub (by nlinarith : 8 ≤ r ^ 2)]
        push_cast; rfl
      have hcast_den : ((r ^ 2 : ℕ) : ℝ) = (r : ℝ) ^ 2 := by push_cast; rfl
      rw [hcast_num, hcast_den]
      have hrew : ((r : ℝ) ^ 2 - 8) / (r : ℝ) ^ 2 = 1 - 8 / (r : ℝ) ^ 2 := by
        field_simp [ne_of_gt hr_pos]
      linarith
    have h2m_gt1 : (1 : ℝ) < 2 * (m : ℝ) := by
      have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge4
      linarith
    have hrpow_mono :
        (2 * (m : ℝ)) ^ (((r ^ 2 - 8 : ℕ) : ℝ) / ((r ^ 2 : ℕ) : ℝ)) ≤
          (2 * (m : ℝ)) ^ (Real.cos (Real.pi / (r : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le (le_of_lt h2m_gt1) hcos_ge
    suffices hstrict : (m : ℝ) <
        (2 * (m : ℝ)) ^ (((r ^ 2 - 8 : ℕ) : ℝ) / ((r ^ 2 : ℕ) : ℝ)) from
      lt_of_lt_of_le hstrict hrpow_mono
    -- Raise both sides to the integer power `r ^ 2 > 0`
    have hr2_pos_nat : 0 < r ^ 2 := by positivity
    suffices hpow : (m : ℝ) ^ (r ^ 2) <
        ((2 * (m : ℝ)) ^ (((r ^ 2 - 8 : ℕ) : ℝ) / ((r ^ 2 : ℕ) : ℝ))) ^ (r ^ 2) from
      lt_of_pow_lt_pow_left₀ (r ^ 2) (Real.rpow_nonneg (by positivity) _) hpow
    have hrhs_eq :
        ((2 * (m : ℝ)) ^ (((r ^ 2 - 8 : ℕ) : ℝ) / ((r ^ 2 : ℕ) : ℝ))) ^ (r ^ 2) =
          (2 * (m : ℝ)) ^ (r ^ 2 - 8) := by
      rw [← Real.rpow_natCast _ (r ^ 2), ← Real.rpow_mul (by positivity : 0 ≤ 2 * (m : ℝ))]
      have hcancel : (((r ^ 2 - 8 : ℕ) : ℝ) / ((r ^ 2 : ℕ) : ℝ)) * ((r ^ 2 : ℕ) : ℝ) =
          ((r ^ 2 - 8 : ℕ) : ℝ) :=
        div_mul_cancel₀ _ (by exact_mod_cast (ne_of_gt hr2_pos_nat))
      rw [hcancel, Real.rpow_natCast]
    rw [hrhs_eq, mul_pow]
    have hlhs_split : (m : ℝ) ^ (r ^ 2) = (m : ℝ) ^ 8 * (m : ℝ) ^ (r ^ 2 - 8) := by
      rw [← pow_add]
      congr 1
      have : 8 ≤ r ^ 2 := by nlinarith
      omega
    rw [hlhs_split]
    have hm_pow_pos : 0 < (m : ℝ) ^ (r ^ 2 - 8) := by
      have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      positivity
    have hnat_ineq : (m : ℝ) ^ 8 < (2 : ℝ) ^ (r ^ 2 - 8) := by
      exact_mod_cast pow_eight_lt_two_pow_sq_sub_eight hr5
    exact mul_lt_mul_of_pos_right hnat_ineq hm_pow_pos

/-- Strict inequality in Conjecture #4 whenever `3 ≤ rad G`! -/
lemma table1_conj4_strict_of_three_le_rad {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h2 : 2 ≤ n) (hc : G.Connected) (hrad3 : 3 ≤ rad G) :
    (rad G : ℝ) < 1 + (Real.sqrt (rkA G)) ^ (lambda2 G) := by
  by_cases hr_eq3 : rad G = 3
  · -- `rad G = 3`: `5 ≤ rkA G` (`five_le_rkA_of_three_le_rad`) and `1 ≤ lambda2 G` (`cos(π/3) = 1/2`)
    have hrk5 : 5 ≤ rkA G := five_le_rkA_of_three_le_rad G h2 hc hrad3
    have hl2_ge : 1 ≤ lambda2 G := by
      have hthm := sharp_lambda2_radius_bound G h2 hc (by omega)
      rw [hr_eq3, Nat.cast_ofNat, Real.cos_pi_div_three] at hthm
      linarith
    have hsqrt_gt2 : (2 : ℝ) < Real.sqrt (rkA G : ℝ) := by
      have hrk5_real : (4 : ℝ) < (rkA G : ℝ) := by exact_mod_cast (by omega : 4 < rkA G)
      calc (2 : ℝ) = Real.sqrt 4 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        _ < Real.sqrt (rkA G : ℝ) := Real.sqrt_lt_sqrt (by norm_num) hrk5_real
    have hrpow_ge : Real.sqrt (rkA G : ℝ) ≤ (Real.sqrt (rkA G : ℝ)) ^ (lambda2 G) := by
      conv_lhs => rw [← Real.rpow_one (Real.sqrt (rkA G : ℝ))]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) hl2_ge
    rw [hr_eq3]
    push_cast
    linarith
  · -- `4 ≤ rad G`
    have hr4 : 4 ≤ rad G := by omega
    have hrk_ge : 2 * ((rad G : ℝ) - 1) ≤ (rkA G : ℝ) := by
      have hnat := two_mul_rad_sub_one_le_rkA G h2 hc
      have hcast : ((2 * (rad G - 1) : ℕ) : ℝ) = 2 * ((rad G : ℝ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ rad G)]; simp
      rw [← hcast]
      exact_mod_cast hnat
    have hl2_ge : 2 * Real.cos (Real.pi / (rad G : ℝ)) ≤ lambda2 G :=
      sharp_lambda2_radius_bound G h2 hc (by omega)
    have hcos_pos : 0 < Real.cos (Real.pi / (rad G : ℝ)) := by
      have hr_ge4 : (4 : ℝ) ≤ (rad G : ℝ) := by exact_mod_cast hr4
      refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
      · linarith [Real.pi_pos, div_pos Real.pi_pos (by linarith : (0 : ℝ) < (rad G : ℝ))]
      · rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
        nlinarith [Real.pi_pos]
    have hbase_gt1 : (1 : ℝ) < Real.sqrt (2 * ((rad G : ℝ) - 1)) := by
      have hr4_real : (4 : ℝ) ≤ (rad G : ℝ) := by exact_mod_cast hr4
      conv_lhs => rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have hsqrt_le : Real.sqrt (2 * ((rad G : ℝ) - 1)) ≤ Real.sqrt (rkA G : ℝ) :=
      Real.sqrt_le_sqrt hrk_ge
    have hstep1 :
        (Real.sqrt (2 * ((rad G : ℝ) - 1))) ^ (2 * Real.cos (Real.pi / (rad G : ℝ))) ≤
          (Real.sqrt (rkA G : ℝ)) ^ (2 * Real.cos (Real.pi / (rad G : ℝ))) :=
      Real.rpow_le_rpow (Real.sqrt_nonneg _) hsqrt_le (by linarith)
    have hstep2 :
        (Real.sqrt (rkA G : ℝ)) ^ (2 * Real.cos (Real.pi / (rad G : ℝ))) ≤
          (Real.sqrt (rkA G : ℝ)) ^ (lambda2 G) :=
      Real.rpow_le_rpow_of_exponent_le (le_of_lt (lt_of_lt_of_le hbase_gt1 hsqrt_le)) hl2_ge
    have hsq_rpow :
        (Real.sqrt (2 * ((rad G : ℝ) - 1))) ^ (2 * Real.cos (Real.pi / (rad G : ℝ))) =
          (2 * ((rad G : ℝ) - 1)) ^ (Real.cos (Real.pi / (rad G : ℝ))) := by
      have hnn : 0 ≤ 2 * ((rad G : ℝ) - 1) := by
        have : (4 : ℝ) ≤ (rad G : ℝ) := by exact_mod_cast hr4
        linarith
      rw [Real.rpow_mul (Real.sqrt_nonneg _), Real.rpow_two, Real.sq_sqrt hnn]
    have hnum := r_sub_one_lt_two_r_sub_two_rpow_cos hr4
    linarith

/-- **Resolution of Table 1 Conjecture #4 (`arXiv:2611.03879`)**:
For every connected graph `G : SimpleGraph (Fin n)` on `n ≥ 2` vertices,
`rad(G) ≤ 1 + (√(rk(A(G)))) ^ λ₂(G)`. -/
theorem table1_conj4 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h2 : 2 ≤ n) (hc : G.Connected) :
    (rad G : ℝ) ≤ 1 + (Real.sqrt (rkA G)) ^ (lambda2 G) := by
  have hrad_pos : 1 ≤ rad G := rad_pos G h2 hc
  by_cases hr1 : rad G = 1
  · rw [hr1, Nat.cast_one]
    have hnn : 0 ≤ (Real.sqrt (rkA G)) ^ (lambda2 G) :=
      Real.rpow_nonneg (Real.sqrt_nonneg _) _
    linarith
  · by_cases hr2 : rad G = 2
    · rw [hr2, Nat.cast_ofNat]
      have hne_top : G ≠ ⊤ := by
        intro htop
        subst htop
        have hdia1 : dia (⊤ : SimpleGraph (Fin n)) = 1 :=
          (dia_eq_one_iff_top (⊤ : SimpleGraph (Fin n)) h2 hc).mpr rfl
        have := (rad_le_dia (⊤ : SimpleGraph (Fin n)) (by omega)).trans hdia1.le
        omega
      have hl2_nn : 0 ≤ lambda2 G := lambda2_nonneg_of_ne_top G h2 hne_top
      have hrk2 : (2 : ℝ) ≤ (rkA G : ℝ) := by exact_mod_cast two_le_rkA G h2 hc
      have hsqrt_gt1 : (1 : ℝ) < Real.sqrt (rkA G : ℝ) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
      have hrpow_ge1 : (1 : ℝ) ≤ (Real.sqrt (rkA G : ℝ)) ^ (lambda2 G) :=
        Real.one_le_rpow (le_of_lt hsqrt_gt1) hl2_nn
      linarith
    · exact le_of_lt (table1_conj4_strict_of_three_le_rad G h2 hc (by omega))

/-- **Complete Equality Characterization for Table 1 Conjecture #4**:
Equality `rad(G) = 1 + (√(rk(A(G)))) ^ λ₂(G)` holds if and only if `rad(G) = 2 ∧ λ₂(G) = 0`. -/
theorem table1_conj4_eq_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h2 : 2 ≤ n) (hc : G.Connected) :
    (rad G : ℝ) = 1 + (Real.sqrt (rkA G)) ^ (lambda2 G) ↔
      rad G = 2 ∧ lambda2 G = 0 := by
  have hrk2 : (2 : ℝ) ≤ (rkA G : ℝ) := by exact_mod_cast two_le_rkA G h2 hc
  have hsqrt_gt1 : (1 : ℝ) < Real.sqrt (rkA G : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  constructor
  · intro heq
    have hrad_pos : 1 ≤ rad G := rad_pos G h2 hc
    by_cases hr1 : rad G = 1
    · exfalso
      rw [hr1, Nat.cast_one] at heq
      have hpos : 0 < (Real.sqrt (rkA G : ℝ)) ^ (lambda2 G) :=
        Real.rpow_pos_of_pos (by linarith) _
      linarith
    · by_cases hr2 : rad G = 2
      · refine ⟨hr2, ?_⟩
        rw [hr2, Nat.cast_ofNat] at heq
        have hrpow1 : (Real.sqrt (rkA G : ℝ)) ^ (lambda2 G) = 1 := by linarith
        have hne_top : G ≠ ⊤ := by
          intro htop; subst htop
          have hdia1 : dia (⊤ : SimpleGraph (Fin n)) = 1 :=
            (dia_eq_one_iff_top (⊤ : SimpleGraph (Fin n)) h2 hc).mpr rfl
          have := (rad_le_dia (⊤ : SimpleGraph (Fin n)) (by omega)).trans hdia1.le
          omega
        have hl2_nn : 0 ≤ lambda2 G := lambda2_nonneg_of_ne_top G h2 hne_top
        by_contra hl2_ne
        have hl2_pos : 0 < lambda2 G := lt_of_le_of_ne hl2_nn (Ne.symm hl2_ne)
        have hgt1 : (1 : ℝ) < (Real.sqrt (rkA G : ℝ)) ^ (lambda2 G) :=
          Real.one_lt_rpow hsqrt_gt1 hl2_pos
        linarith
      · exfalso
        have hstrict := table1_conj4_strict_of_three_le_rad G h2 hc (by omega)
        linarith
  · rintro ⟨hr2, hl2_0⟩
    rw [hr2, hl2_0, Nat.cast_ofNat, Real.rpow_zero]
    norm_num

end Table1Conj4

end SpectralRandic
