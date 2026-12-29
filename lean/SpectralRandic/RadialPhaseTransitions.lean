module

public import SpectralRandic.InducedPathInterlacing
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

/-!
# Sharp Radial Phase Transitions and Refutations of Table 1 Conjectures #38 and #39

This module resolves **Table 1 Conjectures #38 and #39** of Cazenave
(*Lemmas and Conjectures in Spectral Graph Theory*, `arXiv:2611.03879v2`) in the negative by
establishing complete sharp radius phase-transition dichotomies for both inequalities:

1. **Table 1 Conjecture #38** (`rk(L(G)) ≤ λ₁(G) ^ (2 + rad(G))`):
   - **True for all connected graphs with `rad(G) ≤ 2`** (`table1_conj38_of_rad_le_two`),
     with equality if and only if `n = 2` (`table1_conj38_rad_le_two_eq_iff`).
   - **Refuted by an explicit radial tree `T₄(26)` on `n = 475,255` vertices**
     (`table1_conj38_refuted`, `table1_conj38_counterexample_rad4`, `lambda1_radialTree_4_26_eq`),
     where `rad = 4`, `λ₁ = √78`, `λ₁⁶ = 474,552 < 475,254 = rk(L)`, and **right at the critical
     boundary `rad = 3` by `T₃(125)` on `n = 1,968,876` vertices**
     (`table1_conj38_tree_counterexample_rad3`), where `λ₁ ≤ 181 / 10 = 18.1` and
     `λ₁⁵ ≤ 1,942,642.44901 < 1,968,875 = rk(L)`.
   - **False and diverging to `+∞` across all `k ≥ K` on trees at EVERY fixed radius `r ≥ 3`**
     (`table1_conj38_tendsto_atTop_for_all_rad_ge_three`,
     `table1_conj38_unbounded_for_all_rad_ge_three`).

2. **Table 1 Conjecture #39** (`R(G) ≤ λ₁(G) ^ (1 + rad(G))`):
   - **True for all connected graphs with `rad(G) = 1`** (`table1_conj39_of_rad_eq_one`),
     with equality if and only if `n = 2` (`table1_conj39_rad_eq_one_eq_iff`).
   - **True for all trees with `rad(T) = 2`** (`table1_conj39_of_tree_rad_two`),
     explaining why acyclic searches at radius `2` can never find a counterexample.
   - **Refuted at `rad(G) = 2` by the sibling-matched radial graph `M'(98)` on `n = 9,703`
     vertices** (`table1_conj39_refuted`, `table1_conj39_counterexample_rad2`), where
     `λ₁ ≤ 72 / 5` (`λ₁³ ≤ 373248 / 125 = 2985.984 < 45619 / 15 ≈ 3041.267 < R`), and
     diverging to `+∞` across all `h ≥ H` (`table1_conj39_tendsto_atTop_rad_two`,
     `table1_conj39_unbounded_rad_two`).
   - **Refuted even for trees at `rad(T) = 3` by `T₃(63)` on `n = 254,080` vertices**
     (`table1_conj39_tree_counterexample_rad3`) and diverging to `+∞` across all `k ≥ K` on
     trees at every fixed radius `r ≥ 3` (`table1_conj39_trees_tendsto_atTop_for_all_rad_ge_three`,
     `table1_conj39_trees_unbounded_for_all_rad_ge_three`).
-/

open Matrix Finset SimpleGraph

namespace SpectralRandic

/-! ### Part 1: Perron Two-Step Degree Bounds and Positive Phase-Transition Theorems -/

section PositivePhaseTransitions

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- Two-step Perron expansion: `(G.degree v : ℝ) ≤ λ₁(G)²` for every vertex `v` of a connected graph. -/
lemma degree_le_lambda1_sq (hn : 0 < n) (hc : G.Connected) (v : Fin n) :
    (G.degree v : ℝ) ≤ (lambda1 G) ^ 2 := by
  obtain ⟨z, hz_pos, _, hz_eig⟩ := exists_pos_eigenvector_lambda1 G hn hc
  have hzv_pos : 0 < z v := hz_pos v
  have hstep1 : lambda1 G * z v = ∑ u ∈ G.neighborFinset v, z u := by
    have h := congrFun hz_eig v
    rw [SimpleGraph.adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at h
    exact h.symm
  have hstep2 : (lambda1 G) ^ 2 * z v =
      ∑ u ∈ G.neighborFinset v, ∑ y ∈ G.neighborFinset u, z y := by
    calc (lambda1 G) ^ 2 * z v
        = lambda1 G * (lambda1 G * z v) := by ring
      _ = lambda1 G * ∑ u ∈ G.neighborFinset v, z u := by rw [hstep1]
      _ = ∑ u ∈ G.neighborFinset v, lambda1 G * z u := Finset.mul_sum _ _ _
      _ = ∑ u ∈ G.neighborFinset v, ∑ y ∈ G.neighborFinset u, z y := by
          refine Finset.sum_congr rfl fun u _ => ?_
          have h := congrFun hz_eig u
          rw [SimpleGraph.adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at h
          exact h.symm
  have hge : (G.degree v : ℝ) * z v ≤
      ∑ u ∈ G.neighborFinset v, ∑ y ∈ G.neighborFinset u, z y := by
    calc (G.degree v : ℝ) * z v
        = ∑ _u ∈ G.neighborFinset v, z v := by
            rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
      _ ≤ ∑ u ∈ G.neighborFinset v, ∑ y ∈ G.neighborFinset u, z y := by
            refine Finset.sum_le_sum fun u hu => ?_
            have hv_mem : v ∈ G.neighborFinset u :=
              (SimpleGraph.mem_neighborFinset G u v).mpr
                ((SimpleGraph.mem_neighborFinset G v u).mp hu).symm
            exact Finset.single_le_sum (fun y _ => le_of_lt (hz_pos y)) hv_mem
  rw [← hstep2] at hge
  exact le_of_mul_le_mul_right hge hzv_pos

/-- Strict two-step Perron bound: if `v` has a neighbor `u` of degree `≥ 2`, then
`(G.degree v : ℝ) < λ₁(G)²` strictly. -/
lemma degree_lt_lambda1_sq_of_neighbor_deg_ge_two (hn : 0 < n) (hc : G.Connected)
    (v u : Fin n) (hadj : G.Adj v u) (hdu : 2 ≤ G.degree u) :
    (G.degree v : ℝ) < (lambda1 G) ^ 2 := by
  obtain ⟨z, hz_pos, _, hz_eig⟩ := exists_pos_eigenvector_lambda1 G hn hc
  have hzv_pos : 0 < z v := hz_pos v
  have hstep1 : lambda1 G * z v = ∑ x ∈ G.neighborFinset v, z x := by
    have h := congrFun hz_eig v
    rw [SimpleGraph.adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at h
    exact h.symm
  have hstep2 : (lambda1 G) ^ 2 * z v =
      ∑ x ∈ G.neighborFinset v, ∑ y ∈ G.neighborFinset x, z y := by
    calc (lambda1 G) ^ 2 * z v
        = lambda1 G * (lambda1 G * z v) := by ring
      _ = lambda1 G * ∑ x ∈ G.neighborFinset v, z x := by rw [hstep1]
      _ = ∑ x ∈ G.neighborFinset v, lambda1 G * z x := Finset.mul_sum _ _ _
      _ = ∑ x ∈ G.neighborFinset v, ∑ y ∈ G.neighborFinset x, z y := by
          refine Finset.sum_congr rfl fun x _ => ?_
          have h := congrFun hz_eig x
          rw [SimpleGraph.adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at h
          exact h.symm
  have hu_mem : u ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v u).mpr hadj
  have hv_mem_u : v ∈ G.neighborFinset u :=
    (SimpleGraph.mem_neighborFinset G u v).mpr hadj.symm
  -- Since `G.degree u ≥ 2`, `(G.neighborFinset u).erase v` is nonempty!
  have herase_pos : 0 < ((G.neighborFinset u).erase v).card := by
    rw [Finset.card_erase_of_mem hv_mem_u, SimpleGraph.card_neighborFinset_eq_degree]
    omega
  obtain ⟨w, hw_mem⟩ := Finset.card_pos.mp herase_pos
  have hu_strict : z v < ∑ y ∈ G.neighborFinset u, z y := by
    rw [← Finset.add_sum_erase _ _ hv_mem_u]
    have hw_pos : 0 < ∑ y ∈ (G.neighborFinset u).erase v, z y :=
      lt_of_lt_of_le (hz_pos w)
        (Finset.single_le_sum (fun y _ => le_of_lt (hz_pos y)) hw_mem)
    linarith
  have hlt_sum : (G.degree v : ℝ) * z v <
      ∑ x ∈ G.neighborFinset v, ∑ y ∈ G.neighborFinset x, z y := by
    have hconst : (G.degree v : ℝ) * z v = ∑ _x ∈ G.neighborFinset v, z v := by
      rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
    rw [hconst, ← Finset.add_sum_erase _ _ hu_mem,
      ← Finset.add_sum_erase (G.neighborFinset v) (fun x => ∑ y ∈ G.neighborFinset x, z y) hu_mem]
    have hrest : ∑ _x ∈ (G.neighborFinset v).erase u, z v ≤
        ∑ x ∈ (G.neighborFinset v).erase u, ∑ y ∈ G.neighborFinset x, z y := by
      refine Finset.sum_le_sum fun x hx => ?_
      have hx_nb : x ∈ G.neighborFinset v := Finset.mem_of_mem_erase hx
      have hv_mem_x : v ∈ G.neighborFinset x :=
        (SimpleGraph.mem_neighborFinset G x v).mpr
          ((SimpleGraph.mem_neighborFinset G v x).mp hx_nb).symm
      exact Finset.single_le_sum (fun y _ => le_of_lt (hz_pos y)) hv_mem_x
    linarith
  rw [← hstep2] at hlt_sum
  exact lt_of_mul_lt_mul_right hlt_sum (le_of_lt hzv_pos)

lemma maxDeg_le_lambda1_sq (hn : 0 < n) (hc : G.Connected) :
    (maxDeg G : ℝ) ≤ (lambda1 G) ^ 2 := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun w => G.degree w)
  have hmax : maxDeg G = G.degree v := hv
  rw [hmax]
  exact degree_le_lambda1_sq G hn hc v

lemma center_degree_eq_of_ecc_eq_one (_h2 : 2 ≤ n) (hc : G.Connected)
    {c : Fin n} (hecc : ecc G c = 1) :
    G.degree c = n - 1 := by
  have hnb : G.neighborFinset c = Finset.univ.erase c := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · exact fun hadj => (G.ne_of_adj hadj).symm
    · intro hwc
      have hpos : 0 < G.dist c w := hc.pos_dist_of_ne hwc.symm
      have hle : G.dist c w ≤ 1 := (dist_le_ecc G c w).trans hecc.le
      exact SimpleGraph.dist_eq_one_iff_adj.mp (by omega)
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb,
    Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_fin]

/-- Neighborhood covering bound at eccentricity `2`: `n - 1 ≤ G.degree c * maxDeg G`. -/
lemma card_sub_one_le_deg_mul_maxDeg_of_ecc_eq_two (h2 : 2 ≤ n) (hc : G.Connected)
    {c : Fin n} (hecc : ecc G c = 2) :
    n - 1 ≤ G.degree c * maxDeg G := by
  let B₁ : Finset (Fin n) := insert c (G.neighborFinset c)
  have hc_not_nb : c ∉ G.neighborFinset c := by simp
  have hB₁_card : B₁.card = G.degree c + 1 := by
    rw [Finset.card_insert_of_notMem hc_not_nb, SimpleGraph.card_neighborFinset_eq_degree]
  have hB₁_le : B₁.card ≤ n := (Finset.card_le_univ B₁).trans (by rw [Fintype.card_fin])
  -- Every `w ∈ univ \ B₁` has `G.dist c w = 2`, so `w ∈ (G.neighborFinset u).erase c` for some `u ∈ N(c)`
  have hcov : Finset.univ \ B₁ ⊆
      (G.neighborFinset c).biUnion (fun u => (G.neighborFinset u).erase c) := by
    intro w hw
    have hw_not_B₁ : w ∉ B₁ := (Finset.mem_sdiff.mp hw).2
    have hwc : c ≠ w := fun h => hw_not_B₁ (Finset.mem_insert.mpr (Or.inl h.symm))
    have hnot_adj : ¬ G.Adj c w := fun hadj =>
      hw_not_B₁ (Finset.mem_insert_of_mem ((SimpleGraph.mem_neighborFinset G c w).mpr hadj))
    have hd_gt1 : 1 < G.dist c w := hc.one_lt_dist_of_ne_of_not_adj hwc hnot_adj
    have hd_le2 : G.dist c w ≤ 2 := (dist_le_ecc G c w).trans hecc.le
    have hd2 : G.dist c w = 2 := by omega
    obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist c w
    have hp2 : p.length = 2 := hp.trans hd2
    let u : Fin n := p.getVert 1
    have hcu : G.Adj c u := by
      simpa using p.adj_getVert_succ (by omega : 0 < p.length)
    have huw : G.Adj u w := by
      have h1 := p.adj_getVert_succ (by omega : 1 < p.length)
      have h2' : p.getVert 2 = w := by
        rw [← hp2, SimpleGraph.Walk.getVert_length]
      rwa [h2'] at h1
    refine Finset.mem_biUnion.mpr ⟨u, (SimpleGraph.mem_neighborFinset G c u).mpr hcu, ?_⟩
    exact Finset.mem_erase.mpr ⟨hwc.symm, (SimpleGraph.mem_neighborFinset G u w).mpr huw⟩
  have hcard_sdiff : (Finset.univ \ B₁).card = n - (G.degree c + 1) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ B₁), Finset.card_fin, hB₁_card]
  have hmax_pos : 1 ≤ maxDeg G :=
    (degree_pos_of_connected G h2 hc c).trans
      (Finset.le_sup (f := fun v => G.degree v) (Finset.mem_univ c))
  have hbiUnion_le : ((G.neighborFinset c).biUnion (fun u => (G.neighborFinset u).erase c)).card ≤
      G.degree c * (maxDeg G - 1) := by
    calc ((G.neighborFinset c).biUnion (fun u => (G.neighborFinset u).erase c)).card
        ≤ ∑ u ∈ G.neighborFinset c, ((G.neighborFinset u).erase c).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ G.neighborFinset c, (maxDeg G - 1) := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hc_in_u : c ∈ G.neighborFinset u :=
            (SimpleGraph.mem_neighborFinset G u c).mpr
              ((SimpleGraph.mem_neighborFinset G c u).mp hu).symm
          rw [Finset.card_erase_of_mem hc_in_u, SimpleGraph.card_neighborFinset_eq_degree]
          have hle_max : G.degree u ≤ maxDeg G :=
            Finset.le_sup (f := fun v => G.degree v) (Finset.mem_univ u)
          omega
      _ = G.degree c * (maxDeg G - 1) := by
          simp [SimpleGraph.card_neighborFinset_eq_degree]
  have hle_comb : n - (G.degree c + 1) ≤ G.degree c * (maxDeg G - 1) := by
    rw [← hcard_sdiff]
    exact (Finset.card_le_card hcov).trans hbiUnion_le
  have hexpand : G.degree c * (maxDeg G - 1) + G.degree c = G.degree c * maxDeg G := by
    cases h : maxDeg G with
    | zero => omega
    | succ m => simp; ring
  omega

/-- **Positive Phase of Table 1 Conjecture #38 (`rad(G) ≤ 2`)**:
For every connected graph `G : SimpleGraph (Fin n)` with `2 ≤ n` and `rad G ≤ 2`,
`rk(L(G)) ≤ λ₁(G) ^ (2 + rad(G))`, and the inequality is strict whenever `rad G = 2` (or `n ≥ 3`). -/
theorem table1_conj38_strict_of_rad_eq_two (h2 : 2 ≤ n) (hc : G.Connected) (hrad2 : rad G = 2) :
    (rkLap G : ℝ) < (lambda1 G) ^ (2 + rad G) := by
  rw [rkLap_eq_sub_one G hc, hrad2]
  obtain ⟨c, hce⟩ := exists_center G (by omega)
  have hecc2 : ecc G c = 2 := hce.trans hrad2
  have hcov_nat := card_sub_one_le_deg_mul_maxDeg_of_ecc_eq_two G h2 hc hecc2
  have hcov_real : (n : ℝ) - 1 ≤ (G.degree c : ℝ) * (maxDeg G : ℝ) := by
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [← hcast]
    exact_mod_cast hcov_nat
  -- Since `ecc G c = 2`, there is `w` with `G.dist c w = 2`, giving a neighbor `u` of `c` with `degree u ≥ 2`!
  obtain ⟨w, hcw2⟩ := exists_ecc_eq_dist G (by omega) c
  rw [hecc2] at hcw2
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist c w
  have hp2 : p.length = 2 := hp.trans hcw2
  let u : Fin n := p.getVert 1
  have hcu : G.Adj c u := by simpa using p.adj_getVert_succ (by omega : 0 < p.length)
  have huw : G.Adj u w := by
    have h1 := p.adj_getVert_succ (by omega : 1 < p.length)
    have h2' : p.getVert 2 = w := by rw [← hp2, SimpleGraph.Walk.getVert_length]
    rwa [h2'] at h1
  have hcw_ne : c ≠ w := fun h => by rw [h] at hcw2; simp at hcw2
  have hdu_ge2 : 2 ≤ G.degree u := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hpair_sub : ({c, w} : Finset (Fin n)) ⊆ G.neighborFinset u := by
      intro x hx
      rcases Finset.mem_insert.mp hx with hxc | hxw
      · rw [hxc]
        exact (SimpleGraph.mem_neighborFinset G u c).mpr hcu.symm
      · rw [Finset.mem_singleton.mp hxw]
        exact (SimpleGraph.mem_neighborFinset G u w).mpr huw
    calc 2 = ({c, w} : Finset (Fin n)).card := (Finset.card_pair hcw_ne).symm
      _ ≤ (G.neighborFinset u).card := Finset.card_le_card hpair_sub
  have hdc_lt : (G.degree c : ℝ) < (lambda1 G) ^ 2 :=
    degree_lt_lambda1_sq_of_neighbor_deg_ge_two G (by omega) hc c u hcu hdu_ge2
  have hmax_le : (maxDeg G : ℝ) ≤ (lambda1 G) ^ 2 := maxDeg_le_lambda1_sq G (by omega) hc
  have hmax_pos : 0 < (maxDeg G : ℝ) := by
    have h1 : 2 ≤ maxDeg G :=
      hdu_ge2.trans (Finset.le_sup (f := fun v => G.degree v) (Finset.mem_univ u))
    exact_mod_cast (by omega : 0 < maxDeg G)
  have hl1_sq_pos : 0 < (lambda1 G) ^ 2 :=
    lt_of_le_of_lt (Nat.cast_nonneg _) hdc_lt
  have hprod_lt : (G.degree c : ℝ) * (maxDeg G : ℝ) < (lambda1 G) ^ 2 * (lambda1 G) ^ 2 := by
    calc (G.degree c : ℝ) * (maxDeg G : ℝ)
        < (lambda1 G) ^ 2 * (maxDeg G : ℝ) := mul_lt_mul_of_pos_right hdc_lt hmax_pos
      _ ≤ (lambda1 G) ^ 2 * (lambda1 G) ^ 2 :=
          mul_le_mul_of_nonneg_left hmax_le (le_of_lt hl1_sq_pos)
  have hcast_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [hcast_sub]
  calc (n : ℝ) - 1 ≤ (G.degree c : ℝ) * (maxDeg G : ℝ) := hcov_real
    _ < (lambda1 G) ^ 2 * (lambda1 G) ^ 2 := hprod_lt
    _ = (lambda1 G) ^ (2 + 2) := by ring

theorem table1_conj38_of_rad_le_two (h2 : 2 ≤ n) (hc : G.Connected) (hrad : rad G ≤ 2) :
    (rkLap G : ℝ) ≤ (lambda1 G) ^ (2 + rad G) := by
  have hr1 : 1 ≤ rad G := rad_pos G h2 hc
  by_cases hrad1 : rad G = 1
  · rw [rkLap_eq_sub_one G hc, hrad1, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    obtain ⟨c, hce⟩ := exists_center G (by omega)
    have hdc := center_degree_eq_of_ecc_eq_one G h2 hc (hce.trans hrad1)
    have hl1_sq : (n : ℝ) - 1 ≤ (lambda1 G) ^ 2 := by
      have h := degree_le_lambda1_sq G (by omega) hc c
      rw [hdc, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h
      exact h
    have hl1_ge1 : 1 ≤ lambda1 G := one_le_lambda1 G h2 hc
    have hpow : (lambda1 G) ^ 2 ≤ (lambda1 G) ^ 3 := by nlinarith
    exact hl1_sq.trans hpow
  · have hrad2 : rad G = 2 := by omega
    exact le_of_lt (table1_conj38_strict_of_rad_eq_two G h2 hc hrad2)

/-- Equality characterization for Conjecture #38 in the valid regime `rad(G) ≤ 2`:
`rk(L(G)) = λ₁(G) ^ (2 + rad(G)) ↔ n = 2`. -/
theorem table1_conj38_rad_le_two_eq_iff (h2 : 2 ≤ n) (hc : G.Connected) (hrad : rad G ≤ 2) :
    (rkLap G : ℝ) = (lambda1 G) ^ (2 + rad G) ↔ n = 2 := by
  have hr1 : 1 ≤ rad G := rad_pos G h2 hc
  constructor
  · intro heq
    by_cases hrad2 : rad G = 2
    · exfalso
      have hlt := table1_conj38_strict_of_rad_eq_two G h2 hc hrad2
      linarith
    · have hrad1 : rad G = 1 := by omega
      rw [rkLap_eq_sub_one G hc, hrad1, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at heq
      obtain ⟨c, hce⟩ := exists_center G (by omega)
      have hdc := center_degree_eq_of_ecc_eq_one G h2 hc (hce.trans hrad1)
      have hl1_sq : (n : ℝ) - 1 ≤ (lambda1 G) ^ 2 := by
        have h := degree_le_lambda1_sq G (by omega) hc c
        rw [hdc, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h
        exact h
      have hl1_ge1 : 1 ≤ lambda1 G := one_le_lambda1 G h2 hc
      -- `(n - 1) ≤ λ₁² ≤ λ₁³ = n - 1` forces `λ₁² = λ₁³`, hence `λ₁ = 1`, so `n - 1 ≤ 1`!
      have hcube : (lambda1 G) ^ (2 + 1) = (lambda1 G) ^ 2 * lambda1 G := by ring
      have hprod_nn : 0 ≤ (lambda1 G) ^ 2 * (lambda1 G - 1) :=
        mul_nonneg (sq_nonneg _) (by linarith)
      have hprod_eq0 : (lambda1 G) ^ 2 * (lambda1 G - 1) = 0 := by linarith
      have hl1_eq1 : lambda1 G = 1 := by
        rcases mul_eq_zero.mp hprod_eq0 with hsq0 | hsub0
        · exfalso; nlinarith
        · linarith
      rw [hl1_eq1] at hl1_sq
      norm_num at hl1_sq
      omega
  · intro hn2
    subst hn2
    have htop : G = ⊤ := by
      by_contra hne
      have := three_le_of_connected_ne_top G (by omega) hc hne
      omega
    subst htop
    have hdia1 : dia (⊤ : SimpleGraph (Fin 2)) = 1 :=
      (dia_eq_one_iff_top _ (by omega) hc).mpr rfl
    have hrad1 : rad (⊤ : SimpleGraph (Fin 2)) = 1 :=
      le_antisymm ((rad_le_dia _ (by omega)).trans hdia1.le) (rad_pos _ (by omega) hc)
    rw [rkLap_eq_sub_one _ hc, hrad1, lambda1_top (by omega)]
    norm_num

/-- **Positive Phase of Table 1 Conjecture #39 at `rad(G) = 1`**:
For every connected graph `G : SimpleGraph (Fin n)` with `2 ≤ n` and `rad G = 1`,
`R(G) ≤ λ₁(G) ^ (1 + rad(G))` (`= λ₁(G)²`), with equality if and only if `n = 2`. -/
theorem table1_conj39_of_rad_eq_one (h2 : 2 ≤ n) (hc : G.Connected) (hrad1 : rad G = 1) :
    randic G ≤ (lambda1 G) ^ (1 + rad G) := by
  rw [hrad1]
  obtain ⟨c, hce⟩ := exists_center G (by omega)
  have hdc := center_degree_eq_of_ecc_eq_one G h2 hc (hce.trans hrad1)
  have hl1_sq : (n : ℝ) - 1 ≤ (lambda1 G) ^ 2 := by
    have h := degree_le_lambda1_sq G (by omega) hc c
    rw [hdc, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h
    exact h
  have hR_le : randic G ≤ (n : ℝ) / 2 := randic_le_half_n G h2 hc
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
  change randic G ≤ (lambda1 G) ^ 2
  linarith

/-- Equality characterization for Conjecture #39 in the valid regime `rad(G) = 1`:
`R(G) = λ₁(G) ^ (1 + rad(G)) ↔ n = 2`. -/
theorem table1_conj39_rad_eq_one_eq_iff (h2 : 2 ≤ n) (hc : G.Connected) (hrad1 : rad G = 1) :
    randic G = (lambda1 G) ^ (1 + rad G) ↔ n = 2 := by
  constructor
  · intro heq
    rw [hrad1] at heq
    obtain ⟨c, hce⟩ := exists_center G (by omega)
    have hdc := center_degree_eq_of_ecc_eq_one G h2 hc (hce.trans hrad1)
    have hl1_sq : (n : ℝ) - 1 ≤ (lambda1 G) ^ 2 := by
      have h := degree_le_lambda1_sq G (by omega) hc c
      rw [hdc, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h
      exact h
    have hR_le : randic G ≤ (n : ℝ) / 2 := randic_le_half_n G h2 hc
    change randic G = (lambda1 G) ^ 2 at heq
    have hn_le2 : (n : ℝ) ≤ 2 := by linarith
    have hn_nat_le2 : n ≤ 2 := by exact_mod_cast hn_le2
    omega
  · intro hn2
    subst hn2
    have htop : G = ⊤ := by
      by_contra hne
      have := three_le_of_connected_ne_top G (by omega) hc hne
      omega
    subst htop
    rw [hrad1, randic_top (by omega), lambda1_top (by omega)]
    norm_num

omit [DecidableRel G.Adj] in
/-- Along any edge `x ~ y` of a tree `G`, the distance from any root `c` changes by exactly `±1`. -/
lemma tree_dist_step_of_adj (htree : G.IsTree) (c x y : Fin n) (hadj : G.Adj x y) :
    G.dist c y = G.dist c x + 1 ∨ G.dist c x = G.dist c y + 1 := by
  obtain ⟨p, hp, hp_len⟩ := htree.connected.exists_path_of_dist c x
  obtain ⟨q, hq, hq_len⟩ := htree.connected.exists_path_of_dist c y
  by_cases hx : x ∈ q.support
  · left
    have hcat := htree.isAcyclic.path_concat hp hq hadj hx
    have hlen := congrArg SimpleGraph.Walk.length hcat
    rw [SimpleGraph.Walk.length_concat, hp_len, hq_len] at hlen
    exact hlen
  · right
    have hy := htree.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hp hq hadj hx
    have hcat := htree.isAcyclic.path_concat hq hp hadj.symm hy
    have hlen := congrArg SimpleGraph.Walk.length hcat
    rw [SimpleGraph.Walk.length_concat, hq_len, hp_len] at hlen
    exact hlen

/-- **Positive Phase of Table 1 Conjecture #39 for Trees of Radius `2`**:
Every tree `G` (`G.IsTree`) on `n ≥ 2` vertices with `rad G = 2` satisfies
`R(G) ≤ λ₁(G) ^ (1 + rad(G))` (`= λ₁(G)³`)! -/
theorem table1_conj39_of_tree_rad_two (h2 : 2 ≤ n) (htree : G.IsTree) (hrad2 : rad G = 2) :
    randic G ≤ (lambda1 G) ^ (1 + rad G) := by
  have hc : G.Connected := htree.connected
  obtain ⟨c, hce⟩ := exists_center G (by omega)
  have hecc2 : ecc G c = 2 := hce.trans hrad2
  -- Partition `V` by distance `{0, 1, 2}` from `c`
  -- In a tree of eccentricity `2` at `c`:
  -- 1. Every vertex `w` with `G.dist c w = 2` has `G.degree w = 1`!
  have hleaf_deg1 : ∀ w : Fin n, G.dist c w = 2 → G.degree w = 1 := by
    intro w hdw2
    have hdeg_pos : 1 ≤ G.degree w := degree_pos_of_connected G h2 hc w
    by_contra hgt1
    have hdeg2 : 2 ≤ (G.neighborFinset w).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
    obtain ⟨u₁, hu₁, u₂, hu₂, hu_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset w).card)
    have hadj1 : G.Adj w u₁ := (SimpleGraph.mem_neighborFinset G w u₁).mp hu₁
    have hadj2 : G.Adj w u₂ := (SimpleGraph.mem_neighborFinset G w u₂).mp hu₂
    -- Both `u₁` and `u₂` must have `G.dist c uᵢ = 1`, hence `G.Adj c uᵢ`!
    have hd_u1 : G.Adj c u₁ := by
      have hstep := tree_dist_step_of_adj G htree c w u₁ hadj1
      have hle2 : G.dist c u₁ ≤ 2 := (dist_le_ecc G c u₁).trans hecc2.le
      have hd1 : G.dist c u₁ = 1 := by omega
      exact SimpleGraph.dist_eq_one_iff_adj.mp hd1
    have hd_u2 : G.Adj c u₂ := by
      have hstep := tree_dist_step_of_adj G htree c w u₂ hadj2
      have hle2 : G.dist c u₂ ≤ 2 := (dist_le_ecc G c u₂).trans hecc2.le
      have hd1 : G.dist c u₂ = 1 := by omega
      exact SimpleGraph.dist_eq_one_iff_adj.mp hd1
    -- Construct the 4-cycle `c - u₁ - w - u₂ - c`, contradicting `htree.isAcyclic`!
    have hcw_ne : c ≠ w := fun h => by subst h; simp at hdw2
    have hcu1_ne : c ≠ u₁ := G.ne_of_adj hd_u1
    have hcu2_ne : c ≠ u₂ := G.ne_of_adj hd_u2
    have hwu1_ne : w ≠ u₁ := G.ne_of_adj hadj1
    have hwu2_ne : w ≠ u₂ := G.ne_of_adj hadj2
    let cyc : G.Walk c c :=
      SimpleGraph.Walk.cons hd_u1
        (SimpleGraph.Walk.cons hadj1.symm
          (SimpleGraph.Walk.cons hadj2
            (SimpleGraph.Walk.cons hd_u2.symm SimpleGraph.Walk.nil)))
    have hcyc : cyc.IsCycle := by
      rw [SimpleGraph.Walk.isCycle_def]
      refine ⟨?_, by simp [cyc], ?_⟩
      ·-- `IsTrail`: 4 distinct undirected edges `s(c, u₁), s(u₁, w), s(w, u₂), s(u₂, c)`
        simp [cyc, SimpleGraph.Walk.isTrail_def,
          hcw_ne, hcw_ne.symm, hu_ne, hcu1_ne, hcu2_ne, hwu2_ne]
      · -- `cyc.support.tail.Nodup`: `[u₁, w, u₂, c].Nodup`
        simp [cyc, hu_ne, hwu1_ne.symm, hcu1_ne.symm, hwu2_ne, hcw_ne.symm, hcu2_ne.symm]
    exact htree.isAcyclic cyc hcyc
  -- 2. Every ordered edge `(x, y)` of `G` has `|dist c x - dist c y| = 1`, so one endpoint is in `N(c)`!
  have h2R := two_mul_randic_eq_sum G
  -- Group `2 * randic G` by the unique endpoint `u ∈ G.neighborFinset c` (twice!)
  have hadj_characterize : ∀ x y : Fin n, G.Adj x y →
      (x ∈ G.neighborFinset c ∧ y ∉ G.neighborFinset c) ∨
      (y ∈ G.neighborFinset c ∧ x ∉ G.neighborFinset c) := by
    intro x y hadj
    have hstep := tree_dist_step_of_adj G htree c x y hadj
    have hx_le : G.dist c x ≤ 2 := (dist_le_ecc G c x).trans hecc2.le
    have hy_le : G.dist c y ≤ 2 := (dist_le_ecc G c y).trans hecc2.le
    have hx_nb : x ∈ G.neighborFinset c ↔ G.dist c x = 1 := by
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.dist_eq_one_iff_adj]
    have hy_nb : y ∈ G.neighborFinset c ↔ G.dist c y = 1 := by
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.dist_eq_one_iff_adj]
    rw [hx_nb, hy_nb]
    omega
  have hdouble_eq :
      (∑ x : Fin n, ∑ y : Fin n,
        if G.Adj x y then 1 / Real.sqrt ((G.degree x : ℝ) * (G.degree y : ℝ)) else 0) =
      2 * ∑ u ∈ G.neighborFinset c, ∑ y ∈ G.neighborFinset u,
        1 / Real.sqrt ((G.degree u : ℝ) * (G.degree y : ℝ)) := by
    let wt : Fin n → Fin n → ℝ := fun x y =>
      1 / Real.sqrt ((G.degree x : ℝ) * (G.degree y : ℝ))
    have hwt_sym : ∀ x y, wt x y = wt y x := fun x y => by simp [wt, mul_comm]
    have hsplit_pair : ∀ x y : Fin n,
        (if G.Adj x y then wt x y else 0) =
        (if x ∈ G.neighborFinset c ∧ G.Adj x y then wt x y else 0) +
        (if y ∈ G.neighborFinset c ∧ G.Adj x y then wt x y else 0) := by
      intro x y
      by_cases hadj : G.Adj x y
      · rcases hadj_characterize x y hadj with ⟨hx1, hy1⟩ | ⟨hy1, hx1⟩
        · simp [hadj, hx1, hy1]
        · simp [hadj, hx1, hy1]
      · simp [hadj]
    change (∑ x : Fin n, ∑ y : Fin n, if G.Adj x y then wt x y else 0) =
      2 * ∑ u ∈ G.neighborFinset c, ∑ y ∈ G.neighborFinset u, wt u y
    simp_rw [hsplit_pair, Finset.sum_add_distrib]
    have h1 : (∑ x : Fin n, ∑ y : Fin n,
        if x ∈ G.neighborFinset c ∧ G.Adj x y then wt x y else 0) =
        ∑ u ∈ G.neighborFinset c, ∑ y ∈ G.neighborFinset u, wt u y := by
      have hrow : ∀ x : Fin n,
          (∑ y : Fin n, if x ∈ G.neighborFinset c ∧ G.Adj x y then wt x y else 0) =
          if x ∈ G.neighborFinset c then ∑ y ∈ G.neighborFinset x, wt x y else 0 := by
        intro x
        by_cases hx : x ∈ G.neighborFinset c
        · simp only [hx, true_and, ↓reduceIte, ← Finset.sum_filter]
          congr 1; ext y; simp [SimpleGraph.mem_neighborFinset]
        · simp [hx]
      simp_rw [hrow]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    have h2' : (∑ x : Fin n, ∑ y : Fin n,
        if y ∈ G.neighborFinset c ∧ G.Adj x y then wt x y else 0) =
        ∑ u ∈ G.neighborFinset c, ∑ y ∈ G.neighborFinset u, wt u y := by
      rw [Finset.sum_comm]
      have hswap : ∀ y x : Fin n,
          (if y ∈ G.neighborFinset c ∧ G.Adj x y then wt x y else 0) =
          (if y ∈ G.neighborFinset c ∧ G.Adj y x then wt y x else 0) := by
        intro y x
        simp only [G.adj_comm, hwt_sym]
      simp_rw [hswap]
      exact h1
    rw [h1, h2']
    ring
  have hR_sum : randic G =
      ∑ u ∈ G.neighborFinset c, ∑ y ∈ G.neighborFinset u,
        1 / Real.sqrt ((G.degree u : ℝ) * (G.degree y : ℝ)) := by
    linarith
  -- Bound each `u ∈ G.neighborFinset c` contribution by `√(maxDeg G) ≤ λ₁(G)`!
  have hdc_pos : 1 ≤ G.degree c := degree_pos_of_connected G h2 hc c
  have hmax_ge1 : 1 ≤ maxDeg G :=
    hdc_pos.trans (Finset.le_sup (f := fun v => G.degree v) (Finset.mem_univ c))
  have hu_bound : ∀ u ∈ G.neighborFinset c,
      (∑ y ∈ G.neighborFinset u,
        1 / Real.sqrt ((G.degree u : ℝ) * (G.degree y : ℝ))) ≤
      Real.sqrt (maxDeg G : ℝ) := by
    intro u hu
    have hcu : G.Adj c u := (SimpleGraph.mem_neighborFinset G c u).mp hu
    have hc_in_u : c ∈ G.neighborFinset u :=
      (SimpleGraph.mem_neighborFinset G u c).mpr hcu.symm
    -- Every `y ∈ (G.neighborFinset u).erase c` has `G.dist c y = 2`, hence `G.degree y = 1`!
    have hy_deg1 : ∀ y ∈ (G.neighborFinset u).erase c, G.degree y = 1 := by
      intro y hy
      have hy_ne_c : y ≠ c := (Finset.mem_erase.mp hy).1
      have huy : G.Adj u y := (SimpleGraph.mem_neighborFinset G u y).mp (Finset.mem_of_mem_erase hy)
      have hdu1 : G.dist c u = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hcu
      have hstep := tree_dist_step_of_adj G htree c u y huy
      have hdy_ne0 : G.dist c y ≠ 0 :=
        ne_of_gt (hc.pos_dist_of_ne hy_ne_c.symm)
      have hdy2 : G.dist c y = 2 := by omega
      exact hleaf_deg1 y hdy2
    rw [← Finset.add_sum_erase _ _ hc_in_u]
    have hdu_pos : 0 < (G.degree u : ℝ) := by
      have h1 := degree_pos_of_connected G h2 hc u
      exact_mod_cast (by omega : 0 < G.degree u)
    have hdu_le_max : (G.degree u : ℝ) ≤ (maxDeg G : ℝ) := by
      exact_mod_cast Finset.le_sup (f := fun v => G.degree v) (Finset.mem_univ u)
    have hterm_c : 1 / Real.sqrt ((G.degree u : ℝ) * (G.degree c : ℝ)) ≤
        1 / Real.sqrt (G.degree u : ℝ) := by
      have hdc_ge1 : (1 : ℝ) ≤ (G.degree c : ℝ) := by exact_mod_cast hdc_pos
      have hmul_ge : (G.degree u : ℝ) ≤ (G.degree u : ℝ) * (G.degree c : ℝ) :=
        le_mul_of_one_le_right (le_of_lt hdu_pos) hdc_ge1
      exact div_le_div_of_nonneg_left (by norm_num)
        (Real.sqrt_pos.mpr hdu_pos) (Real.sqrt_le_sqrt hmul_ge)
    have herase_sum : (∑ y ∈ (G.neighborFinset u).erase c,
        1 / Real.sqrt ((G.degree u : ℝ) * (G.degree y : ℝ))) =
        (((G.degree u - 1 : ℕ) : ℝ)) * (1 / Real.sqrt (G.degree u : ℝ)) := by
      have hcongr : ∀ y ∈ (G.neighborFinset u).erase c,
          1 / Real.sqrt ((G.degree u : ℝ) * (G.degree y : ℝ)) =
            1 / Real.sqrt (G.degree u : ℝ) := by
        intro y hy
        rw [hy_deg1 y hy, Nat.cast_one, mul_one]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
        Finset.card_erase_of_mem hc_in_u, SimpleGraph.card_neighborFinset_eq_degree,
        nsmul_eq_mul]
    have hcast_u : ((G.degree u - 1 : ℕ) : ℝ) = (G.degree u : ℝ) - 1 := by
      rw [Nat.cast_sub (degree_pos_of_connected G h2 hc u), Nat.cast_one]
    rw [herase_sum, hcast_u]
    calc 1 / Real.sqrt ((G.degree u : ℝ) * (G.degree c : ℝ)) +
          ((G.degree u : ℝ) - 1) * (1 / Real.sqrt (G.degree u : ℝ))
        ≤ 1 / Real.sqrt (G.degree u : ℝ) +
          ((G.degree u : ℝ) - 1) * (1 / Real.sqrt (G.degree u : ℝ)) := by linarith
      _ = (G.degree u : ℝ) / Real.sqrt (G.degree u : ℝ) := by ring
      _ = Real.sqrt (G.degree u : ℝ) := by
          have hs_ne : Real.sqrt (G.degree u : ℝ) ≠ 0 :=
            ne_of_gt (Real.sqrt_pos.mpr hdu_pos)
          rw [div_eq_iff hs_ne, Real.mul_self_sqrt (le_of_lt hdu_pos)]
      _ ≤ Real.sqrt (maxDeg G : ℝ) := Real.sqrt_le_sqrt hdu_le_max
  have hR_le : randic G ≤ (G.degree c : ℝ) * Real.sqrt (maxDeg G : ℝ) := by
    rw [hR_sum]
    calc (∑ u ∈ G.neighborFinset c, ∑ y ∈ G.neighborFinset u,
          1 / Real.sqrt ((G.degree u : ℝ) * (G.degree y : ℝ)))
        ≤ ∑ _u ∈ G.neighborFinset c, Real.sqrt (maxDeg G : ℝ) :=
          Finset.sum_le_sum hu_bound
      _ = (G.degree c : ℝ) * Real.sqrt (maxDeg G : ℝ) := by
          rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
  have hdc_le_l1 : (G.degree c : ℝ) ≤ (lambda1 G) ^ 2 :=
    degree_le_lambda1_sq G (by omega) hc c
  have hsqrt_max_le_l1 : Real.sqrt (maxDeg G : ℝ) ≤ lambda1 G := by
    have hl1_pos := lambda1_pos G h2 hc
    rw [← Real.sqrt_sq (le_of_lt hl1_pos)]
    exact Real.sqrt_le_sqrt (maxDeg_le_lambda1_sq G (by omega) hc)
  rw [hrad2]
  calc randic G ≤ (G.degree c : ℝ) * Real.sqrt (maxDeg G : ℝ) := hR_le
    _ ≤ (lambda1 G) ^ 2 * lambda1 G :=
        mul_le_mul hdc_le_l1 hsqrt_max_le_l1 (Real.sqrt_nonneg _) (sq_nonneg _)
    _ = (lambda1 G) ^ (1 + 2) := by ring

end PositivePhaseTransitions

/-! ### Part 2: Heap-Indexed Spherically Symmetric Radial Trees `radialTree r k` -/

section RadialTree

/-- Order `N(r, k) = 1 + k + k² + ⋯ + kʳ` of the spherically symmetric `k`-ary radial tree of depth `r`. -/
def radialTreeOrder : ℕ → ℕ → ℕ
  | 0, _ => 1
  | r + 1, k => 1 + k * radialTreeOrder r k

lemma radialTreeOrder_pos (r k : ℕ) : 1 ≤ radialTreeOrder r k := by
  cases r with
  | zero => simp [radialTreeOrder]
  | succ r => simp [radialTreeOrder]

lemma two_le_radialTreeOrder {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    2 ≤ radialTreeOrder r k := by
  cases r with
  | zero => omega
  | succ r =>
    have h1 := radialTreeOrder_pos r k
    have hmul : 1 ≤ k * radialTreeOrder r k := Nat.mul_pos hk (by omega)
    simp only [radialTreeOrder]
    omega

lemma radialTreeOrder_sub_prev (r k : ℕ) :
    radialTreeOrder (r + 1) k - radialTreeOrder r k = k ^ (r + 1) := by
  induction r with
  | zero => simp [radialTreeOrder]
  | succ r ih =>
    have hle : radialTreeOrder r k ≤ radialTreeOrder (r + 1) k := by
      have : radialTreeOrder (r + 1) k - radialTreeOrder r k = k ^ (r + 1) := ih
      by_cases hk0 : k = 0
      · subst hk0; cases r <;> simp [radialTreeOrder]
      · have hpos : 0 < k ^ (r + 1) := Nat.pow_pos (by omega)
        omega
    calc radialTreeOrder (r + 2) k - radialTreeOrder (r + 1) k
        = (1 + k * radialTreeOrder (r + 1) k) - (1 + k * radialTreeOrder r k) := rfl
      _ = k * (radialTreeOrder (r + 1) k - radialTreeOrder r k) := by
          rw [Nat.add_sub_add_left, ← Nat.mul_sub_left_distrib]
      _ = k * k ^ (r + 1) := by rw [ih]
      _ = k ^ (r + 2) := by ring

lemma pow_add_one_le_radialTreeOrder (r k : ℕ) :
    k ^ (r + 1) + 1 ≤ radialTreeOrder (r + 1) k := by
  have hsub := radialTreeOrder_sub_prev r k
  have hpos := radialTreeOrder_pos r k
  by_cases hk0 : k = 0
  · subst hk0
    rw [Nat.zero_pow (by omega : 0 < r + 1), zero_add]
    exact radialTreeOrder_pos (r + 1) 0
  · have hkpos : 0 < k ^ (r + 1) := Nat.pow_pos (by omega)
    omega

/-- Heap-indexed spherically symmetric `k`-ary radial tree `T_r(k)` on `Fin (radialTreeOrder r k)`:
root `0`, and each `v > 0` has parent `(v - 1) / k`. -/
def radialTree (r k : ℕ) : SimpleGraph (Fin (radialTreeOrder r k)) where
  Adj u v :=
    (0 < v.val ∧ (v.val - 1) / k = u.val) ∨
    (0 < u.val ∧ (u.val - 1) / k = v.val)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨hpos, heq⟩ | ⟨hpos, heq⟩ <;>
    · have hle : (u.val - 1) / k ≤ u.val - 1 := Nat.div_le_self _ _
      omega⟩

instance (r k : ℕ) : DecidableRel (radialTree r k).Adj := by
  intro u v
  unfold radialTree
  infer_instance

/-- Structural recursion computing the depth of vertex index `v` in a `k`-ary heap of depth `≤ r`. -/
def layerOf (k : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | r + 1, v => if v = 0 then 0 else layerOf k r ((v - 1) / k) + 1

lemma layerOf_succ_def (k r v : ℕ) :
    layerOf k (r + 1) v = if v = 0 then 0 else layerOf k r ((v - 1) / k) + 1 := rfl

lemma parent_lt_prev {r k v : ℕ} (hk : 1 ≤ k) (hv_pos : 0 < v)
    (hv_lt : v < radialTreeOrder (r + 1) k) :
    (v - 1) / k < radialTreeOrder r k := by
  simp only [radialTreeOrder] at hv_lt
  exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [mul_comm]; omega)

lemma layerOf_succ_eq {k : ℕ} (hk : 1 ≤ k) :
    ∀ (r v : ℕ), v < radialTreeOrder r k → layerOf k (r + 1) v = layerOf k r v
  | 0, v, hv => by
    have hv0 : v = 0 := by simp [radialTreeOrder] at hv; omega
    subst hv0; simp [layerOf]
  | r + 1, v, hv => by
    by_cases hv0 : v = 0
    · subst hv0; simp [layerOf]
    · have hparent := parent_lt_prev hk (by omega) hv
      rw [layerOf_succ_def k (r + 1) v, layerOf_succ_def k r v]
      simp only [hv0, ↓reduceIte]
      rw [layerOf_succ_eq hk r ((v - 1) / k) hparent]

lemma layerOf_parent {r k v : ℕ} (hk : 1 ≤ k) (hv_pos : 0 < v)
    (hv_lt : v < radialTreeOrder r k) :
    layerOf k r v = layerOf k r ((v - 1) / k) + 1 := by
  cases r with
  | zero => simp [radialTreeOrder] at hv_lt; omega
  | succ r =>
    have hv_ne0 : v ≠ 0 := by omega
    have hparent := parent_lt_prev hk hv_pos hv_lt
    rw [layerOf_succ_def k r v]
    simp only [hv_ne0, ↓reduceIte]
    rw [layerOf_succ_eq hk r ((v - 1) / k) hparent]

lemma layerOf_le (k : ℕ) : ∀ (r v : ℕ), layerOf k r v ≤ r
  | 0, _ => le_rfl
  | r + 1, v => by
    simp only [layerOf]
    split_ifs
    · omega
    · have := layerOf_le k r ((v - 1) / k); omega

lemma layerOf_eq_zero_iff {k : ℕ} :
    ∀ (r v : ℕ), v < radialTreeOrder r k → (layerOf k r v = 0 ↔ v = 0)
  | 0, v, hv => by simp [radialTreeOrder] at hv; simp [layerOf, hv]
  | r + 1, v, _ => by
    simp only [layerOf]
    by_cases hv0 : v = 0 <;> simp [hv0]

lemma layerOf_lt_iff {k : ℕ} (hk : 1 ≤ k) :
    ∀ (r v : ℕ), v < radialTreeOrder (r + 1) k →
      (layerOf k (r + 1) v ≤ r ↔ v < radialTreeOrder r k)
  | 0, v, _ => by
    simp only [layerOf, radialTreeOrder, Nat.le_zero]
    by_cases hv0 : v = 0 <;> simp [hv0]
  | r + 1, v, hv => by
    by_cases hv0 : v = 0
    · subst hv0
      simp only [layerOf, ↓reduceIte, zero_le, true_iff]
      have := radialTreeOrder_pos (r + 1) k
      omega
    · have hparent := parent_lt_prev hk (by omega) hv
      have ih := layerOf_lt_iff hk r ((v - 1) / k) hparent
      rw [layerOf_succ_def k (r + 1) v]
      simp only [hv0, ↓reduceIte]
      have hdiv_iff : (v - 1) / k < radialTreeOrder r k ↔ v < 1 + k * radialTreeOrder r k := by
        rw [Nat.div_lt_iff_lt_mul (by omega), mul_comm]
        omega
      change layerOf k (r + 1) ((v - 1) / k) + 1 ≤ r + 1 ↔ v < 1 + k * radialTreeOrder r k
      omega

lemma layerOf_eq_max_iff {r k v : ℕ} (hk : 1 ≤ k)
    (hv : v < radialTreeOrder (r + 1) k) :
    layerOf k (r + 1) v = r + 1 ↔ radialTreeOrder r k ≤ v := by
  have hle := layerOf_le k (r + 1) v
  have hlt := layerOf_lt_iff hk r v hv
  omega

/-- Top-level branch `∈ {1, ..., k}` for non-root vertices `v > 0`. -/
def branchOf (k : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | r + 1, v => if v = 0 then 0 else if v ≤ k then v else branchOf k r ((v - 1) / k)

lemma branchOf_succ_def (k r v : ℕ) :
    branchOf k (r + 1) v =
      if v = 0 then 0 else if v ≤ k then v else branchOf k r ((v - 1) / k) := rfl

lemma branchOf_succ_eq {k : ℕ} (hk : 1 ≤ k) :
    ∀ (r v : ℕ), v < radialTreeOrder r k → branchOf k (r + 1) v = branchOf k r v
  | 0, v, hv => by
    have hv0 : v = 0 := by simp [radialTreeOrder] at hv; omega
    subst hv0; simp [branchOf]
  | r + 1, v, hv => by
    by_cases hv0 : v = 0
    · subst hv0; simp [branchOf]
    · by_cases hvk : v ≤ k
      · simp [branchOf, hv0, hvk]
      · have hparent := parent_lt_prev hk (by omega) hv
        rw [branchOf_succ_def k (r + 1) v, branchOf_succ_def k r v]
        simp only [hv0, hvk, ↓reduceIte]
        exact branchOf_succ_eq hk r ((v - 1) / k) hparent

lemma branchOf_bounds {k : ℕ} (hk : 1 ≤ k) :
    ∀ (r v : ℕ), 0 < v → v < radialTreeOrder r k →
      1 ≤ branchOf k r v ∧ branchOf k r v ≤ k
  | 0, v, hv0, hv => by simp [radialTreeOrder] at hv; omega
  | r + 1, v, hv0, hv => by
    have hv_ne0 : v ≠ 0 := by omega
    by_cases hvk : v ≤ k
    · simp [branchOf, hv_ne0, hvk]; omega
    · have hparent_lt := parent_lt_prev hk hv0 hv
      have hparent_pos : 0 < (v - 1) / k :=
        Nat.div_pos (by omega) (by omega)
      rw [branchOf_succ_def k r v]
      simp only [hv_ne0, hvk, ↓reduceIte]
      exact branchOf_bounds hk r ((v - 1) / k) hparent_pos hparent_lt

lemma branchOf_parent {r k v : ℕ} (hk : 1 ≤ k) (hvk : k < v)
    (hv_lt : v < radialTreeOrder r k) :
    branchOf k r v = branchOf k r ((v - 1) / k) := by
  cases r with
  | zero => simp [radialTreeOrder] at hv_lt; omega
  | succ r =>
    have hv_ne0 : v ≠ 0 := by omega
    have hnot_le : ¬ (v ≤ k) := by omega
    have hparent := parent_lt_prev hk (by omega) hv_lt
    rw [branchOf_succ_def k r v]
    simp only [hv_ne0, hnot_le, ↓reduceIte]
    rw [branchOf_succ_eq hk r ((v - 1) / k) hparent]

/-- Leftmost leaf at depth `r` in top branch `b ∈ {1, ..., k}`. -/
def branchLeaf (k : ℕ) (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => b
  | r + 2 => k * branchLeaf k b (r + 1) + 1

lemma branchLeaf_props {k b : ℕ} (hk : 1 ≤ k) (hb1 : 1 ≤ b) (hbk : b ≤ k) :
    ∀ (r : ℕ), 1 ≤ r →
      branchLeaf k b r < radialTreeOrder r k ∧
      layerOf k r (branchLeaf k b r) = r ∧
      branchOf k r (branchLeaf k b r) = b
  | 0, hr => by omega
  | 1, _ => by
    have hlt : b < radialTreeOrder 1 k := by simp [radialTreeOrder]; omega
    refine ⟨hlt, ?_, ?_⟩
    · have hv_ne0 : b ≠ 0 := by omega
      simp [branchLeaf, layerOf, hv_ne0]
    · have hv_ne0 : b ≠ 0 := by omega
      simp [branchLeaf, branchOf, hv_ne0, hbk]
  | r + 2, _ => by
    obtain ⟨hlt_prev, hlay_prev, hbr_prev⟩ := branchLeaf_props hk hb1 hbk (r + 1) (by omega)
    have hpos_prev : 0 < branchLeaf k b (r + 1) := by
      by_contra h0
      have heq0 : branchLeaf k b (r + 1) = 0 := by omega
      have hlay0 := (layerOf_eq_zero_iff (r + 1) _ hlt_prev).mpr heq0
      omega
    have hlt_cur : k * branchLeaf k b (r + 1) + 1 < radialTreeOrder (r + 2) k := by
      change k * branchLeaf k b (r + 1) + 1 < 1 + k * radialTreeOrder (r + 1) k
      nlinarith
    have hdiv_cur : (k * branchLeaf k b (r + 1) + 1 - 1) / k = branchLeaf k b (r + 1) := by
      simp [Nat.mul_div_right _ (by omega : 0 < k)]
    have hgt_k : k < k * branchLeaf k b (r + 1) + 1 := by nlinarith
    refine ⟨hlt_cur, ?_, ?_⟩
    · change layerOf k (r + 2) (k * branchLeaf k b (r + 1) + 1) = r + 2
      rw [layerOf_parent hk (by omega) hlt_cur, hdiv_cur,
        layerOf_succ_eq hk (r + 1) _ hlt_prev, hlay_prev]
    · change branchOf k (r + 2) (k * branchLeaf k b (r + 1) + 1) = b
      rw [branchOf_parent hk hgt_k hlt_cur, hdiv_cur,
        branchOf_succ_eq hk (r + 1) _ hlt_prev, hbr_prev]

/-! ### Exact Neighborhoods, Degrees, Tree Property, and Radius of `radialTree r k` -/

/-- The `k` children of an internal vertex `u` (`u.val < radialTreeOrder r k`) inside
`radialTree (r + 1) k`. -/
def childrenFinset (r k : ℕ) (_hk : 1 ≤ k) (u : Fin (radialTreeOrder (r + 1) k))
    (hu : u.val < radialTreeOrder r k) :
    Finset (Fin (radialTreeOrder (r + 1) k)) :=
  Finset.univ.map
    ⟨fun c : Fin k => ⟨k * u.val + 1 + c.val, by
        simp only [radialTreeOrder]
        have := c.isLt
        nlinarith⟩,
      fun c₁ c₂ h => by
        have hv := congrArg Fin.val h
        dsimp at hv
        exact Fin.ext (by omega)⟩

lemma mem_childrenFinset_iff {r k : ℕ} (hk : 1 ≤ k)
    (u v : Fin (radialTreeOrder (r + 1) k)) (hu : u.val < radialTreeOrder r k) :
    v ∈ childrenFinset r k hk u hu ↔ 0 < v.val ∧ (v.val - 1) / k = u.val := by
  simp only [childrenFinset, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨c, hc⟩
    have hv_eq : v.val = k * u.val + 1 + c.val := (congrArg Fin.val hc).symm
    refine ⟨by omega, ?_⟩
    have h1 : v.val - 1 = c.val + k * u.val := by omega
    rw [h1, Nat.add_mul_div_left _ _ (by omega : 0 < k),
      Nat.div_eq_zero_iff.mpr (Or.inr c.isLt), zero_add]
  · rintro ⟨hv_pos, hdiv⟩
    let c_val := (v.val - 1) % k
    have hc_lt : c_val < k := Nat.mod_lt _ (by omega)
    refine ⟨⟨c_val, hc_lt⟩, Fin.ext ?_⟩
    have hdm := Nat.div_add_mod (v.val - 1) k
    rw [hdiv] at hdm
    change k * u.val + 1 + c_val = v.val
    omega

lemma card_childrenFinset {r k : ℕ} (hk : 1 ≤ k)
    (u : Fin (radialTreeOrder (r + 1) k)) (hu : u.val < radialTreeOrder r k) :
    (childrenFinset r k hk u hu).card = k := by
  simp [childrenFinset]

lemma neighborFinset_radialTree_root (r k : ℕ) (hk : 1 ≤ k) :
    (radialTree (r + 1) k).neighborFinset ⟨0, by simp [radialTreeOrder]⟩ =
      childrenFinset r k hk ⟨0, by simp [radialTreeOrder]⟩
        (by dsimp; linarith [radialTreeOrder_pos r k]) := by
  ext v
  rw [SimpleGraph.mem_neighborFinset, mem_childrenFinset_iff]
  simp [radialTree]

lemma neighborFinset_radialTree_internal (r k : ℕ) (hk : 1 ≤ k)
    (u : Fin (radialTreeOrder (r + 1) k)) (hu_pos : 0 < u.val)
    (hu_int : u.val < radialTreeOrder r k) :
    (radialTree (r + 1) k).neighborFinset u =
      insert ⟨(u.val - 1) / k, lt_trans (parent_lt_prev hk hu_pos u.isLt)
        (by simp [radialTreeOrder]; nlinarith [radialTreeOrder_pos r k])⟩
        (childrenFinset r k hk u hu_int) := by
  ext v
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, mem_childrenFinset_iff]
  simp only [radialTree, Fin.ext_iff, hu_pos, true_and]
  tauto

lemma parent_notMem_childrenFinset (r k : ℕ) (hk : 1 ≤ k)
    (u : Fin (radialTreeOrder (r + 1) k)) (hu_pos : 0 < u.val)
    (hu_int : u.val < radialTreeOrder r k) :
    (⟨(u.val - 1) / k, lt_trans (parent_lt_prev hk hu_pos u.isLt)
      (by simp [radialTreeOrder]; nlinarith [radialTreeOrder_pos r k])⟩ :
        Fin (radialTreeOrder (r + 1) k)) ∉ childrenFinset r k hk u hu_int := by
  rw [mem_childrenFinset_iff]
  rintro ⟨_, hdiv⟩
  dsimp at hdiv
  have h1 : (u.val - 1) / k ≤ u.val - 1 := Nat.div_le_self _ _
  have h2 : ((u.val - 1) / k - 1) / k ≤ (u.val - 1) / k - 1 := Nat.div_le_self _ _
  omega

lemma neighborFinset_radialTree_leaf (r k : ℕ) (hk : 1 ≤ k)
    (u : Fin (radialTreeOrder (r + 1) k)) (hu_leaf : radialTreeOrder r k ≤ u.val) :
    (radialTree (r + 1) k).neighborFinset u =
      {⟨(u.val - 1) / k, lt_trans (parent_lt_prev hk
        (lt_of_lt_of_le (radialTreeOrder_pos r k) hu_leaf) u.isLt)
        (by simp [radialTreeOrder]; nlinarith [radialTreeOrder_pos r k])⟩} := by
  have hu_pos : 0 < u.val := lt_of_lt_of_le (radialTreeOrder_pos r k) hu_leaf
  ext v
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
  simp only [radialTree, Fin.ext_iff]
  constructor
  · rintro (⟨hv_pos, hdiv⟩ | ⟨_, hdiv⟩)
    · exfalso
      have hlt := parent_lt_prev hk hv_pos v.isLt
      omega
    · omega
  · intro hv_eq
    right
    exact ⟨hu_pos, hv_eq.symm⟩

lemma degree_radialTree_root (r k : ℕ) (hk : 1 ≤ k) :
    (radialTree (r + 1) k).degree ⟨0, by simp [radialTreeOrder]⟩ = k := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_radialTree_root r k hk,
    card_childrenFinset]

lemma degree_radialTree_internal (r k : ℕ) (hk : 1 ≤ k)
    (u : Fin (radialTreeOrder (r + 1) k)) (hu_pos : 0 < u.val)
    (hu_int : u.val < radialTreeOrder r k) :
    (radialTree (r + 1) k).degree u = k + 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    neighborFinset_radialTree_internal r k hk u hu_pos hu_int,
    Finset.card_insert_of_notMem (parent_notMem_childrenFinset r k hk u hu_pos hu_int),
    card_childrenFinset]

lemma degree_radialTree_leaf (r k : ℕ) (hk : 1 ≤ k)
    (u : Fin (radialTreeOrder (r + 1) k)) (hu_leaf : radialTreeOrder r k ≤ u.val) :
    (radialTree (r + 1) k).degree u = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    neighborFinset_radialTree_leaf r k hk u hu_leaf, Finset.card_singleton]

/-- Every vertex of `radialTree r k` reaches the root `0` along a walk of length `layerOf k r v`. -/
lemma exists_walk_to_root_radialTree {r k : ℕ} (hk : 1 ≤ k) :
    ∀ (d : ℕ) (v : Fin (radialTreeOrder r k)), layerOf k r v.val = d →
      ∃ p : (radialTree r k).Walk ⟨0, lt_of_lt_of_le zero_lt_one (radialTreeOrder_pos r k)⟩ v,
        p.length = d
  | 0, v, hd => by
    have hv0 : v.val = 0 := (layerOf_eq_zero_iff r v.val v.isLt).mp hd
    have hveq : v = ⟨0, lt_of_lt_of_le zero_lt_one (radialTreeOrder_pos r k)⟩ := Fin.ext hv0
    subst hveq
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | d + 1, v, hd => by
    have hv_pos : 0 < v.val := by
      by_contra h0
      have hv0 : v.val = 0 := by omega
      have hd0 := (layerOf_eq_zero_iff r v.val v.isLt).mpr hv0
      omega
    have hpar_lt : (v.val - 1) / k < v.val := by
      have hle := Nat.div_le_self (v.val - 1) k
      omega
    let par : Fin (radialTreeOrder r k) := ⟨(v.val - 1) / k, lt_trans hpar_lt v.isLt⟩
    have hpar_lay : layerOf k r par.val = d := by
      have hlay := layerOf_parent hk hv_pos v.isLt
      dsimp [par]
      omega
    obtain ⟨p_par, hp_par⟩ := exists_walk_to_root_radialTree hk d par hpar_lay
    have hadj : (radialTree r k).Adj par v := Or.inl ⟨hv_pos, rfl⟩
    exact ⟨p_par.concat hadj, by rw [SimpleGraph.Walk.length_concat, hp_par]⟩

lemma connected_radialTree (r k : ℕ) (hk : 1 ≤ k) :
    (radialTree r k).Connected := by
  let root : Fin (radialTreeOrder r k) := ⟨0, lt_of_lt_of_le zero_lt_one (radialTreeOrder_pos r k)⟩
  have : Nonempty (Fin (radialTreeOrder r k)) := ⟨root⟩
  refine ⟨fun u v => ?_⟩
  obtain ⟨pu, _⟩ := exists_walk_to_root_radialTree hk (layerOf k r u.val) u rfl
  obtain ⟨pv, _⟩ := exists_walk_to_root_radialTree hk (layerOf k r v.val) v rfl
  exact pu.reachable.symm.trans pv.reachable

/-- `radialTree r k` is acyclic (and hence a tree): every vertex `v > 0` has a unique neighbor
of strictly smaller index, making cycles impossible at the maximum-index vertex of any cycle. -/
lemma isAcyclic_radialTree (r k : ℕ) :
    (radialTree r k).IsAcyclic := by
  intro v₀ p hp
  have hsupp_ne : p.support.toFinset.Nonempty :=
    ⟨v₀, List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support p)⟩
  obtain ⟨vmax, hvmax_mem, hvmax_ge⟩ :=
    p.support.toFinset.exists_max_image Fin.val hsupp_ne
  have hvmax_supp : vmax ∈ p.support := List.mem_toFinset.mp hvmax_mem
  let q := p.rotate vmax hvmax_supp
  have hq : q.IsCycle := hp.rotate hvmax_supp
  have hq_not_nil : ¬ q.Nil := hq.not_nil
  let u₁ := q.snd
  let u₂ := q.penultimate
  have hadj1 : (radialTree r k).Adj vmax u₁ := q.adj_snd hq_not_nil
  have hadj2 : (radialTree r k).Adj vmax u₂ := (q.adj_penultimate hq_not_nil).symm
  have hsub_supp : ∀ {x}, x ∈ q.support → x ∈ p.support := by
    intro x hx
    obtain ⟨m, hm⟩ := p.support_rotate vmax hvmax_supp
    change q.support.tail.rotate m = p.support.tail at hm
    have hmem_q : x = vmax ∨ x ∈ q.support.tail := by
      revert hx
      generalize q = w
      intro hx
      cases w with
      | nil => simp at hx; left; exact hx
      | cons _ w' =>
        simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.mem_cons] at hx ⊢
        exact hx
    rcases hmem_q with rfl | htl
    · exact hvmax_supp
    · have hrot : x ∈ q.support.tail.rotate m := List.mem_rotate.mpr htl
      rw [hm] at hrot
      exact List.mem_of_mem_tail hrot
  have hu1_supp : u₁ ∈ p.support := hsub_supp (q.getVert_mem_support 1)
  have hu2_supp : u₂ ∈ p.support := hsub_supp (q.getVert_mem_support (q.length - 1))
  have hu1_le : u₁.val ≤ vmax.val := hvmax_ge u₁ (List.mem_toFinset.mpr hu1_supp)
  have hu2_le : u₂.val ≤ vmax.val := hvmax_ge u₂ (List.mem_toFinset.mpr hu2_supp)
  have hu1_ne : vmax ≠ u₁ := (radialTree r k).ne_of_adj hadj1
  have hu2_ne : vmax ≠ u₂ := (radialTree r k).ne_of_adj hadj2
  have hu1_lt : u₁.val < vmax.val := lt_of_le_of_ne hu1_le (Fin.val_ne_of_ne hu1_ne.symm)
  have hu2_lt : u₂.val < vmax.val := lt_of_le_of_ne hu2_le (Fin.val_ne_of_ne hu2_ne.symm)
  -- Since `u_i.val < vmax.val`, `u_i` cannot be a child of `vmax`, so both equal `(vmax.val - 1) / k`!
  have hpar_eq : ∀ {u : Fin (radialTreeOrder r k)},
      (radialTree r k).Adj vmax u → u.val < vmax.val → u.val = (vmax.val - 1) / k := by
    intro u hadj hlt
    rcases hadj with ⟨hu_pos, hdiv⟩ | ⟨_, hdiv⟩
    · exfalso
      have hle := Nat.div_le_self (u.val - 1) k
      omega
    · exact hdiv.symm
  have hu12_eq : u₁ = u₂ := Fin.ext ((hpar_eq hadj1 hu1_lt).trans (hpar_eq hadj2 hu2_lt).symm)
  exact hq.snd_ne_penultimate hu12_eq

lemma isTree_radialTree (r k : ℕ) (hk : 1 ≤ k) :
    (radialTree r k).IsTree :=
  ⟨connected_radialTree r k hk, isAcyclic_radialTree r k⟩

/-- Along any walk in `radialTree r k`, `layerOf` changes by at most `1` per step. -/
lemma layerOf_walk_diff_le {r k : ℕ} (hk : 1 ≤ k)
    {u v : Fin (radialTreeOrder r k)} (p : (radialTree r k).Walk u v) :
    layerOf k r v.val ≤ layerOf k r u.val + p.length ∧
    layerOf k r u.val ≤ layerOf k r v.val + p.length := by
  induction p with
  | nil => simp
  | @cons a b c hadj _ ih =>
    have hstep : (layerOf k r b.val = layerOf k r a.val + 1) ∨
        (layerOf k r a.val = layerOf k r b.val + 1) := by
      rcases hadj with ⟨hb_pos, hdiv⟩ | ⟨ha_pos, hdiv⟩
      · left
        have hlay := layerOf_parent hk hb_pos b.isLt
        rw [hdiv] at hlay; exact hlay
      · right
        have hlay := layerOf_parent hk ha_pos a.isLt
        rw [hdiv] at hlay; exact hlay
    simp only [SimpleGraph.Walk.length_cons]
    omega

lemma dist_root_radialTree {r k : ℕ} (hk : 1 ≤ k) (v : Fin (radialTreeOrder r k)) :
    (radialTree r k).dist ⟨0, lt_of_lt_of_le zero_lt_one (radialTreeOrder_pos r k)⟩ v =
      layerOf k r v.val := by
  let root : Fin (radialTreeOrder r k) := ⟨0, lt_of_lt_of_le zero_lt_one (radialTreeOrder_pos r k)⟩
  change (radialTree r k).dist root v = layerOf k r v.val
  apply le_antisymm
  · obtain ⟨p, hp⟩ := exists_walk_to_root_radialTree hk (layerOf k r v.val) v rfl
    exact (SimpleGraph.dist_le p).trans hp.le
  · obtain ⟨p, hp⟩ := (connected_radialTree r k hk).exists_walk_length_eq_dist root v
    have hdiff := (layerOf_walk_diff_le hk p).1
    have hroot0 : layerOf k r root.val = 0 :=
      (layerOf_eq_zero_iff r 0 root.isLt).mpr rfl
    omega

/-- Any walk in `radialTree r k` between vertices of distinct nonzero `branchOf` must visit root `0`. -/
lemma root_mem_support_of_branchOf_ne {r k : ℕ} (hk : 1 ≤ k)
    {u v : Fin (radialTreeOrder r k)} (p : (radialTree r k).Walk u v)
    (hu0 : u.val ≠ 0) (hv0 : v.val ≠ 0)
    (hbr : branchOf k r u.val ≠ branchOf k r v.val) :
    (⟨0, lt_of_lt_of_le zero_lt_one (radialTreeOrder_pos r k)⟩ :
      Fin (radialTreeOrder r k)) ∈ p.support := by
  let root : Fin (radialTreeOrder r k) := ⟨0, lt_of_lt_of_le zero_lt_one (radialTreeOrder_pos r k)⟩
  change root ∈ p.support
  induction p with
  | nil => exact (hbr rfl).elim
  | @cons a b c hadj p' ih =>
    by_cases hb0 : b.val = 0
    · have hbeq : b = root := Fin.ext hb0
      rw [SimpleGraph.Walk.support_cons, List.mem_cons]
      right
      rw [← hbeq]
      exact SimpleGraph.Walk.start_mem_support p'
    · -- Both `a.val ≠ 0` and `b.val ≠ 0`, so `branchOf k r a.val = branchOf k r b.val`!
      have hab_br : branchOf k r a.val = branchOf k r b.val := by
        rcases hadj with ⟨_, hdiv⟩ | ⟨_, hdiv⟩
        · have hbk : k < b.val := by
            have : 1 ≤ a.val := by omega
            have h1 : 1 ≤ (b.val - 1) / k := by omega
            have h2 := (Nat.le_div_iff_mul_le (by omega : 0 < k)).mp h1
            omega
          rw [branchOf_parent hk hbk b.isLt, hdiv]
        · have hak : k < a.val := by
            have : 1 ≤ b.val := by omega
            have h1 : 1 ≤ (a.val - 1) / k := by omega
            have h2 := (Nat.le_div_iff_mul_le (by omega : 0 < k)).mp h1
            omega
          rw [branchOf_parent hk hak a.isLt, hdiv]
      rw [SimpleGraph.Walk.support_cons, List.mem_cons]
      right
      exact ih hb0 hv0 (hab_br ▸ hbr)

/-- Exact radius of `radialTree r k`: for `1 ≤ r` and `2 ≤ k`, `rad (radialTree r k) = r`. -/
lemma rad_radialTree {r k : ℕ} (hr : 1 ≤ r) (hk2 : 2 ≤ k) :
    rad (radialTree r k) = r := by
  have hk1 : 1 ≤ k := by omega
  let G := radialTree r k
  let root : Fin (radialTreeOrder r k) := ⟨0, lt_of_lt_of_le zero_lt_one (radialTreeOrder_pos r k)⟩
  -- 1. `ecc G root = r`
  have hecc_root : ecc G root = r := by
    apply le_antisymm
    · refine Finset.sup_le fun v _ => ?_
      rw [dist_root_radialTree hk1 v]
      exact layerOf_le k r v.val
    · obtain ⟨hlt1, hlay1, _⟩ := branchLeaf_props hk1 le_rfl (by omega : 1 ≤ k) r hr
      let leaf₁ : Fin (radialTreeOrder r k) := ⟨branchLeaf k 1 r, hlt1⟩
      have hd1 : G.dist root leaf₁ = r := by
        rw [dist_root_radialTree hk1 leaf₁]
        exact hlay1
      calc r = G.dist root leaf₁ := hd1.symm
        _ ≤ ecc G root := dist_le_ecc G root leaf₁
  apply le_antisymm
  · exact (rad_le_ecc G root).trans hecc_root.le
  · -- 2. Every vertex `u` has `r ≤ ecc G u`
    have hne : (Finset.univ : Finset (Fin (radialTreeOrder r k))).Nonempty :=
      ⟨root, Finset.mem_univ _⟩
    simp only [rad, hne, ↓reduceDIte]
    refine Finset.le_inf' hne _ fun u _ => ?_
    by_cases hu0 : u.val = 0
    · have hueq : u = root := Fin.ext hu0
      rw [hueq, hecc_root]
    · have hu_br_bounds := branchOf_bounds hk1 r u.val (by omega) u.isLt
      let b : ℕ := if branchOf k r u.val = 1 then 2 else 1
      have hb1 : 1 ≤ b := by simp only [b]; split_ifs <;> omega
      have hbk : b ≤ k := by simp only [b]; split_ifs <;> omega
      have hb_ne : branchOf k r u.val ≠ b := by simp only [b]; split_ifs <;> omega
      obtain ⟨hlt_b, hlay_b, hbr_b⟩ := branchLeaf_props hk1 hb1 hbk r hr
      let leaf_b : Fin (radialTreeOrder r k) := ⟨branchLeaf k b r, hlt_b⟩
      have hleaf_ne0 : leaf_b.val ≠ 0 := by
        intro h0
        dsimp [leaf_b] at h0
        have := (layerOf_eq_zero_iff r (branchLeaf k b r) hlt_b).mpr h0
        omega
      -- Shortest walk from `u` to `leaf_b` must visit `root`, so has length `≥ 1 + r`!
      obtain ⟨p, hp⟩ := (connected_radialTree r k hk1).exists_walk_length_eq_dist u leaf_b
      have hroot_mem : root ∈ p.support :=
        root_mem_support_of_branchOf_ne hk1 p hu0 hleaf_ne0 (by rwa [hbr_b])
      let p₁ := p.takeUntil root hroot_mem
      let p₂ := p.dropUntil root hroot_mem
      have hlen_split : p.length = p₁.length + p₂.length := by
        have happ : p₁.append p₂ = p := SimpleGraph.Walk.take_spec p hroot_mem
        rw [← happ, SimpleGraph.Walk.length_append]
      have hp₁_ge : 1 ≤ p₁.length := by
        have hd_ur : 0 < G.dist u root :=
          (connected_radialTree r k hk1).pos_dist_of_ne (fun h => hu0 (congrArg Fin.val h))
        exact (Nat.succ_le_of_lt hd_ur).trans (SimpleGraph.dist_le p₁)
      have hp₂_ge : r ≤ p₂.length := by
        have hd_rl : G.dist root leaf_b = r := by
          rw [dist_root_radialTree hk1 leaf_b]; exact hlay_b
        calc r = G.dist root leaf_b := hd_rl.symm
          _ ≤ p₂.length := SimpleGraph.dist_le p₂
      change p.length = G.dist u leaf_b at hp
      have hdist_ge : r ≤ G.dist u leaf_b := by omega
      exact hdist_ge.trans (dist_le_ecc G u leaf_b)

/-! ### Universal Spectral Radius Bound and Refutations on `radialTree r k` -/

/-- Universal spectral radius upper bound on radial trees:
for all `r ≥ 1` and `k ≥ 1`, `λ₁(T_r(k)) ≤ 2 √k`. -/
lemma lambda1_radialTree_le_two_sqrt (r k : ℕ) (hk : 1 ≤ k) :
    lambda1 (radialTree (r + 1) k) ≤ 2 * Real.sqrt (k : ℝ) := by
  let G := radialTree (r + 1) k
  have hn_pos : 0 < radialTreeOrder (r + 1) k :=
    lt_of_lt_of_le zero_lt_one (radialTreeOrder_pos (r + 1) k)
  have hsk_pos : 0 < Real.sqrt (k : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < k))
  let w : Fin (radialTreeOrder (r + 1) k) → ℝ :=
    fun v => (Real.sqrt (k : ℝ)) ^ (r + 1 - layerOf k (r + 1) v.val)
  have hw_pos : ∀ v, 0 < w v := fun _ => pow_pos hsk_pos _
  refine lambda1_le_of_mulVec_le G hn_pos (connected_radialTree (r + 1) k hk)
    w hw_pos (2 * Real.sqrt (k : ℝ)) fun u => ?_
  rw [SimpleGraph.adjMatrix_mulVec_apply]
  by_cases hu0 : u.val = 0
  · -- Root `u = 0`: `k` children at layer `1`, each with weight `(√k) ^ r`
    have hueq : u = ⟨0, by simp [radialTreeOrder]⟩ := Fin.ext hu0
    rw [hueq, neighborFinset_radialTree_root r k hk]
    have hchild_w : ∀ v ∈ childrenFinset r k hk ⟨0, by simp [radialTreeOrder]⟩
        (by dsimp; linarith [radialTreeOrder_pos r k]),
        w v = (Real.sqrt (k : ℝ)) ^ r := by
      intro v hv
      obtain ⟨hv_pos, hdiv⟩ := (mem_childrenFinset_iff hk _ v _).mp hv
      have hlay1 : layerOf k (r + 1) v.val = 1 := by
        have hlay0 : layerOf k (r + 1) 0 = 0 := rfl
        rw [layerOf_parent hk hv_pos v.isLt, hdiv, hlay0]
      simp [w, hlay1]
    rw [Finset.sum_congr rfl hchild_w, Finset.sum_const, card_childrenFinset, nsmul_eq_mul]
    have hw0 : w ⟨0, by simp [radialTreeOrder]⟩ = (Real.sqrt (k : ℝ)) ^ (r + 1) := by
      have hlay0 : layerOf k (r + 1) 0 = 0 := rfl
      simp [w, hlay0]
    rw [hw0]
    let s : ℝ := Real.sqrt (k : ℝ)
    have hs2 : (k : ℝ) = s ^ 2 := (Real.sq_sqrt (by positivity)).symm
    have hident : (k : ℝ) * s ^ r = s * s ^ (r + 1) := by rw [hs2]; ring
    have hpow_pos : 0 < s ^ (r + 1) := pow_pos hsk_pos _
    change (k : ℝ) * s ^ r ≤ 2 * s * s ^ (r + 1)
    nlinarith
  · by_cases hu_int : u.val < radialTreeOrder r k
    · -- Internal non-root vertex: `1 ≤ d ≤ r`, `1` parent at `d - 1` + `k` children at `d + 1`
      have hu_pos : 0 < u.val := by omega
      let d := layerOf k (r + 1) u.val
      have hd_pos : 1 ≤ d := by
        by_contra h0
        have hd0 : d = 0 := by omega
        exact hu0 ((layerOf_eq_zero_iff (r + 1) u.val u.isLt).mp hd0)
      have hd_le_r : d ≤ r := (layerOf_lt_iff hk r u.val u.isLt).mpr hu_int
      rw [neighborFinset_radialTree_internal r k hk u hu_pos hu_int,
        Finset.sum_insert (parent_notMem_childrenFinset r k hk u hu_pos hu_int)]
      let par : Fin (radialTreeOrder (r + 1) k) :=
        ⟨(u.val - 1) / k, lt_trans (parent_lt_prev hk hu_pos u.isLt)
          (by simp [radialTreeOrder]; nlinarith [radialTreeOrder_pos r k])⟩
      have hpar_lay : layerOf k (r + 1) par.val = d - 1 := by
        have hlay := layerOf_parent hk hu_pos u.isLt
        change d = layerOf k (r + 1) ((u.val - 1) / k) + 1 at hlay
        dsimp [par]
        omega
      have hw_par : w par = (Real.sqrt (k : ℝ)) ^ (r + 1 - d + 1) := by
        simp only [w, hpar_lay]
        congr 1; omega
      have hchild_w : ∀ v ∈ childrenFinset r k hk u hu_int,
          w v = (Real.sqrt (k : ℝ)) ^ (r - d) := by
        intro v hv
        obtain ⟨hv_pos, hdiv⟩ := (mem_childrenFinset_iff hk u v hu_int).mp hv
        have hv_lay : layerOf k (r + 1) v.val = d + 1 := by
          rw [layerOf_parent hk hv_pos v.isLt, hdiv]
        simp only [w, hv_lay]
        congr 1; omega
      change w par + ∑ x ∈ childrenFinset r k hk u hu_int, w x ≤ _
      rw [hw_par, Finset.sum_congr rfl hchild_w, Finset.sum_const,
        card_childrenFinset, nsmul_eq_mul]
      have hwu : w u = (Real.sqrt (k : ℝ)) ^ (r + 1 - d) := rfl
      rw [hwu]
      let s : ℝ := Real.sqrt (k : ℝ)
      have hs2 : (k : ℝ) = s ^ 2 := (Real.sq_sqrt (by positivity)).symm
      have hexp1 : r + 1 - d = (r - d) + 1 := by omega
      have hident : s ^ (r + 1 - d + 1) + (k : ℝ) * s ^ (r - d) = 2 * s * s ^ (r + 1 - d) := by
        rw [hs2, hexp1]; ring
      change s ^ (r + 1 - d + 1) + (k : ℝ) * s ^ (r - d) ≤ 2 * s * s ^ (r + 1 - d)
      linarith
    · -- Leaf vertex: `d = r + 1`, `w u = 1`, `1` parent at `d = r` with `w par = √k`
      have hu_leaf : radialTreeOrder r k ≤ u.val := by omega
      have hu_pos : 0 < u.val := lt_of_lt_of_le (radialTreeOrder_pos r k) hu_leaf
      have hd_eq : layerOf k (r + 1) u.val = r + 1 :=
        (layerOf_eq_max_iff hk u.isLt).mpr hu_leaf
      rw [neighborFinset_radialTree_leaf r k hk u hu_leaf, Finset.sum_singleton]
      let par : Fin (radialTreeOrder (r + 1) k) :=
        ⟨(u.val - 1) / k, lt_trans (parent_lt_prev hk hu_pos u.isLt)
          (by simp [radialTreeOrder]; nlinarith [radialTreeOrder_pos r k])⟩
      have hpar_lay : layerOf k (r + 1) par.val = r := by
        have hlay := layerOf_parent hk hu_pos u.isLt
        dsimp [par]
        omega
      have hw_par : w par = Real.sqrt (k : ℝ) := by
        simp [w, hpar_lay]
      have hwu : w u = 1 := by simp [w, hd_eq]
      change w par ≤ 2 * Real.sqrt (k : ℝ) * w u
      rw [hw_par, hwu]
      linarith

/-- Lower bound on `randic (radialTree (r + 1) k)` (`r ≥ 1, k ≥ 1`) from its `k ^ (r + 1)` leaves:
every leaf has degree `1` and parent at depth `r ≥ 1` of degree `k + 1`, giving
`k ^ (r + 1) / √(k + 1) ≤ randic (radialTree (r + 1) k)`. -/
lemma randic_radialTree_ge_leaves {r k : ℕ} (hr1 : 1 ≤ r) (hk : 1 ≤ k) :
    ((k : ℝ) ^ (r + 1)) / Real.sqrt ((k : ℝ) + 1) ≤ randic (radialTree (r + 1) k) := by
  let G := radialTree (r + 1) k
  have h2R := two_mul_randic_eq_sum G
  -- Restrict the double sum over `(u, v)` to leaf-to-parent and parent-to-leaf ordered pairs!
  -- Simpler: for every leaf `u` (`radialTreeOrder r k ≤ u.val`), the inner sum over `v` is `1 / √(k + 1)`,
  -- and symmetrically by `Finset.sum_comm`? Wait: if we split `u` into `leaves` (`≥ S_r`, contributing `k^(r+1) / √(k+1)`)
  -- AND internal vertices `u < S_r` (`u ≥ S_{r-1}`, whose `k` children are the `k^(r+1)` leaves, ALSO contributing `k^(r+1) / √(k+1)`!)!
  -- Even simpler: let `L : Finset (Fin (radialTreeOrder (r + 1) k))` be `univ.filter (fun u => radialTreeOrder r k ≤ u.val)`.
  -- For any symmetric nonnegative edge weight `f u v ≥ 0`, summing over `(u ∈ L, v ∉ L)` + `(u ∉ L, v ∈ L)` equals `2 * ∑ u ∈ L, ∑ v ∉ L, ...`!
  let L : Finset (Fin (radialTreeOrder (r + 1) k)) :=
    Finset.univ.filter fun u => radialTreeOrder r k ≤ u.val
  have hL_card : L.card = k ^ (r + 1) := by
    have hcomp : L.card + (Finset.univ \ L).card = radialTreeOrder (r + 1) k := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ L)]
      have hle : L.card ≤ radialTreeOrder (r + 1) k :=
        (Finset.card_le_univ L).trans (by rw [Fintype.card_fin])
      rw [Finset.card_fin]; omega
    have hnotL : (Finset.univ \ L).card = radialTreeOrder r k := by
      let emb : Fin (radialTreeOrder r k) ↪ Fin (radialTreeOrder (r + 1) k) :=
        ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt
          (by simp [radialTreeOrder]; nlinarith [radialTreeOrder_pos r k])⟩,
          fun i₁ i₂ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      have heq : Finset.univ \ L = Finset.univ.map emb := by
        ext u
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, L, Finset.mem_filter,
          not_le, Finset.mem_map, emb]
        constructor
        · intro hlt; exact ⟨⟨u.val, hlt⟩, rfl⟩
        · rintro ⟨i, rfl⟩; exact i.isLt
      rw [heq, Finset.card_map, Finset.card_fin]
    have hsub := radialTreeOrder_sub_prev r k
    omega
  -- Every leaf `u ∈ L` has degree `1` and unique neighbor `par ∉ L` of degree `k + 1`!
  have hleaf_row : ∀ u ∈ L,
      (∑ v : Fin (radialTreeOrder (r + 1) k),
        if v ∉ L ∧ G.Adj u v then
          1 / Real.sqrt ((G.degree u : ℝ) * (G.degree v : ℝ))
        else 0) = 1 / Real.sqrt ((k : ℝ) + 1) := by
    intro u hu
    have hu_leaf : radialTreeOrder r k ≤ u.val := (Finset.mem_filter.mp hu).2
    have hu_pos : 0 < u.val := lt_of_lt_of_le (radialTreeOrder_pos r k) hu_leaf
    have hpar_lt_Sr : (u.val - 1) / k < radialTreeOrder r k := parent_lt_prev hk hu_pos u.isLt
    let par : Fin (radialTreeOrder (r + 1) k) :=
      ⟨(u.val - 1) / k, lt_trans hpar_lt_Sr
        (by simp [radialTreeOrder]; nlinarith [radialTreeOrder_pos r k])⟩
    have hpar_notL : par ∉ L := by simp [L, par, hpar_lt_Sr]
    -- Why is `0 < par.val`? Because `r ≥ 1` (`radialTreeOrder r k = 1 + k * radialTreeOrder (r - 1) k ≥ 1 + k`),
    -- so `u.val - 1 ≥ k * radialTreeOrder (r - 1) k ≥ k`, hence `(u.val - 1) / k ≥ 1`!
    have hpar_pos : 0 < par.val := by
      cases r with
      | zero => omega
      | succ r' =>
        simp only [radialTreeOrder] at hu_leaf
        have hpos' := radialTreeOrder_pos r' k
        have hmul_ge : k ≤ k * radialTreeOrder r' k := Nat.le_mul_of_pos_right k hpos'
        have hge_k : k ≤ u.val - 1 := by omega
        exact Nat.div_pos hge_k (by omega)
    have hdeg_u : G.degree u = 1 := degree_radialTree_leaf r k hk u hu_leaf
    have hdeg_par : G.degree par = k + 1 :=
      degree_radialTree_internal r k hk par hpar_pos hpar_lt_Sr
    have hnb_u := neighborFinset_radialTree_leaf r k hk u hu_leaf
    rw [Finset.sum_eq_single par]
    · have hadj_upar : G.Adj u par := Or.inr ⟨hu_pos, rfl⟩
      simp only [hpar_notL, not_false_eq_true, hadj_upar, and_self, ↓reduceIte,
        hdeg_u, hdeg_par, Nat.cast_one, one_mul, Nat.cast_add]
    · intro v _ hv_ne
      have hnot_adj : ¬ G.Adj u v := by
        intro hadj
        have hv_mem : v ∈ G.neighborFinset u :=
          (SimpleGraph.mem_neighborFinset G u v).mpr hadj
        rw [hnb_u, Finset.mem_singleton] at hv_mem
        exact hv_ne hv_mem
      simp [hnot_adj]
    · intro hp; exact (hp (Finset.mem_univ _)).elim
  -- Bound the full double sum from below by the two disjoint off-diagonal blocks `L × Lᶜ` and `Lᶜ × L`
  let wt : Fin (radialTreeOrder (r + 1) k) → Fin (radialTreeOrder (r + 1) k) → ℝ :=
    fun u v => if G.Adj u v then 1 / Real.sqrt ((G.degree u : ℝ) * (G.degree v : ℝ)) else 0
  have hwt_sym : ∀ u v, wt u v = wt v u := fun u v => by
    simp only [wt, G.adj_comm, mul_comm]
  have hwt_ge : ∀ u v,
      (if u ∈ L ∧ v ∉ L then wt u v else 0) + (if u ∉ L ∧ v ∈ L then wt u v else 0) ≤
        wt u v := by
    intro u v
    by_cases hu : u ∈ L <;> by_cases hv : v ∈ L
    · simp [hu, hv]; unfold wt; split_ifs <;> positivity
    · simp [hu, hv]
    · simp [hu, hv]
    · simp [hu, hv]; unfold wt; split_ifs <;> positivity
  have hsum_ge :
      (∑ u, ∑ v, if u ∈ L ∧ v ∉ L then wt u v else 0) +
      (∑ u, ∑ v, if u ∉ L ∧ v ∈ L then wt u v else 0) ≤
      ∑ u, ∑ v, wt u v := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ => hwt_ge u v
  have hblock1 : (∑ u, ∑ v, if u ∈ L ∧ v ∉ L then wt u v else 0) =
      ((k : ℝ) ^ (r + 1)) / Real.sqrt ((k : ℝ) + 1) := by
    have hrow : ∀ u,
        (∑ v, if u ∈ L ∧ v ∉ L then wt u v else 0) =
        if u ∈ L then 1 / Real.sqrt ((k : ℝ) + 1) else 0 := by
      intro u
      by_cases hu : u ∈ L
      · simp only [hu, true_and, ↓reduceIte]
        rw [← hleaf_row u hu]
        refine Finset.sum_congr rfl fun v _ => ?_
        simp only [wt]
        by_cases hv : v ∉ L <;> by_cases hadj : G.Adj u v <;> simp [hv, hadj]
      · simp [hu]
    simp_rw [hrow]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hL_card, nsmul_eq_mul]
    push_cast
    ring
  have hblock2 : (∑ u, ∑ v, if u ∉ L ∧ v ∈ L then wt u v else 0) =
      ((k : ℝ) ^ (r + 1)) / Real.sqrt ((k : ℝ) + 1) := by
    rw [Finset.sum_comm]
    have hswap : ∀ v u,
        (if u ∉ L ∧ v ∈ L then wt u v else 0) =
        (if v ∈ L ∧ u ∉ L then wt v u else 0) := by
      intro v u
      by_cases hu : u ∉ L <;> by_cases hv : v ∈ L <;> simp [hu, hv, hwt_sym]
    simp_rw [hswap]
    exact hblock1
  change 2 * randic G = ∑ u, ∑ v, wt u v at h2R
  linarith

/-! ### Explicit Counterexamples and Asymptotic Refutations on `radialTree r k` -/

/-- **Exact Closed-Form Spectral Radius of `T₄(26)`**:
`λ₁(T₄(26)) = √78`, certified via exact Perron eigen-equality `A(T₄(26)) w = √78 w`
on the positive layer-weight profile `(676, 26 √78, 52, √78, 1)`. -/
theorem lambda1_radialTree_4_26_eq :
    lambda1 (radialTree 4 26) = Real.sqrt 78 := by
  let G := radialTree 4 26
  have htree : G.IsTree := isTree_radialTree 4 26 (by decide)
  let c : ℝ := Real.sqrt 78
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by norm_num)
  have hc_sq : c ^ 2 = 78 := Real.sq_sqrt (by norm_num)
  let prof : ℕ → ℝ := fun x =>
    if x = 0 then 676 else if x = 1 then 26 * c else if x = 2 then 52 else if x = 3 then c else 1
  let w : Fin (radialTreeOrder 4 26) → ℝ := fun v => prof (layerOf 26 4 v.val)
  have hw_pos : ∀ v, 0 < w v := by
    intro v
    dsimp only [w, prof]
    split_ifs <;> linarith [hc_pos]
  have hn_pos : 0 < radialTreeOrder 4 26 :=
    lt_of_lt_of_le zero_lt_one (radialTreeOrder_pos 4 26)
  refine lambda1_eq_of_mulVec_eq G hn_pos htree.connected w hw_pos c fun u => ?_
  rw [SimpleGraph.adjMatrix_mulVec_apply]
  by_cases hu0 : u.val = 0
  · have hueq : u = ⟨0, by simp [radialTreeOrder]⟩ := Fin.ext hu0
    rw [hueq, neighborFinset_radialTree_root 3 26 (by decide)]
    have hch : ∀ v ∈ childrenFinset 3 26 (by decide) ⟨0, by simp [radialTreeOrder]⟩
        (by dsimp; linarith [radialTreeOrder_pos 3 26]),
        w v = 26 * c := by
      intro v hv
      obtain ⟨hv_pos, hdiv⟩ := (mem_childrenFinset_iff (by decide) _ v _).mp hv
      have hlay1 : layerOf 26 4 v.val = 1 := by
        have hlay0 : layerOf 26 4 0 = 0 := rfl
        rw [layerOf_parent (by decide) hv_pos v.isLt, hdiv, hlay0]
      simp [w, prof, hlay1]
    rw [Finset.sum_congr rfl hch, Finset.sum_const, card_childrenFinset, nsmul_eq_mul]
    have hw0 : w ⟨0, by simp [radialTreeOrder]⟩ = 676 := by
      have hlay0 : layerOf 26 4 0 = 0 := rfl
      simp [w, prof, hlay0]
    rw [hw0]
    push_cast
    ring
  · by_cases hu_int : u.val < radialTreeOrder 3 26
    · have hu_pos : 0 < u.val := by omega
      let d := layerOf 26 4 u.val
      have hd_pos : 1 ≤ d := by
        by_contra h0
        have hd0 : d = 0 := by omega
        exact hu0 ((layerOf_eq_zero_iff 4 u.val u.isLt).mp hd0)
      have hd_le3 : d ≤ 3 := (layerOf_lt_iff (by decide) 3 u.val u.isLt).mpr hu_int
      rw [neighborFinset_radialTree_internal 3 26 (by decide) u hu_pos hu_int,
        Finset.sum_insert (parent_notMem_childrenFinset 3 26 (by decide) u hu_pos hu_int)]
      let par : Fin (radialTreeOrder 4 26) :=
        ⟨(u.val - 1) / 26, lt_trans (parent_lt_prev (by decide) hu_pos u.isLt)
          (by simp [radialTreeOrder])⟩
      have hpar_lay : layerOf 26 4 par.val = d - 1 := by
        have hlay := layerOf_parent (by decide) hu_pos u.isLt
        change d = layerOf 26 4 ((u.val - 1) / 26) + 1 at hlay
        dsimp [par]
        omega
      have hch : ∀ v ∈ childrenFinset 3 26 (by decide) u hu_int,
          w v = prof (d + 1) := by
        intro v hv
        obtain ⟨hv_pos, hdiv⟩ := (mem_childrenFinset_iff (by decide) u v hu_int).mp hv
        have hv_lay : layerOf 26 4 v.val = d + 1 := by
          rw [layerOf_parent (by decide) hv_pos v.isLt, hdiv]
        simp [w, hv_lay]
      change w par + ∑ x ∈ childrenFinset 3 26 (by decide) u hu_int, w x = c * w u
      rw [Finset.sum_congr rfl hch, Finset.sum_const, card_childrenFinset, nsmul_eq_mul]
      have hw_par : w par = prof (d - 1) := by simp [w, hpar_lay]
      have hwu : w u = prof d := rfl
      rw [hw_par, hwu]
      rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3) with hd | hd | hd
      · rw [hd]; simp only [prof]; norm_num
        have h78 : c * (26 * c) = 26 * c ^ 2 := by ring
        linarith
      · rw [hd]; simp only [prof]; norm_num; ring
      · rw [hd]; simp only [prof]; norm_num; linarith
    · have hu_leaf : radialTreeOrder 3 26 ≤ u.val := by omega
      have hu_pos : 0 < u.val := lt_of_lt_of_le (radialTreeOrder_pos 3 26) hu_leaf
      have hd4 : layerOf 26 4 u.val = 4 := (layerOf_eq_max_iff (by decide) u.isLt).mpr hu_leaf
      rw [neighborFinset_radialTree_leaf 3 26 (by decide) u hu_leaf, Finset.sum_singleton]
      let par : Fin (radialTreeOrder 4 26) :=
        ⟨(u.val - 1) / 26, lt_trans (parent_lt_prev (by decide) hu_pos u.isLt)
          (by simp [radialTreeOrder])⟩
      have hpar_lay : layerOf 26 4 par.val = 3 := by
        have hlay := layerOf_parent (by decide) hu_pos u.isLt
        dsimp [par]
        omega
      have hw_par : w par = c := by simp [w, prof, hpar_lay]
      have hwu : w u = 1 := by simp [w, prof, hd4]
      change w par = c * w u
      rw [hw_par, hwu]
      ring

/-- **Concrete Counterexample to Table 1 Conjecture #38 (`T₄(26)` on `475,255` vertices)**:
`radialTree 4 26` is a connected tree with `rad = 4`, `λ₁ = √78`, and
`rk(L) = 475,254 > 474,552 = λ₁ ^ (2 + rad)`. -/
theorem table1_conj38_counterexample_rad4 :
    let G := radialTree 4 26
    2 ≤ radialTreeOrder 4 26 ∧
    G.IsTree ∧
    rad G = 4 ∧
    (lambda1 G) ^ (2 + rad G) < (rkLap G : ℝ) := by
  intro G
  have h2 : 2 ≤ radialTreeOrder 4 26 := two_le_radialTreeOrder (by decide) (by decide)
  have htree : G.IsTree := isTree_radialTree 4 26 (by decide)
  have hrad : rad G = 4 := rad_radialTree (by decide) (by decide)
  refine ⟨h2, htree, hrad, ?_⟩
  have hpow_eq : (lambda1 G) ^ 6 = 474552 := by
    change (lambda1 (radialTree 4 26)) ^ 6 = 474552
    rw [lambda1_radialTree_4_26_eq]
    calc (Real.sqrt 78) ^ 6 = ((Real.sqrt 78) ^ 2) ^ 3 := by ring
      _ = 78 ^ 3 := by rw [Real.sq_sqrt (by norm_num)]
      _ = 474552 := by norm_num
  have hrkLap_val : (rkLap G : ℝ) = 475254 := by
    rw [rkLap_eq_sub_one G htree.connected]
    have hN : radialTreeOrder 4 26 = 475255 := by norm_num [radialTreeOrder]
    rw [hN]
    norm_num
  rw [hrad, hrkLap_val]
  change (lambda1 G) ^ 6 < 475254
  linarith

/-- **Concrete Critical Radius-3 Tree Counterexample to Table 1 Conjecture #38
(`T₃(125)` on `1,968,876` vertices)**:
`radialTree 3 125` is a tree right at the sharp phase-transition boundary `rad = 3` with
`λ₁ ≤ 181 / 10 = 18.1` and `rk(L) = 1,968,875 > 1,942,642.44901 = (181 / 10)⁵ ≥ λ₁ ^ (2 + rad)`. -/
theorem table1_conj38_tree_counterexample_rad3 :
    let G := radialTree 3 125
    2 ≤ radialTreeOrder 3 125 ∧
    G.IsTree ∧
    rad G = 3 ∧
    (lambda1 G) ^ (2 + rad G) < (rkLap G : ℝ) := by
  intro G
  have h2 : 2 ≤ radialTreeOrder 3 125 := two_le_radialTreeOrder (by decide) (by decide)
  have htree : G.IsTree := isTree_radialTree 3 125 (by decide)
  have hrad : rad G = 3 := rad_radialTree (by decide) (by decide)
  refine ⟨h2, htree, hrad, ?_⟩
  -- Integer Collatz–Wielandt vector `[25326250, 3667241, 327610, 18100]` by depth `0..3`
  -- proves `lambda1 G ≤ 181 / 10`
  let prof : ℕ → ℝ
    | 0 => 25326250
    | 1 => 3667241
    | 2 => 327610
    | _ => 18100
  let w : Fin (radialTreeOrder 3 125) → ℝ := fun v => prof (layerOf 125 3 v.val)
  have hw_pos : ∀ v, 0 < w v := by
    intro v
    dsimp only [w]
    generalize hd : layerOf 125 3 v.val = d
    have hle : d ≤ 3 := hd ▸ layerOf_le 125 3 v.val
    rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl | rfl <;>
      dsimp [prof] <;> norm_num
  have hl1_le : lambda1 G ≤ (181 / 10 : ℝ) := by
    refine lambda1_le_of_mulVec_le G (by omega) htree.connected w hw_pos (181 / 10) fun u => ?_
    rw [SimpleGraph.adjMatrix_mulVec_apply]
    by_cases hu0 : u.val = 0
    · have hueq : u = ⟨0, by simp [radialTreeOrder]⟩ := Fin.ext hu0
      rw [hueq, neighborFinset_radialTree_root 2 125 (by decide)]
      have hch : ∀ v ∈ childrenFinset 2 125 (by decide) ⟨0, by simp [radialTreeOrder]⟩
          (by dsimp; linarith [radialTreeOrder_pos 2 125]),
          w v = 3667241 := by
        intro v hv
        obtain ⟨hv_pos, hdiv⟩ := (mem_childrenFinset_iff (by decide) _ v _).mp hv
        have hlay1 : layerOf 125 3 v.val = 1 := by
          have hlay0 : layerOf 125 3 0 = 0 := rfl
          rw [layerOf_parent (by decide) hv_pos v.isLt, hdiv, hlay0]
        simp [w, prof, hlay1]
      rw [Finset.sum_congr rfl hch, Finset.sum_const, card_childrenFinset, nsmul_eq_mul]
      have hw0 : w ⟨0, by simp [radialTreeOrder]⟩ = 25326250 := by
        have hlay0 : layerOf 125 3 0 = 0 := rfl
        simp [w, prof, hlay0]
      rw [hw0]
      norm_num
    · by_cases hu_int : u.val < radialTreeOrder 2 125
      · have hu_pos : 0 < u.val := by omega
        let d := layerOf 125 3 u.val
        have hd_pos : 1 ≤ d := by
          by_contra h0
          have hd0 : d = 0 := by omega
          exact hu0 ((layerOf_eq_zero_iff 3 u.val u.isLt).mp hd0)
        have hd_le2 : d ≤ 2 := (layerOf_lt_iff (by decide) 2 u.val u.isLt).mpr hu_int
        rw [neighborFinset_radialTree_internal 2 125 (by decide) u hu_pos hu_int,
          Finset.sum_insert (parent_notMem_childrenFinset 2 125 (by decide) u hu_pos hu_int)]
        let par : Fin (radialTreeOrder 3 125) :=
          ⟨(u.val - 1) / 125, lt_trans (parent_lt_prev (by decide) hu_pos u.isLt)
            (by simp [radialTreeOrder])⟩
        have hpar_lay : layerOf 125 3 par.val = d - 1 := by
          have hlay := layerOf_parent (by decide) hu_pos u.isLt
          change d = layerOf 125 3 ((u.val - 1) / 125) + 1 at hlay
          dsimp [par]
          omega
        have hch : ∀ v ∈ childrenFinset 2 125 (by decide) u hu_int,
            w v = prof (d + 1) := by
          intro v hv
          obtain ⟨hv_pos, hdiv⟩ := (mem_childrenFinset_iff (by decide) u v hu_int).mp hv
          have hv_lay : layerOf 125 3 v.val = d + 1 := by
            rw [layerOf_parent (by decide) hv_pos v.isLt, hdiv]
          simp [w, hv_lay]
        change w par + ∑ x ∈ childrenFinset 2 125 (by decide) u hu_int, w x ≤ (181 / 10) * w u
        rw [Finset.sum_congr rfl hch, Finset.sum_const, card_childrenFinset, nsmul_eq_mul]
        have hw_par : w par = prof (d - 1) := by simp [w, hpar_lay]
        have hwu : w u = prof d := rfl
        rw [hw_par, hwu]
        rcases (by omega : d = 1 ∨ d = 2) with hd | hd <;>
          (rw [hd]; dsimp [prof]; norm_num)
      · have hu_leaf : radialTreeOrder 2 125 ≤ u.val := by omega
        have hu_pos : 0 < u.val := lt_of_lt_of_le (radialTreeOrder_pos 2 125) hu_leaf
        have hd3 : layerOf 125 3 u.val = 3 := (layerOf_eq_max_iff (by decide) u.isLt).mpr hu_leaf
        rw [neighborFinset_radialTree_leaf 2 125 (by decide) u hu_leaf, Finset.sum_singleton]
        let par : Fin (radialTreeOrder 3 125) :=
          ⟨(u.val - 1) / 125, lt_trans (parent_lt_prev (by decide) hu_pos u.isLt)
            (by simp [radialTreeOrder])⟩
        have hpar_lay : layerOf 125 3 par.val = 2 := by
          have hlay := layerOf_parent (by decide) hu_pos u.isLt
          dsimp [par]
          omega
        have hw_par : w par = 327610 := by simp [w, prof, hpar_lay]
        have hwu : w u = 18100 := by simp [w, prof, hd3]
        change w par ≤ (181 / 10) * w u
        rw [hw_par, hwu]
        norm_num
  have hl1_nn : 0 ≤ lambda1 G := le_of_lt (lambda1_pos G h2 htree.connected)
  have hpow_le : (lambda1 G) ^ 5 ≤ (194264244901 / 100000 : ℝ) := by
    calc (lambda1 G) ^ 5 ≤ (181 / 10 : ℝ) ^ 5 := pow_le_pow_left₀ hl1_nn hl1_le 5
      _ = 194264244901 / 100000 := by norm_num
  have hrkLap_val : (rkLap G : ℝ) = 1968875 := by
    rw [rkLap_eq_sub_one G htree.connected]
    have hN : radialTreeOrder 3 125 = 1968876 := by norm_num [radialTreeOrder]
    rw [hN]
    norm_num
  rw [hrad, hrkLap_val]
  change (lambda1 G) ^ 5 < 1968875
  linarith

/-- **Refutation of Table 1 Conjecture #38 (`arXiv:2611.03879`)**. -/
theorem table1_conj38_refuted :
    ¬ (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      2 ≤ n → G.Connected → (rkLap G : ℝ) ≤ (lambda1 G) ^ (2 + rad G)) := by
  intro hall
  obtain ⟨h2, htree, _, hlt⟩ := table1_conj38_counterexample_rad4
  exact not_le_of_gt hlt (hall (radialTreeOrder 4 26) (radialTree 4 26) h2 htree.connected)

/-- **Sharp Phase-Transition Dichotomy for Conjecture #38 at Every Fixed Radius `r ≥ 3`**:
For every `r ≥ 3` and every `M : ℝ`, there exists a radial tree `T_r(k)` of radius `r` such that
`λ₁(T_r(k)) ^ (2 + rad(T_r(k))) + M < rk(L(T_r(k)))`. -/
theorem table1_conj38_unbounded_for_all_rad_ge_three {r : ℕ} (hr3 : 3 ≤ r) (M : ℝ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      2 ≤ n ∧ G.IsTree ∧ rad G = r ∧
      (lambda1 G) ^ (2 + rad G) + M < (rkLap G : ℝ) := by
  -- Choose `k = m ^ 2` with `m : ℕ` large enough that `(m - 2^(2+r)) * m^(2+r) > M`!
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (|M| + (2 : ℝ) ^ (2 + r) + 2)
  let m : ℕ := m₀ + 2
  let k : ℕ := m ^ 2
  have hm_ge2 : 2 ≤ m := by omega
  have hk2 : 2 ≤ k := by simp only [k]; nlinarith
  have hk1 : 1 ≤ k := by omega
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  let G := radialTree (r' + 1) k
  have h2 : 2 ≤ radialTreeOrder (r' + 1) k := two_le_radialTreeOrder (by omega) hk1
  have htree : G.IsTree := isTree_radialTree (r' + 1) k hk1
  have hrad : rad G = r' + 1 := rad_radialTree (by omega) hk2
  refine ⟨radialTreeOrder (r' + 1) k, G, inferInstance, h2, htree, hrad, ?_⟩
  have hl1_le : lambda1 G ≤ 2 * (m : ℝ) := by
    have h := lambda1_radialTree_le_two_sqrt r' k hk1
    have hsqrt : Real.sqrt (k : ℝ) = (m : ℝ) := by
      simp only [k, Nat.cast_pow]
      exact Real.sqrt_sq (by positivity)
    rwa [hsqrt] at h
  have hl1_nn : 0 ≤ lambda1 G := le_of_lt (lambda1_pos G h2 htree.connected)
  have hpow_le : (lambda1 G) ^ (2 + (r' + 1)) ≤ ((2 : ℝ) ^ (2 + (r' + 1))) * (m : ℝ) ^ (2 + (r' + 1)) := by
    calc (lambda1 G) ^ (2 + (r' + 1))
        ≤ (2 * (m : ℝ)) ^ (2 + (r' + 1)) := pow_le_pow_left₀ hl1_nn hl1_le _
      _ = ((2 : ℝ) ^ (2 + (r' + 1))) * (m : ℝ) ^ (2 + (r' + 1)) := mul_pow _ _ _
  have hrkLap_ge : (m : ℝ) ^ (2 * (r' + 1)) ≤ (rkLap G : ℝ) := by
    rw [rkLap_eq_sub_one G htree.connected]
    have hord := pow_add_one_le_radialTreeOrder r' k
    have hnat : k ^ (r' + 1) ≤ radialTreeOrder (r' + 1) k - 1 := by omega
    have hpow_eq : k ^ (r' + 1) = m ^ (2 * (r' + 1)) := by
      simp only [k, ← pow_mul]
    rw [hpow_eq] at hnat
    exact_mod_cast hnat
  -- Since `3 ≤ r' + 1`, `2 * (r' + 1) = (2 + (r' + 1)) + (r' - 1)` with `1 ≤ r' - 1`!
  have hexp_ge : (2 + (r' + 1)) + 1 ≤ 2 * (r' + 1) := by omega
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hm_pow_ge : (m : ℝ) ^ (2 + (r' + 1)) * (m : ℝ) ≤ (m : ℝ) ^ (2 * (r' + 1)) := by
    have h1 : (m : ℝ) ^ ((2 + (r' + 1)) + 1) ≤ (m : ℝ) ^ (2 * (r' + 1)) :=
      pow_le_pow_right₀ hm_ge1 hexp_ge
    simpa [pow_succ] using h1
  have hm_gt : |M| + (2 : ℝ) ^ (2 + (r' + 1)) + 2 < (m : ℝ) := by
    have : (m₀ : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : m₀ < m)
    linarith
  have hM_le : M ≤ |M| := le_abs_self M
  have hM_nn : 0 ≤ |M| := abs_nonneg M
  have h2_pos : 0 < (2 : ℝ) ^ (2 + (r' + 1)) := by positivity
  have hm_pow_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ (2 + (r' + 1)) := one_le_pow₀ hm_ge1
  rw [hrad]
  nlinarith

/-- **Concrete Tree Counterexample to Table 1 Conjecture #39 (`T₃(63)` on `254,080` vertices)**:
`radialTree 3 63` is a tree with `rad = 3`, `λ₁ ≤ 13`, and
`R(T₃(63)) ≥ 250,047 / 8 = 31,255.875 > 28,561 = 13⁴ ≥ λ₁ ^ (1 + rad)`. -/
theorem table1_conj39_tree_counterexample_rad3 :
    let G := radialTree 3 63
    2 ≤ radialTreeOrder 3 63 ∧
    G.IsTree ∧
    rad G = 3 ∧
    (lambda1 G) ^ (1 + rad G) < randic G := by
  intro G
  have h2 : 2 ≤ radialTreeOrder 3 63 := two_le_radialTreeOrder (by decide) (by decide)
  have htree : G.IsTree := isTree_radialTree 3 63 (by decide)
  have hrad : rad G = 3 := rad_radialTree (by decide) (by decide)
  refine ⟨h2, htree, hrad, ?_⟩
  -- Integer Collatz–Wielandt vector `[559, 106, 13, 1]` by depth `0..3` proves `lambda1 G ≤ 13`
  let prof : ℕ → ℝ
    | 0 => 559
    | 1 => 106
    | 2 => 13
    | _ => 1
  let w : Fin (radialTreeOrder 3 63) → ℝ := fun v => prof (layerOf 63 3 v.val)
  have hw_pos : ∀ v, 0 < w v := by
    intro v
    dsimp only [w]
    generalize hd : layerOf 63 3 v.val = d
    have hle : d ≤ 3 := hd ▸ layerOf_le 63 3 v.val
    rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl | rfl <;>
      dsimp [prof] <;> norm_num
  have hl1_le : lambda1 G ≤ 13 := by
    refine lambda1_le_of_mulVec_le G (by omega) htree.connected w hw_pos 13 fun u => ?_
    rw [SimpleGraph.adjMatrix_mulVec_apply]
    by_cases hu0 : u.val = 0
    · have hueq : u = ⟨0, by simp [radialTreeOrder]⟩ := Fin.ext hu0
      rw [hueq, neighborFinset_radialTree_root 2 63 (by decide)]
      have hch : ∀ v ∈ childrenFinset 2 63 (by decide) ⟨0, by simp [radialTreeOrder]⟩
          (by dsimp; linarith [radialTreeOrder_pos 2 63]),
          w v = 106 := by
        intro v hv
        obtain ⟨hv_pos, hdiv⟩ := (mem_childrenFinset_iff (by decide) _ v _).mp hv
        have hlay1 : layerOf 63 3 v.val = 1 := by
          have hlay0 : layerOf 63 3 0 = 0 := rfl
          rw [layerOf_parent (by decide) hv_pos v.isLt, hdiv, hlay0]
        simp [w, prof, hlay1]
      rw [Finset.sum_congr rfl hch, Finset.sum_const, card_childrenFinset, nsmul_eq_mul]
      have hw0 : w ⟨0, by simp [radialTreeOrder]⟩ = 559 := by
        have hlay0 : layerOf 63 3 0 = 0 := rfl
        simp [w, prof, hlay0]
      rw [hw0]
      norm_num
    · by_cases hu_int : u.val < radialTreeOrder 2 63
      · have hu_pos : 0 < u.val := by omega
        let d := layerOf 63 3 u.val
        have hd_pos : 1 ≤ d := by
          by_contra h0
          have hd0 : d = 0 := by omega
          exact hu0 ((layerOf_eq_zero_iff 3 u.val u.isLt).mp hd0)
        have hd_le2 : d ≤ 2 := (layerOf_lt_iff (by decide) 2 u.val u.isLt).mpr hu_int
        rw [neighborFinset_radialTree_internal 2 63 (by decide) u hu_pos hu_int,
          Finset.sum_insert (parent_notMem_childrenFinset 2 63 (by decide) u hu_pos hu_int)]
        let par : Fin (radialTreeOrder 3 63) :=
          ⟨(u.val - 1) / 63, lt_trans (parent_lt_prev (by decide) hu_pos u.isLt)
            (by simp [radialTreeOrder])⟩
        have hpar_lay : layerOf 63 3 par.val = d - 1 := by
          have hlay := layerOf_parent (by decide) hu_pos u.isLt
          change d = layerOf 63 3 ((u.val - 1) / 63) + 1 at hlay
          dsimp [par]
          omega
        have hch : ∀ v ∈ childrenFinset 2 63 (by decide) u hu_int,
            w v = prof (d + 1) := by
          intro v hv
          obtain ⟨hv_pos, hdiv⟩ := (mem_childrenFinset_iff (by decide) u v hu_int).mp hv
          have hv_lay : layerOf 63 3 v.val = d + 1 := by
            rw [layerOf_parent (by decide) hv_pos v.isLt, hdiv]
          simp [w, hv_lay]
        change w par + ∑ x ∈ childrenFinset 2 63 (by decide) u hu_int, w x ≤ 13 * w u
        rw [Finset.sum_congr rfl hch, Finset.sum_const, card_childrenFinset, nsmul_eq_mul]
        have hw_par : w par = prof (d - 1) := by simp [w, hpar_lay]
        have hwu : w u = prof d := rfl
        rw [hw_par, hwu]
        rcases (by omega : d = 1 ∨ d = 2) with hd | hd <;>
          (rw [hd]; dsimp [prof]; norm_num)
      · have hu_leaf : radialTreeOrder 2 63 ≤ u.val := by omega
        have hu_pos : 0 < u.val := lt_of_lt_of_le (radialTreeOrder_pos 2 63) hu_leaf
        have hd3 : layerOf 63 3 u.val = 3 := (layerOf_eq_max_iff (by decide) u.isLt).mpr hu_leaf
        rw [neighborFinset_radialTree_leaf 2 63 (by decide) u hu_leaf, Finset.sum_singleton]
        let par : Fin (radialTreeOrder 3 63) :=
          ⟨(u.val - 1) / 63, lt_trans (parent_lt_prev (by decide) hu_pos u.isLt)
            (by simp [radialTreeOrder])⟩
        have hpar_lay : layerOf 63 3 par.val = 2 := by
          have hlay := layerOf_parent (by decide) hu_pos u.isLt
          dsimp [par]
          omega
        have hw_par : w par = 13 := by simp [w, prof, hpar_lay]
        have hwu : w u = 1 := by simp [w, prof, hd3]
        change w par ≤ 13 * w u
        rw [hw_par, hwu]
        norm_num
  have hl1_nn : 0 ≤ lambda1 G := le_of_lt (lambda1_pos G h2 htree.connected)
  have hpow_le : (lambda1 G) ^ 4 ≤ 28561 := by
    calc (lambda1 G) ^ 4 ≤ (13 : ℝ) ^ 4 := pow_le_pow_left₀ hl1_nn hl1_le 4
      _ = 28561 := by norm_num
  have hR_ge : (250047 / 8 : ℝ) ≤ randic G := by
    have h := randic_radialTree_ge_leaves (r := 2) (k := 63) (by decide) (by decide)
    push_cast at h
    have h64 : Real.sqrt ((63 : ℝ) + 1) = 8 := by
      rw [show (63 : ℝ) + 1 = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h64] at h
    norm_num at h
    exact h
  rw [hrad]
  change (lambda1 G) ^ 4 < randic G
  linarith

/-- **Unbounded Tree Violation of Conjecture #39 at Every Fixed Radius `r ≥ 3`**. -/
theorem table1_conj39_trees_unbounded_for_all_rad_ge_three {r : ℕ} (hr3 : 3 ≤ r) (M : ℝ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      2 ≤ n ∧ G.IsTree ∧ rad G = r ∧
      (lambda1 G) ^ (1 + rad G) + M < randic G := by
  -- Take `k = 4 * m ^ 2` with `m ≥ 2` large!
  -- `λ₁ ≤ 2 √k = 4 m`, `λ₁^(1+r) ≤ 4^(1+r) * m^(1+r)`, while `√(k+1) ≤ 3 m` (`4 m^2 + 1 ≤ 9 m^2` for `m ≥ 1`),
  -- so `randic ≥ (4 m^2)^r / (3 m) = (4^r / 3) * m^(2r - 1) ≥ (4^r / 3) * m * m^(1+r)` since `2r - 1 ≥ (1+r) + 1` for `r ≥ 3`!
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (12 * |M| + 12 * (4 : ℝ) ^ (1 + r) + 4)
  let m : ℕ := m₀ + 2
  let k : ℕ := 4 * m ^ 2
  have hm_ge2 : 2 ≤ m := by omega
  have hk2 : 2 ≤ k := by simp only [k]; nlinarith
  have hk1 : 1 ≤ k := by omega
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  let G := radialTree (r' + 1) k
  have h2 : 2 ≤ radialTreeOrder (r' + 1) k := two_le_radialTreeOrder (by omega) hk1
  have htree : G.IsTree := isTree_radialTree (r' + 1) k hk1
  have hrad : rad G = r' + 1 := rad_radialTree (by omega) hk2
  refine ⟨radialTreeOrder (r' + 1) k, G, inferInstance, h2, htree, hrad, ?_⟩
  have hl1_le : lambda1 G ≤ 4 * (m : ℝ) := by
    have h := lambda1_radialTree_le_two_sqrt r' k hk1
    have hsqrt : Real.sqrt (k : ℝ) = 2 * (m : ℝ) := by
      have hk_eq : (k : ℝ) = (2 * (m : ℝ)) ^ 2 := by simp only [k]; push_cast; ring
      rw [hk_eq, Real.sqrt_sq (by positivity)]
    linarith
  have hl1_nn : 0 ≤ lambda1 G := le_of_lt (lambda1_pos G h2 htree.connected)
  have hpow_le : (lambda1 G) ^ (1 + (r' + 1)) ≤
      ((4 : ℝ) ^ (1 + (r' + 1))) * (m : ℝ) ^ (1 + (r' + 1)) := by
    calc (lambda1 G) ^ (1 + (r' + 1))
        ≤ (4 * (m : ℝ)) ^ (1 + (r' + 1)) := pow_le_pow_left₀ hl1_nn hl1_le _
      _ = ((4 : ℝ) ^ (1 + (r' + 1))) * (m : ℝ) ^ (1 + (r' + 1)) := mul_pow _ _ _
  have hsqrt_k1 : Real.sqrt ((k : ℝ) + 1) ≤ 3 * (m : ℝ) := by
    have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
    have hsq_le : (k : ℝ) + 1 ≤ (3 * (m : ℝ)) ^ 2 := by
      simp only [k]; push_cast; nlinarith
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 3 * (m : ℝ))]
    exact Real.sqrt_le_sqrt hsq_le
  have hR_ge : (((4 : ℝ) ^ (r' + 1)) / 3) * (m : ℝ) ^ (2 * (r' + 1) - 1) ≤ randic G := by
    have hleaf := randic_radialTree_ge_leaves (r := r') (k := k) (by omega) hk1
    have hm_pos : 0 < (m : ℝ) := by positivity
    have hsqrt_pos : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hdiv_ge : ((k : ℝ) ^ (r' + 1)) / (3 * (m : ℝ)) ≤
        ((k : ℝ) ^ (r' + 1)) / Real.sqrt ((k : ℝ) + 1) :=
      div_le_div_of_nonneg_left (by positivity) hsqrt_pos hsqrt_k1
    have hsimp : ((k : ℝ) ^ (r' + 1)) / (3 * (m : ℝ)) =
        (((4 : ℝ) ^ (r' + 1)) / 3) * (m : ℝ) ^ (2 * (r' + 1) - 1) := by
      have hk_pow : (k : ℝ) ^ (r' + 1) = ((4 : ℝ) ^ (r' + 1)) * (m : ℝ) ^ (2 * (r' + 1)) := by
        simp only [k]; push_cast; rw [mul_pow, ← pow_mul]
      have hm_split : (m : ℝ) ^ (2 * (r' + 1)) = (m : ℝ) ^ (2 * (r' + 1) - 1) * (m : ℝ) := by
        have hexp_eq : 2 * (r' + 1) = (2 * (r' + 1) - 1) + 1 := by omega
        conv_lhs => rw [hexp_eq, pow_succ]
      rw [hk_pow, hm_split]
      field_simp [ne_of_gt hm_pos]
    rw [← hsimp]
    exact hdiv_ge.trans hleaf
  -- Since `3 ≤ r' + 1`, `2 * (r' + 1) - 1 ≥ (1 + (r' + 1)) + 1` and `4 ^ (r' + 1) ≥ 16 ≥ 3`!
  have hexp_ge : (1 + (r' + 1)) + 1 ≤ 2 * (r' + 1) - 1 := by omega
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hm_pow_ge : (m : ℝ) ^ (1 + (r' + 1)) * (m : ℝ) ≤ (m : ℝ) ^ (2 * (r' + 1) - 1) := by
    have h1 : (m : ℝ) ^ ((1 + (r' + 1)) + 1) ≤ (m : ℝ) ^ (2 * (r' + 1) - 1) :=
      pow_le_pow_right₀ hm_ge1 hexp_ge
    simpa [pow_succ] using h1
  have h4_ge3 : (1 : ℝ) ≤ ((4 : ℝ) ^ (r' + 1)) / 3 := by
    have h4_3 : (4 : ℝ) ^ 3 ≤ (4 : ℝ) ^ (r' + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega : 3 ≤ r' + 1)
    linarith [show (4 : ℝ) ^ 3 = 64 by norm_num]
  have hm_gt : 12 * |M| + 12 * (4 : ℝ) ^ (1 + (r' + 1)) + 4 < (m : ℝ) := by
    have : (m₀ : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : m₀ < m)
    linarith
  have hM_le : M ≤ |M| := le_abs_self M
  have hm_pow_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ (1 + (r' + 1)) := one_le_pow₀ hm_ge1
  have hR_ge2 : (m : ℝ) ^ (1 + (r' + 1)) * (m : ℝ) ≤ randic G := by
    calc (m : ℝ) ^ (1 + (r' + 1)) * (m : ℝ)
        ≤ 1 * (m : ℝ) ^ (2 * (r' + 1) - 1) := by linarith
      _ ≤ (((4 : ℝ) ^ (r' + 1)) / 3) * (m : ℝ) ^ (2 * (r' + 1) - 1) :=
          mul_le_mul_of_nonneg_right h4_ge3 (by positivity)
      _ ≤ randic G := hR_ge
  rw [hrad]
  have hM_nn : 0 ≤ |M| := abs_nonneg M
  have h4_pos : 0 < (4 : ℝ) ^ (1 + (r' + 1)) := by positivity
  nlinarith

/-- **Uniform Large-Branching Divergence of Conjecture #38 at Every Fixed Radius `r ≥ 3`**:
For every `r ≥ 3` and every `M : ℝ`, there exists `K ≥ 2` such that for ALL `k ≥ K`,
`radialTree r k` is a tree of radius `r` satisfying
`rk(L(T_r(k))) - λ₁(T_r(k)) ^ (2 + rad(T_r(k))) > M`. -/
theorem table1_conj38_tendsto_atTop_for_all_rad_ge_three {r : ℕ} (hr3 : 3 ≤ r) (M : ℝ) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ k ≥ K,
      (radialTree r k).IsTree ∧
      rad (radialTree r k) = r ∧
      (rkLap (radialTree r k) : ℝ) -
        (lambda1 (radialTree r k)) ^ (2 + rad (radialTree r k)) > M := by
  let B : ℝ := |M| + (2 : ℝ) ^ (2 + r) + 2
  have hB_pos : 0 < B := by positivity
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (B ^ 2)
  refine ⟨K₀ + 2, by omega, fun k hk => ?_⟩
  have hk2 : 2 ≤ k := by omega
  have hk1 : 1 ≤ k := by omega
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  let G := radialTree (r' + 1) k
  have h2 : 2 ≤ radialTreeOrder (r' + 1) k := two_le_radialTreeOrder (by omega) hk1
  have htree : G.IsTree := isTree_radialTree (r' + 1) k hk1
  have hrad : rad G = r' + 1 := rad_radialTree (by omega) hk2
  refine ⟨htree, hrad, ?_⟩
  let u : ℝ := Real.sqrt (k : ℝ)
  have hu_sq : u ^ 2 = (k : ℝ) := Real.sq_sqrt (by positivity)
  have hu_ge1 : (1 : ℝ) ≤ u := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hk1)
  have hu_gt_B : B < u := by
    have hk_gt : B ^ 2 < (k : ℝ) := by
      have : (K₀ : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : K₀ < k)
      linarith
    rw [← hu_sq] at hk_gt
    nlinarith [Real.sqrt_nonneg (k : ℝ)]
  have hl1_le : lambda1 G ≤ 2 * u := lambda1_radialTree_le_two_sqrt r' k hk1
  have hl1_nn : 0 ≤ lambda1 G := le_of_lt (lambda1_pos G h2 htree.connected)
  have hpow_le : (lambda1 G) ^ (2 + (r' + 1)) ≤
      ((2 : ℝ) ^ (2 + (r' + 1))) * u ^ (2 + (r' + 1)) := by
    calc (lambda1 G) ^ (2 + (r' + 1))
        ≤ (2 * u) ^ (2 + (r' + 1)) := pow_le_pow_left₀ hl1_nn hl1_le _
      _ = ((2 : ℝ) ^ (2 + (r' + 1))) * u ^ (2 + (r' + 1)) := mul_pow _ _ _
  have hrkLap_ge : u ^ (2 * (r' + 1)) ≤ (rkLap G : ℝ) := by
    rw [rkLap_eq_sub_one G htree.connected]
    have hord := pow_add_one_le_radialTreeOrder r' k
    have hnat : k ^ (r' + 1) ≤ radialTreeOrder (r' + 1) k - 1 := by omega
    have hreal : ((k : ℝ)) ^ (r' + 1) ≤ (radialTreeOrder (r' + 1) k - 1 : ℕ) := by
      exact_mod_cast hnat
    rwa [← hu_sq, ← pow_mul] at hreal
  have hexp_ge : (2 + (r' + 1)) + 1 ≤ 2 * (r' + 1) := by omega
  have hu_pow_ge : u ^ (2 + (r' + 1)) * u ≤ u ^ (2 * (r' + 1)) := by
    simpa [pow_succ] using pow_le_pow_right₀ hu_ge1 hexp_ge
  have hu_pow_ge1 : (1 : ℝ) ≤ u ^ (2 + (r' + 1)) := one_le_pow₀ hu_ge1
  have hM_le : M ≤ |M| := le_abs_self M
  have hM_nn : 0 ≤ |M| := abs_nonneg M
  have h2_pos : 0 < (2 : ℝ) ^ (2 + (r' + 1)) := by positivity
  rw [hrad]
  dsimp [B] at hu_gt_B
  nlinarith

/-- **Uniform Large-Branching Tree Divergence of Conjecture #39 at Every Fixed Radius `r ≥ 3`**:
For every `r ≥ 3` and every `M : ℝ`, there exists `K ≥ 2` such that for ALL `k ≥ K`,
`radialTree r k` is a tree of radius `r` satisfying
`R(T_r(k)) - λ₁(T_r(k)) ^ (1 + rad(T_r(k))) > M`. -/
theorem table1_conj39_trees_tendsto_atTop_for_all_rad_ge_three {r : ℕ} (hr3 : 3 ≤ r) (M : ℝ) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ k ≥ K,
      (radialTree r k).IsTree ∧
      rad (radialTree r k) = r ∧
      randic (radialTree r k) -
        (lambda1 (radialTree r k)) ^ (1 + rad (radialTree r k)) > M := by
  let B : ℝ := 2 * |M| + 2 * (2 : ℝ) ^ (1 + r) + 4
  have hB_pos : 0 < B := by positivity
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (B ^ 2)
  refine ⟨K₀ + 2, by omega, fun k hk => ?_⟩
  have hk2 : 2 ≤ k := by omega
  have hk1 : 1 ≤ k := by omega
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  let G := radialTree (r' + 1) k
  have h2 : 2 ≤ radialTreeOrder (r' + 1) k := two_le_radialTreeOrder (by omega) hk1
  have htree : G.IsTree := isTree_radialTree (r' + 1) k hk1
  have hrad : rad G = r' + 1 := rad_radialTree (by omega) hk2
  refine ⟨htree, hrad, ?_⟩
  let u : ℝ := Real.sqrt (k : ℝ)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < k))
  have hu_sq : u ^ 2 = (k : ℝ) := Real.sq_sqrt (by positivity)
  have hu_ge1 : (1 : ℝ) ≤ u := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hk1)
  have hu_gt_B : B < u := by
    have hk_gt : B ^ 2 < (k : ℝ) := by
      have : (K₀ : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : K₀ < k)
      linarith
    rw [← hu_sq] at hk_gt
    nlinarith [le_of_lt hu_pos]
  have hl1_le : lambda1 G ≤ 2 * u := lambda1_radialTree_le_two_sqrt r' k hk1
  have hl1_nn : 0 ≤ lambda1 G := le_of_lt (lambda1_pos G h2 htree.connected)
  have hpow_le : (lambda1 G) ^ (1 + (r' + 1)) ≤
      ((2 : ℝ) ^ (1 + (r' + 1))) * u ^ (1 + (r' + 1)) := by
    calc (lambda1 G) ^ (1 + (r' + 1))
        ≤ (2 * u) ^ (1 + (r' + 1)) := pow_le_pow_left₀ hl1_nn hl1_le _
      _ = ((2 : ℝ) ^ (1 + (r' + 1))) * u ^ (1 + (r' + 1)) := mul_pow _ _ _
  have hsqrt_k1 : Real.sqrt ((k : ℝ) + 1) ≤ 2 * u := by
    have hk1_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hsq_le : (k : ℝ) + 1 ≤ (2 * u) ^ 2 := by nlinarith [hu_sq]
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * u)]
    exact Real.sqrt_le_sqrt hsq_le
  have hR_ge : (1 / 2 : ℝ) * u ^ (2 * (r' + 1) - 1) ≤ randic G := by
    have hleaf := randic_radialTree_ge_leaves (r := r') (k := k) (by omega) hk1
    have hsqrt_pos : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hdiv_ge : ((k : ℝ) ^ (r' + 1)) / (2 * u) ≤
        ((k : ℝ) ^ (r' + 1)) / Real.sqrt ((k : ℝ) + 1) :=
      div_le_div_of_nonneg_left (by positivity) hsqrt_pos hsqrt_k1
    have hsimp : ((k : ℝ) ^ (r' + 1)) / (2 * u) =
        (1 / 2 : ℝ) * u ^ (2 * (r' + 1) - 1) := by
      rw [← hu_sq, ← pow_mul]
      have hu_split : u ^ (2 * (r' + 1)) = u ^ (2 * (r' + 1) - 1) * u := by
        have hexp_eq : 2 * (r' + 1) = (2 * (r' + 1) - 1) + 1 := by omega
        conv_lhs => rw [hexp_eq, pow_succ]
      rw [hu_split]
      field_simp [ne_of_gt hu_pos]
    rw [← hsimp]
    exact hdiv_ge.trans hleaf
  have hexp_ge : (1 + (r' + 1)) + 1 ≤ 2 * (r' + 1) - 1 := by omega
  have hu_pow_ge : u ^ (1 + (r' + 1)) * u ≤ u ^ (2 * (r' + 1) - 1) := by
    simpa [pow_succ] using pow_le_pow_right₀ hu_ge1 hexp_ge
  have hu_pow_ge1 : (1 : ℝ) ≤ u ^ (1 + (r' + 1)) := one_le_pow₀ hu_ge1
  have hM_le : M ≤ |M| := le_abs_self M
  have hM_nn : 0 ≤ |M| := abs_nonneg M
  have h2_pos : 0 < (2 : ℝ) ^ (1 + (r' + 1)) := by positivity
  rw [hrad]
  dsimp [B] at hu_gt_B
  nlinarith

end RadialTree

/-! ### Part 3: Radius-2 Sibling-Matched Radial Family `siblingMatchedRadial h` Refuting Conjecture #39 -/

section SiblingMatchedRadial

/-- Involution pairing consecutive leaves `1 + 2h + 2t ↔ 1 + 2h + 2t + 1` in Layer `2`
of `radialTree 2 (2 * h)`. -/
def leafMateIdx (h v : ℕ) : ℕ :=
  let base := 1 + 2 * h
  if (v - base) % 2 = 0 then v + 1 else v - 1

lemma leafMateIdx_properties {h v : ℕ} (hh : 1 ≤ h)
    (hv_lo : 1 + 2 * h ≤ v) (hv_hi : v < radialTreeOrder 2 (2 * h)) :
    1 + 2 * h ≤ leafMateIdx h v ∧
    leafMateIdx h v < radialTreeOrder 2 (2 * h) ∧
    leafMateIdx h v ≠ v ∧
    leafMateIdx h (leafMateIdx h v) = v ∧
    (leafMateIdx h v - 1) / (2 * h) = (v - 1) / (2 * h) := by
  have hord : radialTreeOrder 2 (2 * h) = (1 + 2 * h) + 2 * (2 * h ^ 2) := by
    simp [radialTreeOrder]; ring
  let base := 1 + 2 * h
  let idx := v - base
  have hv_eq : v = base + idx := by omega
  have hidx_lt : idx < 2 * (2 * h ^ 2) := by omega
  by_cases heven : idx % 2 = 0
  · obtain ⟨t, ht⟩ : ∃ t, idx = 2 * t := ⟨idx / 2, by omega⟩
    have hsub_idx : v - (1 + 2 * h) = idx := rfl
    have hmate_v : leafMateIdx h v = v + 1 := by
      simp only [leafMateIdx, hsub_idx, heven, ↓reduceIte]
    have hmate : leafMateIdx h v = base + (2 * t + 1) := by omega
    have ht_lt : t < 2 * h ^ 2 := by omega
    refine ⟨by omega, by omega, by omega, ?_, ?_⟩
    · have hsub2 : (v + 1) - (1 + 2 * h) = 2 * t + 1 := by omega
      have hmod2 : (2 * t + 1) % 2 = 1 := by omega
      rw [hmate_v]
      simp only [leafMateIdx, hsub2, hmod2]
      simp
    · have hv1 : v - 1 = 2 * (h + t) := by omega
      have hm1 : leafMateIdx h v - 1 = 2 * (h + t) + 1 := by omega
      rw [hv1, hm1]
      let q := (2 * (h + t)) / (2 * h)
      let r := (2 * (h + t)) % (2 * h)
      have hdm : (2 * h) * q + r = 2 * (h + t) := Nat.div_add_mod (2 * (h + t)) (2 * h)
      have hr_lt : r < 2 * h := Nat.mod_lt _ (by omega)
      have heven_hq : (2 * h) * q = 2 * (h * q) := by ring
      have hr1_lt : r + 1 < 2 * h := by omega
      have hsum : 2 * (h + t) + 1 = (r + 1) + (2 * h) * q := by omega
      rw [hsum, Nat.add_mul_div_left _ _ (by omega : 0 < 2 * h),
        Nat.div_eq_zero_iff.mpr (Or.inr hr1_lt), zero_add]
  · have hodd : idx % 2 = 1 := by omega
    obtain ⟨t, ht⟩ : ∃ t, idx = 2 * t + 1 := ⟨idx / 2, by omega⟩
    have hsub_idx : v - (1 + 2 * h) = idx := rfl
    have hmate_v : leafMateIdx h v = v - 1 := by
      simp only [leafMateIdx, hsub_idx, hodd]
      simp
    have hmate : leafMateIdx h v = base + 2 * t := by omega
    have ht_lt : t < 2 * h ^ 2 := by omega
    refine ⟨by omega, by omega, by omega, ?_, ?_⟩
    · have hsub2 : (v - 1) - (1 + 2 * h) = 2 * t := by omega
      have hmod2 : (2 * t) % 2 = 0 := by omega
      rw [hmate_v]
      simp only [leafMateIdx, hsub2, hmod2, ↓reduceIte]
      omega
    · have hv1 : v - 1 = 2 * (h + t) + 1 := by omega
      have hm1 : leafMateIdx h v - 1 = 2 * (h + t) := by omega
      rw [hv1, hm1]
      let q := (2 * (h + t)) / (2 * h)
      let r := (2 * (h + t)) % (2 * h)
      have hdm : (2 * h) * q + r = 2 * (h + t) := Nat.div_add_mod (2 * (h + t)) (2 * h)
      have hr_lt : r < 2 * h := Nat.mod_lt _ (by omega)
      have heven_hq : (2 * h) * q = 2 * (h * q) := by ring
      have hr1_lt : r + 1 < 2 * h := by omega
      have hsum : 2 * (h + t) + 1 = (r + 1) + (2 * h) * q := by omega
      rw [hsum, Nat.add_mul_div_left _ _ (by omega : 0 < 2 * h),
        Nat.div_eq_zero_iff.mpr (Or.inr hr1_lt), zero_add]

/-- Radius-2 sibling-matched radial graph `M'(2h)` on `1 + (2h) + (2h)²` vertices:
`radialTree 2 (2 * h)` together with a perfect matching on Layer `2` pairing consecutive siblings. -/
def siblingMatchedRadial (h : ℕ) : SimpleGraph (Fin (radialTreeOrder 2 (2 * h))) where
  Adj u v :=
    (radialTree 2 (2 * h)).Adj u v ∨
    (1 ≤ h ∧ 1 + 2 * h ≤ u.val ∧ 1 + 2 * h ≤ v.val ∧ leafMateIdx h u.val = v.val)
  symm := ⟨fun u v hadj => by
    rcases hadj with htree | ⟨hh, hu, hv, hmate⟩
    · exact Or.inl htree.symm
    · refine Or.inr ⟨hh, hv, hu, ?_⟩
      have hp := leafMateIdx_properties hh hu u.isLt
      rw [← hmate, hp.2.2.2.1]⟩
  loopless := ⟨fun u hadj => by
    rcases hadj with htree | ⟨hh, hu, _, hmate⟩
    · exact SimpleGraph.irrefl (radialTree 2 (2 * h)) htree
    · exact (leafMateIdx_properties hh hu u.isLt).2.2.1 hmate⟩

instance (h : ℕ) : DecidableRel (siblingMatchedRadial h).Adj := by
  intro u v
  unfold siblingMatchedRadial
  infer_instance

lemma radialTree_le_siblingMatchedRadial (h : ℕ) :
    radialTree 2 (2 * h) ≤ siblingMatchedRadial h :=
  fun _ _ hadj => Or.inl hadj

lemma connected_siblingMatchedRadial (h : ℕ) (hh : 1 ≤ h) :
    (siblingMatchedRadial h).Connected := by
  have htc := connected_radialTree 2 (2 * h) (by omega)
  have : Nonempty (Fin (radialTreeOrder 2 (2 * h))) := htc.nonempty
  refine ⟨fun u v => ?_⟩
  obtain ⟨p⟩ := htc u v
  exact (p.map (SimpleGraph.Hom.ofLE (radialTree_le_siblingMatchedRadial h))).reachable

/-- Exact radius `rad (siblingMatchedRadial h) = 2` for every `h ≥ 1`:
sibling-matching edges preserve `branchOf (2 * h) 2`, so every walk between distinct branches
still passes through root `0`! -/
lemma rad_siblingMatchedRadial (h : ℕ) (hh : 1 ≤ h) :
    rad (siblingMatchedRadial h) = 2 := by
  let k := 2 * h
  have hk2 : 2 ≤ k := by omega
  have hk1 : 1 ≤ k := by omega
  let T := radialTree 2 k
  let G := siblingMatchedRadial h
  let root : Fin (radialTreeOrder 2 k) := ⟨0, lt_of_lt_of_le zero_lt_one (radialTreeOrder_pos 2 k)⟩
  have hT_le_G : T ≤ G := radialTree_le_siblingMatchedRadial h
  -- 1. `ecc G root ≤ 2` since `T ≤ G` and `ecc T root ≤ 2`
  have hecc_root_le2 : ecc G root ≤ 2 := by
    refine Finset.sup_le fun v _ => ?_
    calc G.dist root v
        ≤ T.dist root v :=
          SimpleGraph.Reachable.dist_anti hT_le_G (connected_radialTree 2 k hk1 root v)
      _ = layerOf k 2 v.val := dist_root_radialTree hk1 v
      _ ≤ 2 := layerOf_le k 2 v.val
  apply le_antisymm
  · exact (rad_le_ecc G root).trans hecc_root_le2
  · -- 2. Every vertex `u` has `2 ≤ ecc G u`
    have hne : (Finset.univ : Finset (Fin (radialTreeOrder 2 k))).Nonempty :=
      ⟨root, Finset.mem_univ _⟩
    simp only [rad, hne, ↓reduceDIte]
    refine Finset.le_inf' hne _ fun u _ => ?_
    -- `branchOf k 2` is still invariant along all edges of `G` not touching `0`!
    have hbr_inv : ∀ {a b : Fin (radialTreeOrder 2 k)},
        G.Adj a b → a.val ≠ 0 → b.val ≠ 0 → branchOf k 2 a.val = branchOf k 2 b.val := by
      intro a b hadj ha0 hb0
      rcases hadj with htree | ⟨_, ha_lo, _, hmate⟩
      · rcases htree with ⟨_, hdiv⟩ | ⟨_, hdiv⟩
        · have hbk : k < b.val := by
            have h1 : 1 ≤ (b.val - 1) / k := by rw [hdiv]; omega
            have h2 := (Nat.le_div_iff_mul_le (by omega : 0 < k)).mp h1
            omega
          rw [branchOf_parent hk1 hbk b.isLt, hdiv]
        · have hak : k < a.val := by
            have h1 : 1 ≤ (a.val - 1) / k := by rw [hdiv]; omega
            have h2 := (Nat.le_div_iff_mul_le (by omega : 0 < k)).mp h1
            omega
          rw [branchOf_parent hk1 hak a.isLt, hdiv]
      · -- Sibling mate edge: `(b.val - 1) / k = (a.val - 1) / k`!
        have hp := leafMateIdx_properties hh ha_lo a.isLt
        have hpar_eq : (b.val - 1) / k = (a.val - 1) / k := by
          rw [← hmate]; exact hp.2.2.2.2
        have hak : k < a.val := by omega
        have hbk : k < b.val := by rw [← hmate]; have := hp.1; omega
        rw [branchOf_parent hk1 hak a.isLt, branchOf_parent hk1 hbk b.isLt, hpar_eq]
    -- Also `layerOf k 2` changes by at most `1` along edges of `G` (it changes by `0` on mate edges!)
    have hlay_walk : ∀ {a b : Fin (radialTreeOrder 2 k)} (p : G.Walk a b),
        layerOf k 2 b.val ≤ layerOf k 2 a.val + p.length := by
      intro a b p
      induction p with
      | nil => simp
      | @cons x y z hadj _ ih =>
        have hstep : layerOf k 2 y.val ≤ layerOf k 2 x.val + 1 := by
          rcases hadj with htree | ⟨_, hx_lo, hy_lo, _⟩
          · have h1 := (layerOf_walk_diff_le hk1 htree.toWalk).1
            simpa using h1
          · have hx2 : layerOf k 2 x.val = 2 :=
              (layerOf_eq_max_iff hk1 x.isLt).mpr (by simp [radialTreeOrder]; omega)
            have hy2 : layerOf k 2 y.val = 2 :=
              (layerOf_eq_max_iff hk1 y.isLt).mpr (by simp [radialTreeOrder]; omega)
            omega
        simp only [SimpleGraph.Walk.length_cons]
        omega
    have hdist_root_G : ∀ v : Fin (radialTreeOrder 2 k),
        layerOf k 2 v.val ≤ G.dist root v := by
      intro v
      obtain ⟨p, hp⟩ := (connected_siblingMatchedRadial h hh).exists_walk_length_eq_dist root v
      change p.length = G.dist root v at hp
      have hl := hlay_walk p
      have hr0 : layerOf k 2 root.val = 0 := (layerOf_eq_zero_iff 2 0 root.isLt).mpr rfl
      omega
    by_cases hu0 : u.val = 0
    · have hueq : u = root := Fin.ext hu0
      subst hueq
      obtain ⟨hlt1, hlay1, _⟩ := branchLeaf_props hk1 le_rfl hk1 2 (by decide)
      let leaf₁ : Fin (radialTreeOrder 2 k) := ⟨branchLeaf k 1 2, hlt1⟩
      have hd2 : 2 ≤ G.dist root leaf₁ := by
        have h := hdist_root_G leaf₁
        rwa [hlay1] at h
      exact hd2.trans (dist_le_ecc G root leaf₁)
    · have hu_br_bounds := branchOf_bounds hk1 2 u.val (by omega) u.isLt
      let b : ℕ := if branchOf k 2 u.val = 1 then 2 else 1
      have hb1 : 1 ≤ b := by simp only [b]; split_ifs <;> omega
      have hbk : b ≤ k := by simp only [b]; split_ifs <;> omega
      have hb_ne : branchOf k 2 u.val ≠ b := by simp only [b]; split_ifs <;> omega
      obtain ⟨hlt_b, hlay_b, hbr_b⟩ := branchLeaf_props hk1 hb1 hbk 2 (by decide)
      let leaf_b : Fin (radialTreeOrder 2 k) := ⟨branchLeaf k b 2, hlt_b⟩
      have hleaf_ne0 : leaf_b.val ≠ 0 := by
        intro h0
        dsimp [leaf_b] at h0
        have := (layerOf_eq_zero_iff 2 (branchLeaf k b 2) hlt_b).mpr h0
        omega
      obtain ⟨p, hp⟩ := (connected_siblingMatchedRadial h hh).exists_walk_length_eq_dist u leaf_b
      change p.length = G.dist u leaf_b at hp
      have hroot_mem : root ∈ p.support := by
        have hwalk_root : ∀ {x y : Fin (radialTreeOrder 2 k)} (q : G.Walk x y),
            x.val ≠ 0 → y.val ≠ 0 → branchOf k 2 x.val ≠ branchOf k 2 y.val →
            root ∈ q.support := by
          intro x y q
          induction q with
          | nil => intro _ _ hne'; exact (hne' rfl).elim
          | @cons x x' y hadj q' ih =>
            intro hx0 hy0 hne'
            by_cases hx'0 : x'.val = 0
            · have hx'eq : x' = root := Fin.ext hx'0
              rw [SimpleGraph.Walk.support_cons, List.mem_cons]
              right; rw [← hx'eq]; exact SimpleGraph.Walk.start_mem_support q'
            · rw [SimpleGraph.Walk.support_cons, List.mem_cons]
              right
              exact ih hx'0 hy0 ((hbr_inv hadj hx0 hx'0) ▸ hne')
        exact hwalk_root p hu0 hleaf_ne0 (by rwa [hbr_b])
      let p₂ := p.dropUntil root hroot_mem
      have hlen_ge : p₂.length ≤ p.length := by
        have happ : (p.takeUntil root hroot_mem).append p₂ = p :=
          SimpleGraph.Walk.take_spec p hroot_mem
        rw [← happ, SimpleGraph.Walk.length_append]
        omega
      have hp₂_ge2 : 2 ≤ p₂.length := by
        have hl := hlay_walk p₂
        have hr0 : layerOf k 2 root.val = 0 := (layerOf_eq_zero_iff 2 0 root.isLt).mpr rfl
        rw [hr0, hlay_b] at hl
        omega
      have hdist_ge2 : 2 ≤ G.dist u leaf_b := by omega
      exact hdist_ge2.trans (dist_le_ecc G u leaf_b)

/-! ### Exact Neighborhoods & Degrees of `siblingMatchedRadial h` -/

lemma neighborFinset_siblingMatchedRadial_root (h : ℕ) (_hh : 1 ≤ h) :
    (siblingMatchedRadial h).neighborFinset ⟨0, by simp [radialTreeOrder]⟩ =
      (radialTree 2 (2 * h)).neighborFinset ⟨0, by simp [radialTreeOrder]⟩ := by
  ext v
  rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
  simp only [siblingMatchedRadial]
  constructor
  · rintro (htree | ⟨_, h0, _, _⟩); exact htree; omega
  · exact Or.inl

lemma neighborFinset_siblingMatchedRadial_layer1 (h : ℕ) (_hh : 1 ≤ h)
    (u : Fin (radialTreeOrder 2 (2 * h))) (_hu_pos : 0 < u.val) (hu_l1 : u.val < 1 + 2 * h) :
    (siblingMatchedRadial h).neighborFinset u =
      (radialTree 2 (2 * h)).neighborFinset u := by
  ext v
  rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
  simp only [siblingMatchedRadial]
  constructor
  · rintro (htree | ⟨_, hu_lo, _, _⟩); exact htree; omega
  · exact Or.inl

lemma neighborFinset_siblingMatchedRadial_layer2 (h : ℕ) (hh : 1 ≤ h)
    (u : Fin (radialTreeOrder 2 (2 * h))) (hu_l2 : 1 + 2 * h ≤ u.val) :
    (siblingMatchedRadial h).neighborFinset u =
      insert ⟨leafMateIdx h u.val, (leafMateIdx_properties hh hu_l2 u.isLt).2.1⟩
        ((radialTree 2 (2 * h)).neighborFinset u) := by
  ext v
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
  simp only [siblingMatchedRadial, Fin.ext_iff]
  constructor
  · rintro (htree | ⟨_, _, _, hmate⟩)
    · exact Or.inr htree
    · exact Or.inl hmate.symm
  · rintro (hv_eq | htree)
    · right
      have hp := leafMateIdx_properties hh hu_l2 u.isLt
      exact ⟨hh, hu_l2, by rw [hv_eq]; exact hp.1, hv_eq.symm⟩
    · exact Or.inl htree

lemma mate_notMem_radialTree_neighborFinset (h : ℕ) (hh : 1 ≤ h)
    (u : Fin (radialTreeOrder 2 (2 * h))) (hu_l2 : 1 + 2 * h ≤ u.val) :
    (⟨leafMateIdx h u.val, (leafMateIdx_properties hh hu_l2 u.isLt).2.1⟩ :
      Fin (radialTreeOrder 2 (2 * h))) ∉ (radialTree 2 (2 * h)).neighborFinset u := by
  have hS1 : radialTreeOrder 1 (2 * h) = 1 + 2 * h := by simp [radialTreeOrder]
  rw [neighborFinset_radialTree_leaf 1 (2 * h) (by omega) u (by omega), Finset.mem_singleton,
    Fin.ext_iff]
  dsimp
  have hp := leafMateIdx_properties hh hu_l2 u.isLt
  have hpar_lt : (u.val - 1) / (2 * h) < 1 + 2 * h := by
    have h1 := parent_lt_prev (r := 1) (k := 2 * h) (by omega) (by omega) u.isLt
    rwa [hS1] at h1
  have hmate_ge := hp.1
  omega

lemma degree_siblingMatchedRadial_root (h : ℕ) (hh : 1 ≤ h) :
    (siblingMatchedRadial h).degree ⟨0, by simp [radialTreeOrder]⟩ = 2 * h := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    neighborFinset_siblingMatchedRadial_root h hh,
    SimpleGraph.card_neighborFinset_eq_degree]
  exact degree_radialTree_root 1 (2 * h) (by omega)

lemma degree_siblingMatchedRadial_layer1 (h : ℕ) (hh : 1 ≤ h)
    (u : Fin (radialTreeOrder 2 (2 * h))) (hu_pos : 0 < u.val) (hu_l1 : u.val < 1 + 2 * h) :
    (siblingMatchedRadial h).degree u = 2 * h + 1 := by
  have hS1 : radialTreeOrder 1 (2 * h) = 1 + 2 * h := by simp [radialTreeOrder]
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    neighborFinset_siblingMatchedRadial_layer1 h hh u hu_pos hu_l1,
    SimpleGraph.card_neighborFinset_eq_degree]
  exact degree_radialTree_internal 1 (2 * h) (by omega) u hu_pos (by omega)

lemma degree_siblingMatchedRadial_layer2 (h : ℕ) (hh : 1 ≤ h)
    (u : Fin (radialTreeOrder 2 (2 * h))) (hu_l2 : 1 + 2 * h ≤ u.val) :
    (siblingMatchedRadial h).degree u = 2 := by
  have hS1 : radialTreeOrder 1 (2 * h) = 1 + 2 * h := by simp [radialTreeOrder]
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    neighborFinset_siblingMatchedRadial_layer2 h hh u hu_l2,
    Finset.card_insert_of_notMem (mate_notMem_radialTree_neighborFinset h hh u hu_l2),
    SimpleGraph.card_neighborFinset_eq_degree,
    degree_radialTree_leaf 1 (2 * h) (by omega) u (by omega)]

/-- Lower bound on `randic (siblingMatchedRadial h)` (`h ≥ 1`):
summing over Layer-2 vertices (`(2h)²` vertices, each of degree `2` with one Layer-2 mate of degree `2`
and one Layer-1 parent of degree `2h + 1`) yields
`randic (siblingMatchedRadial h) ≥ h² + (2h)² / √(2 * (2h + 1))`. -/
lemma randic_siblingMatchedRadial_ge (h : ℕ) (hh : 1 ≤ h) :
    (h : ℝ) ^ 2 + ((2 * (h : ℝ)) ^ 2) / Real.sqrt (2 * (2 * (h : ℝ) + 1)) ≤
      randic (siblingMatchedRadial h) := by
  let G := siblingMatchedRadial h
  let L : Finset (Fin (radialTreeOrder 2 (2 * h))) :=
    Finset.univ.filter fun u => 1 + 2 * h ≤ u.val
  have hL_card : L.card = (2 * h) ^ 2 := by
    have hcomp : L.card + (Finset.univ \ L).card = radialTreeOrder 2 (2 * h) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ L)]
      have hle : L.card ≤ radialTreeOrder 2 (2 * h) :=
        (Finset.card_le_univ L).trans (by rw [Fintype.card_fin])
      rw [Finset.card_fin]; omega
    have hnotL : (Finset.univ \ L).card = 1 + 2 * h := by
      let emb : Fin (1 + 2 * h) ↪ Fin (radialTreeOrder 2 (2 * h)) :=
        ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt (by simp [radialTreeOrder]; nlinarith)⟩,
          fun i₁ i₂ he => Fin.ext (by simpa using congrArg Fin.val he)⟩
      have heq : Finset.univ \ L = Finset.univ.map emb := by
        ext u
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, L, Finset.mem_filter,
          not_le, Finset.mem_map, emb]
        constructor
        · intro hlt; exact ⟨⟨u.val, hlt⟩, rfl⟩
        · rintro ⟨i, rfl⟩; exact i.isLt
      rw [heq, Finset.card_map, Finset.card_fin]
    have hord : radialTreeOrder 2 (2 * h) = (1 + 2 * h) + (2 * h) ^ 2 := by
      simp [radialTreeOrder]; ring
    omega
  -- For each `u ∈ L`, evaluate its Layer-2 mate contribution (`1 / 2`) and its Layer-1 parent contribution (`1 / √(2 * (2h + 1))`)!
  let wt : Fin (radialTreeOrder 2 (2 * h)) → Fin (radialTreeOrder 2 (2 * h)) → ℝ :=
    fun u v => if G.Adj u v then 1 / Real.sqrt ((G.degree u : ℝ) * (G.degree v : ℝ)) else 0
  have hwt_sym : ∀ u v, wt u v = wt v u := fun u v => by
    simp only [wt, G.adj_comm, mul_comm]
  have hwt_ge : ∀ u v,
      (if u ∈ L ∧ v ∈ L then wt u v else 0) +
      (if u ∈ L ∧ v ∉ L then wt u v else 0) +
      (if u ∉ L ∧ v ∈ L then wt u v else 0) ≤ wt u v := by
    intro u v
    by_cases hu : u ∈ L <;> by_cases hv : v ∈ L
    · simp [hu, hv]
    · simp [hu, hv]
    · simp [hu, hv]
    · simp [hu, hv]; unfold wt; split_ifs <;> positivity
  have hsum_ge :
      (∑ u, ∑ v, if u ∈ L ∧ v ∈ L then wt u v else 0) +
      (∑ u, ∑ v, if u ∈ L ∧ v ∉ L then wt u v else 0) +
      (∑ u, ∑ v, if u ∉ L ∧ v ∈ L then wt u v else 0) ≤
      ∑ u, ∑ v, wt u v := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ => hwt_ge u v
  -- 1. `L × L` block: each `u ∈ L` has unique neighbor in `L`, namely `mate`, both of degree `2` (`wt = 1 / 2`)!
  have hblock_LL : (∑ u, ∑ v, if u ∈ L ∧ v ∈ L then wt u v else 0) = 2 * (h : ℝ) ^ 2 := by
    have hrow : ∀ u,
        (∑ v, if u ∈ L ∧ v ∈ L then wt u v else 0) = if u ∈ L then (1 / 2 : ℝ) else 0 := by
      intro u
      by_cases hu : u ∈ L
      · have hu_l2 : 1 + 2 * h ≤ u.val := (Finset.mem_filter.mp hu).2
        have hp := leafMateIdx_properties hh hu_l2 u.isLt
        let mate : Fin (radialTreeOrder 2 (2 * h)) := ⟨leafMateIdx h u.val, hp.2.1⟩
        have hmate_L : mate ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1⟩
        simp only [hu, true_and, ↓reduceIte]
        rw [Finset.sum_eq_single mate]
        · have hadj_m : G.Adj u mate := Or.inr ⟨hh, hu_l2, hp.1, rfl⟩
          have hdu : G.degree u = 2 := degree_siblingMatchedRadial_layer2 h hh u hu_l2
          have hdm : G.degree mate = 2 := degree_siblingMatchedRadial_layer2 h hh mate hp.1
          simp only [hmate_L, ↓reduceIte, wt, hadj_m, hdu, hdm, Nat.cast_ofNat]
          rw [show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        · intro v _ hvm
          by_cases hv : v ∈ L
          · have hnot_adj : ¬ G.Adj u v := by
              intro hadj
              have hv_nb : v ∈ G.neighborFinset u :=
                (SimpleGraph.mem_neighborFinset G u v).mpr hadj
              have hS1 : radialTreeOrder 1 (2 * h) = 1 + 2 * h := by simp [radialTreeOrder]
              rw [neighborFinset_siblingMatchedRadial_layer2 h hh u hu_l2,
                neighborFinset_radialTree_leaf 1 (2 * h) (by omega) u (by omega)] at hv_nb
              rcases Finset.mem_insert.mp hv_nb with rfl | hpar
              · exact hvm rfl
              · rw [Finset.mem_singleton] at hpar
                have hv_l2 : 1 + 2 * h ≤ v.val := (Finset.mem_filter.mp hv).2
                have hpar_lt : (u.val - 1) / (2 * h) < 1 + 2 * h := by
                  have h1 := parent_lt_prev (r := 1) (k := 2 * h) (by omega) (by omega) u.isLt
                  rwa [hS1] at h1
                have hv_eq_par : v.val = (u.val - 1) / (2 * h) := congrArg Fin.val hpar
                omega
            simp [hv, wt, hnot_adj]
          · simp [hv]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · simp [hu]
    simp_rw [hrow]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hL_card, nsmul_eq_mul]
    push_cast; ring
  -- 2. `L × Lᶜ` block: each `u ∈ L` has unique neighbor in `Lᶜ`, namely `par`, with degrees `2` and `2h + 1`!
  have hblock_LLc : (∑ u, ∑ v, if u ∈ L ∧ v ∉ L then wt u v else 0) =
      ((2 * (h : ℝ)) ^ 2) / Real.sqrt (2 * (2 * (h : ℝ) + 1)) := by
    have hS1 : radialTreeOrder 1 (2 * h) = 1 + 2 * h := by simp [radialTreeOrder]
    have hrow : ∀ u,
        (∑ v, if u ∈ L ∧ v ∉ L then wt u v else 0) =
        if u ∈ L then 1 / Real.sqrt (2 * (2 * (h : ℝ) + 1)) else 0 := by
      intro u
      by_cases hu : u ∈ L
      · have hu_l2 : 1 + 2 * h ≤ u.val := (Finset.mem_filter.mp hu).2
        have hpar_lt : (u.val - 1) / (2 * h) < 1 + 2 * h := by
          have h1 := parent_lt_prev (r := 1) (k := 2 * h) (by omega) (by omega) u.isLt
          rwa [hS1] at h1
        let par : Fin (radialTreeOrder 2 (2 * h)) :=
          ⟨(u.val - 1) / (2 * h), lt_of_lt_of_le hpar_lt (by simp [radialTreeOrder]; nlinarith)⟩
        have hpar_notL : par ∉ L := by simp [L, par, hpar_lt]
        have hpar_pos : 0 < par.val :=
          Nat.div_pos (by omega) (by omega)
        simp only [hu, true_and, ↓reduceIte]
        rw [Finset.sum_eq_single par]
        · have hadj_p : G.Adj u par := Or.inl (Or.inr ⟨by omega, rfl⟩)
          have hdu : G.degree u = 2 := degree_siblingMatchedRadial_layer2 h hh u hu_l2
          have hdp : G.degree par = 2 * h + 1 :=
            degree_siblingMatchedRadial_layer1 h hh par hpar_pos hpar_lt
          simp only [hpar_notL, not_false_eq_true, ↓reduceIte, wt, hadj_p, hdu, hdp]
          push_cast; rfl
        · intro v _ hvp
          by_cases hv : v ∉ L
          · have hnot_adj : ¬ G.Adj u v := by
              intro hadj
              have hv_nb : v ∈ G.neighborFinset u :=
                (SimpleGraph.mem_neighborFinset G u v).mpr hadj
              rw [neighborFinset_siblingMatchedRadial_layer2 h hh u hu_l2,
                neighborFinset_radialTree_leaf 1 (2 * h) (by omega) u (by omega)] at hv_nb
              rcases Finset.mem_insert.mp hv_nb with hmate_eq | hpar_eq
              · have hp := leafMateIdx_properties hh hu_l2 u.isLt
                have hv_in_L : v ∈ L := by
                  rw [hmate_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1⟩
                exact hv hv_in_L
              · rw [Finset.mem_singleton] at hpar_eq
                exact hvp hpar_eq
            simp [hv, wt, hnot_adj]
          · simp [hv]
        · intro hp; exact (hp (Finset.mem_univ _)).elim
      · simp [hu]
    simp_rw [hrow]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hL_card, nsmul_eq_mul]
    push_cast; ring
  have hblock_LcL : (∑ u, ∑ v, if u ∉ L ∧ v ∈ L then wt u v else 0) =
      ((2 * (h : ℝ)) ^ 2) / Real.sqrt (2 * (2 * (h : ℝ) + 1)) := by
    rw [Finset.sum_comm]
    have hswap : ∀ v u,
        (if u ∉ L ∧ v ∈ L then wt u v else 0) =
        (if v ∈ L ∧ u ∉ L then wt v u else 0) := by
      intro v u
      by_cases hu : u ∉ L <;> by_cases hv : v ∈ L <;> simp [hu, hv, hwt_sym]
    simp_rw [hswap]
    exact hblock_LLc
  have h2R := two_mul_randic_eq_sum G
  change 2 * randic G = ∑ u, ∑ v, wt u v at h2R
  linarith

/-- Quotient-matrix Collatz–Wielandt bound for `siblingMatchedRadial h` (`h ≥ 1`):
for any positive weights `w₀, w₁, w₂ > 0` and `c : ℝ` satisfying
`(2h) w₁ ≤ c w₀`, `w₀ + (2h) w₂ ≤ c w₁`, and `w₁ + w₂ ≤ c w₂`,
we have `λ₁(siblingMatchedRadial h) ≤ c`. -/
lemma lambda1_siblingMatchedRadial_le_of_quotient (h : ℕ) (hh : 1 ≤ h)
    (w₀ w₁ w₂ c : ℝ) (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hq0 : (2 * (h : ℝ)) * w₁ ≤ c * w₀)
    (hq1 : w₀ + (2 * (h : ℝ)) * w₂ ≤ c * w₁)
    (hq2 : w₁ + w₂ ≤ c * w₂) :
    lambda1 (siblingMatchedRadial h) ≤ c := by
  let G := siblingMatchedRadial h
  have hn_pos : 0 < radialTreeOrder 2 (2 * h) :=
    lt_of_lt_of_le zero_lt_one (radialTreeOrder_pos 2 (2 * h))
  let w : Fin (radialTreeOrder 2 (2 * h)) → ℝ := fun v =>
    if v.val = 0 then w₀ else if v.val < 1 + 2 * h then w₁ else w₂
  have hw_pos : ∀ v, 0 < w v := by
    intro v; simp only [w]; split_ifs <;> assumption
  refine lambda1_le_of_mulVec_le G hn_pos (connected_siblingMatchedRadial h hh) w hw_pos c fun u => ?_
  rw [SimpleGraph.adjMatrix_mulVec_apply]
  have hS1 : radialTreeOrder 1 (2 * h) = 1 + 2 * h := by simp [radialTreeOrder]
  by_cases hu0 : u.val = 0
  · have hueq : u = ⟨0, by simp [radialTreeOrder]⟩ := Fin.ext hu0
    rw [hueq, neighborFinset_siblingMatchedRadial_root h hh,
      neighborFinset_radialTree_root 1 (2 * h) (by omega)]
    have hch : ∀ v ∈ childrenFinset 1 (2 * h) (by omega) ⟨0, by simp [radialTreeOrder]⟩
        (by dsimp; linarith [radialTreeOrder_pos 1 (2 * h)]),
        w v = w₁ := by
      intro v hv
      obtain ⟨hv_pos, hdiv⟩ := (mem_childrenFinset_iff (by omega) _ v _).mp hv
      have hv_lt : v.val < 1 + 2 * h := by
        have h1 : (v.val - 1) / (2 * h) < 1 := by omega
        have h2 := (Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * h)).mp h1
        omega
      have hv_ne0 : v.val ≠ 0 := by omega
      simp [w, hv_ne0, hv_lt]
    rw [Finset.sum_congr rfl hch, Finset.sum_const, card_childrenFinset, nsmul_eq_mul]
    have hw_root : w ⟨0, by simp [radialTreeOrder]⟩ = w₀ := by simp [w]
    rw [hw_root]
    push_cast; linarith
  · by_cases hu_l1 : u.val < 1 + 2 * h
    · have hu_pos : 0 < u.val := by omega
      have hu_int : u.val < radialTreeOrder 1 (2 * h) := by omega
      rw [neighborFinset_siblingMatchedRadial_layer1 h hh u hu_pos hu_l1,
        neighborFinset_radialTree_internal 1 (2 * h) (by omega) u hu_pos hu_int,
        Finset.sum_insert (parent_notMem_childrenFinset 1 (2 * h) (by omega) u hu_pos hu_int)]
      have hpar0 : (u.val - 1) / (2 * h) = 0 :=
        Nat.div_eq_zero_iff.mpr (Or.inr (by omega))
      have hw_par : w ⟨(u.val - 1) / (2 * h), lt_trans (parent_lt_prev (by omega) hu_pos u.isLt)
          (by simp [radialTreeOrder]; nlinarith [radialTreeOrder_pos 1 (2 * h)])⟩ = w₀ := by
        simp [w, hpar0]
      have hch : ∀ v ∈ childrenFinset 1 (2 * h) (by omega) u hu_int, w v = w₂ := by
        intro v hv
        obtain ⟨hv_pos, hdiv⟩ := (mem_childrenFinset_iff (by omega) u v hu_int).mp hv
        have hv_ge : 1 + 2 * h ≤ v.val := by
          have h1 : 1 ≤ (v.val - 1) / (2 * h) := by omega
          have h2 := (Nat.le_div_iff_mul_le (by omega : 0 < 2 * h)).mp h1
          omega
        have hv_ne0 : v.val ≠ 0 := by omega
        have hv_not_lt : ¬ (v.val < 1 + 2 * h) := by omega
        simp [w, hv_ne0, hv_not_lt]
      change w ⟨(u.val - 1) / (2 * h), _⟩ +
        ∑ x ∈ childrenFinset 1 (2 * h) (by omega) u hu_int, w x ≤ c * w u
      rw [hw_par, Finset.sum_congr rfl hch, Finset.sum_const, card_childrenFinset, nsmul_eq_mul]
      have hwu : w u = w₁ := by simp [w, hu0, hu_l1]
      rw [hwu]
      push_cast; linarith
    · -- Layer 2 vertex: `1` mate in Layer 2 (`w₂`) + `1` parent in Layer 1 (`w₁`)
      have hu_l2 : 1 + 2 * h ≤ u.val := by omega
      have hu_leaf : radialTreeOrder 1 (2 * h) ≤ u.val := by omega
      rw [neighborFinset_siblingMatchedRadial_layer2 h hh u hu_l2,
        Finset.sum_insert (mate_notMem_radialTree_neighborFinset h hh u hu_l2),
        neighborFinset_radialTree_leaf 1 (2 * h) (by omega) u hu_leaf, Finset.sum_singleton]
      have hp := leafMateIdx_properties hh hu_l2 u.isLt
      have hmate_ne0 : leafMateIdx h u.val ≠ 0 := by omega
      have hmate_not_lt : ¬ (leafMateIdx h u.val < 1 + 2 * h) := by omega
      have hw_mate : w ⟨leafMateIdx h u.val, hp.2.1⟩ = w₂ := by
        simp [w, hmate_ne0, hmate_not_lt]
      have hpar_pos : 0 < (u.val - 1) / (2 * h) := Nat.div_pos (by omega) (by omega)
      have hpar_ne0 : (u.val - 1) / (2 * h) ≠ 0 := by omega
      have hpar_lt : (u.val - 1) / (2 * h) < 1 + 2 * h := by
        have h1 := parent_lt_prev (r := 1) (k := 2 * h) (by omega) (by omega) u.isLt
        rwa [hS1] at h1
      let par : Fin (radialTreeOrder 2 (2 * h)) :=
        ⟨(u.val - 1) / (2 * h), lt_trans (parent_lt_prev (by omega)
          (lt_of_lt_of_le (radialTreeOrder_pos 1 (2 * h)) hu_leaf) u.isLt)
          (by simp [radialTreeOrder]; nlinarith [radialTreeOrder_pos 1 (2 * h)])⟩
      have hw_par : w par = w₁ := by
        simp [w, par, hpar_ne0, hpar_lt]
      have hwu : w u = w₂ := by simp [w, hu0, hu_l1]
      change w ⟨leafMateIdx h u.val, hp.2.1⟩ + w par ≤ c * w u
      rw [hw_mate, hw_par, hwu]
      linarith

/-- **Concrete Radius-2 Counterexample to Table 1 Conjecture #39 (`M'(98)` on `9,703` vertices)**:
`siblingMatchedRadial 49` is connected with `rad = 2`, `λ₁ ≤ 72 / 5 = 14.4`, and
`R(M'(98)) ≥ 45,619 / 15 ≈ 3041.267 > 2985.984 = (72 / 5)³ ≥ λ₁ ^ (1 + rad)`. -/
theorem table1_conj39_counterexample_rad2 :
    let G := siblingMatchedRadial 49
    2 ≤ radialTreeOrder 2 (2 * 49) ∧
    G.Connected ∧
    rad G = 2 ∧
    (lambda1 G) ^ (1 + rad G) < randic G := by
  intro G
  have h2 : 2 ≤ radialTreeOrder 2 (2 * 49) := two_le_radialTreeOrder (by decide) (by decide)
  have hc : G.Connected := connected_siblingMatchedRadial 49 (by decide)
  have hrad : rad G = 2 := rad_siblingMatchedRadial 49 (by decide)
  refine ⟨h2, hc, hrad, ?_⟩
  have hl1_le : lambda1 G ≤ (72 / 5 : ℝ) :=
    lambda1_siblingMatchedRadial_le_of_quotient 49 (by decide)
      (3283 / 36) (67 / 5) 1 (72 / 5)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hl1_nn : 0 ≤ lambda1 G := le_of_lt (lambda1_pos G h2 hc)
  have hpow_le : (lambda1 G) ^ 3 ≤ (373248 / 125 : ℝ) := by
    calc (lambda1 G) ^ 3 ≤ (72 / 5 : ℝ) ^ 3 := pow_le_pow_left₀ hl1_nn hl1_le 3
      _ = 373248 / 125 := by norm_num
  have hR_ge : (45619 / 15 : ℝ) ≤ randic G := by
    have h := randic_siblingMatchedRadial_ge 49 (by decide)
    -- `Real.sqrt 198 ≤ 15` since `198 ≤ 225 = 15 ^ 2`
    have hsqrt_le : Real.sqrt (2 * (2 * (49 : ℝ) + 1)) ≤ 15 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 15)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hsqrt_pos : 0 < Real.sqrt (2 * (2 * (49 : ℝ) + 1)) :=
      Real.sqrt_pos.mpr (by norm_num)
    have hdiv_ge : ((2 * (49 : ℝ)) ^ 2) / 15 ≤
        ((2 * (49 : ℝ)) ^ 2) / Real.sqrt (2 * (2 * (49 : ℝ) + 1)) :=
      div_le_div_of_nonneg_left (by norm_num) hsqrt_pos hsqrt_le
    linarith
  rw [hrad]
  change (lambda1 G) ^ 3 < randic G
  linarith

/-- **Refutation of Table 1 Conjecture #39 (`arXiv:2611.03879`)**. -/
theorem table1_conj39_refuted :
    ¬ (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      2 ≤ n → G.Connected → randic G ≤ (lambda1 G) ^ (1 + rad G)) := by
  intro hall
  obtain ⟨h2, hc, _, hlt⟩ := table1_conj39_counterexample_rad2
  exact not_le_of_gt hlt (hall (radialTreeOrder 2 (2 * 49)) (siblingMatchedRadial 49) h2 hc)

/-- **Unbounded Violation of Conjecture #39 at Fixed Radius `rad(G) = 2`**. -/
theorem table1_conj39_unbounded_rad_two (M : ℝ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      2 ≤ n ∧ G.Connected ∧ rad G = 2 ∧
      (lambda1 G) ^ (1 + rad G) + M < randic G := by
  -- Choose `h = 2 * m ^ 2` (`k = 4 * m ^ 2`) with `m ≥ 2` large:
  -- Quotient weights `(k / 2, √k, 1) = (2 m^2, 2 m, 1)` give `c = 2 √k + 1 = 4 m + 1 ≤ 5 m`,
  -- so `λ₁³ ≤ 125 m³`, whereas `randic ≥ h² = 4 m⁴`!
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (|M| + 130)
  let m : ℕ := m₀ + 2
  let h : ℕ := 2 * m ^ 2
  have hm_ge2 : 2 ≤ m := by omega
  have hh1 : 1 ≤ h := by
    have hm2_pos : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m (by omega)
    simp only [h]
    omega
  have h2 : 2 ≤ radialTreeOrder 2 (2 * h) := two_le_radialTreeOrder (by decide) (by omega)
  have hc : (siblingMatchedRadial h).Connected := connected_siblingMatchedRadial h hh1
  have hrad : rad (siblingMatchedRadial h) = 2 := rad_siblingMatchedRadial h hh1
  refine ⟨radialTreeOrder 2 (2 * h), siblingMatchedRadial h, inferInstance, h2, hc, hrad, ?_⟩
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
  have hl1_le : lambda1 (siblingMatchedRadial h) ≤ 5 * (m : ℝ) := by
    have hq0 : (2 * (h : ℝ)) * (2 * (m : ℝ)) ≤ (4 * (m : ℝ) + 1) * (2 * (m : ℝ) ^ 2) := by
      have hid : (4 * (m : ℝ) + 1) * (2 * (m : ℝ) ^ 2) - (2 * (h : ℝ)) * (2 * (m : ℝ)) =
          2 * (m : ℝ) ^ 2 := by simp only [h]; push_cast; ring
      have hnn : 0 ≤ 2 * (m : ℝ) ^ 2 := by positivity
      linarith
    have hq1 : 2 * (m : ℝ) ^ 2 + (2 * (h : ℝ)) * 1 ≤ (4 * (m : ℝ) + 1) * (2 * (m : ℝ)) := by
      have hid : (4 * (m : ℝ) + 1) * (2 * (m : ℝ)) - (2 * (m : ℝ) ^ 2 + (2 * (h : ℝ)) * 1) =
          2 * (m : ℝ) ^ 2 + 2 * (m : ℝ) := by simp only [h]; push_cast; ring
      have hnn : 0 ≤ 2 * (m : ℝ) ^ 2 + 2 * (m : ℝ) := by positivity
      linarith
    have hq2 : 2 * (m : ℝ) + 1 ≤ (4 * (m : ℝ) + 1) * 1 := by linarith
    have hq := lambda1_siblingMatchedRadial_le_of_quotient h hh1
      (2 * (m : ℝ) ^ 2) (2 * (m : ℝ)) 1 (4 * (m : ℝ) + 1)
      (by positivity) (by positivity) (by positivity) hq0 hq1 hq2
    exact hq.trans (by linarith)
  have hl1_nn : 0 ≤ lambda1 (siblingMatchedRadial h) :=
    le_of_lt (lambda1_pos (siblingMatchedRadial h) h2 hc)
  have hpow_le : (lambda1 (siblingMatchedRadial h)) ^ 3 ≤ 125 * (m : ℝ) ^ 3 := by
    calc (lambda1 (siblingMatchedRadial h)) ^ 3
        ≤ (5 * (m : ℝ)) ^ 3 := pow_le_pow_left₀ hl1_nn hl1_le 3
      _ = 125 * (m : ℝ) ^ 3 := by ring
  have hR_ge : 4 * (m : ℝ) ^ 4 ≤ randic (siblingMatchedRadial h) := by
    have hge := randic_siblingMatchedRadial_ge h hh1
    have hpos_term : 0 ≤ ((2 * (h : ℝ)) ^ 2) / Real.sqrt (2 * (2 * (h : ℝ) + 1)) := by positivity
    have hh_sq : (h : ℝ) ^ 2 = 4 * (m : ℝ) ^ 4 := by simp only [h]; push_cast; ring
    exact (by linarith : 4 * (m : ℝ) ^ 4 ≤
      (h : ℝ) ^ 2 + ((2 * (h : ℝ)) ^ 2) / Real.sqrt (2 * (2 * (h : ℝ) + 1))).trans hge
  have hm_gt : |M| + 130 < (m : ℝ) := by
    have : (m₀ : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : m₀ < m)
    linarith
  have hM_le : M ≤ |M| := le_abs_self M
  have hM_nn : 0 ≤ |M| := abs_nonneg M
  have hm3_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ 3 := one_le_pow₀ (by linarith)
  have hnum_lt : 125 * (m : ℝ) ^ 3 + M < 4 * (m : ℝ) ^ 4 := by
    have hid : 4 * (m : ℝ) ^ 4 - 125 * (m : ℝ) ^ 3 - (4 * (m : ℝ) - 125) =
        (4 * (m : ℝ) - 125) * ((m : ℝ) ^ 3 - 1) := by ring
    have hprod_nn : 0 ≤ (4 * (m : ℝ) - 125) * ((m : ℝ) ^ 3 - 1) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  rw [hrad]
  change (lambda1 (siblingMatchedRadial h)) ^ 3 + M < randic (siblingMatchedRadial h)
  exact lt_of_le_of_lt (add_le_add hpow_le le_rfl) (lt_of_lt_of_le hnum_lt hR_ge)

/-- **Uniform Large-Branching Divergence of Conjecture #39 at Fixed Radius `rad(G) = 2`**:
As `h → ∞`, `R(M'(2h)) - λ₁(M'(2h)) ^ (1 + rad(M'(2h))) → +∞` across ALL `h ≥ H`. -/
theorem table1_conj39_tendsto_atTop_rad_two (M : ℝ) :
    ∃ H : ℕ, 1 ≤ H ∧ ∀ h ≥ H,
      randic (siblingMatchedRadial h) -
        (lambda1 (siblingMatchedRadial h)) ^ (1 + rad (siblingMatchedRadial h)) > M := by
  let B : ℝ := |M| + 130
  have hB_pos : 0 < B := by positivity
  obtain ⟨H₀, hH₀⟩ := exists_nat_gt (B ^ 2)
  refine ⟨H₀ + 1, by omega, fun h hh => ?_⟩
  have hh1 : 1 ≤ h := by omega
  have h2 : 2 ≤ radialTreeOrder 2 (2 * h) := two_le_radialTreeOrder (by decide) (by omega)
  have hc : (siblingMatchedRadial h).Connected := connected_siblingMatchedRadial h hh1
  have hrad : rad (siblingMatchedRadial h) = 2 := rad_siblingMatchedRadial h hh1
  let u : ℝ := Real.sqrt (h : ℝ)
  let s : ℝ := Real.sqrt (2 * (h : ℝ))
  have hh_pos : 0 < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hh_pos
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hu_sq : u ^ 2 = (h : ℝ) := Real.sq_sqrt (le_of_lt hh_pos)
  have hs_sq : s ^ 2 = 2 * (h : ℝ) := Real.sq_sqrt (by linarith)
  have hu_ge1 : (1 : ℝ) ≤ u := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hh1)
  have hu_gt_B : B < u := by
    have hh_gt : B ^ 2 < (h : ℝ) := by
      have : (H₀ : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : H₀ < h)
      linarith
    rw [← hu_sq] at hh_gt
    nlinarith [le_of_lt hu_pos]
  have hs_le_2u : s ≤ 2 * u := by
    have hsq_le : 2 * (h : ℝ) ≤ (2 * u) ^ 2 := by nlinarith [hu_sq]
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * u)]
    exact Real.sqrt_le_sqrt hsq_le
  have hl1_le : lambda1 (siblingMatchedRadial h) ≤ 5 * u := by
    have hq0 : (2 * (h : ℝ)) * s ≤ (2 * s + 1) * (2 * (h : ℝ)) := by
      nlinarith [le_of_lt hs_pos]
    have hq1 : 2 * (h : ℝ) + (2 * (h : ℝ)) * 1 ≤ (2 * s + 1) * s := by
      nlinarith [hs_sq, le_of_lt hs_pos]
    have hq2 : s + 1 ≤ (2 * s + 1) * 1 := by linarith
    have hq := lambda1_siblingMatchedRadial_le_of_quotient h hh1
      (2 * (h : ℝ)) s 1 (2 * s + 1)
      (by linarith) hs_pos (by norm_num) hq0 hq1 hq2
    exact hq.trans (by linarith)
  have hl1_nn : 0 ≤ lambda1 (siblingMatchedRadial h) :=
    le_of_lt (lambda1_pos (siblingMatchedRadial h) h2 hc)
  have hpow_le : (lambda1 (siblingMatchedRadial h)) ^ 3 ≤ 125 * u ^ 3 := by
    calc (lambda1 (siblingMatchedRadial h)) ^ 3
        ≤ (5 * u) ^ 3 := pow_le_pow_left₀ hl1_nn hl1_le 3
      _ = 125 * u ^ 3 := by ring
  have hR_ge : u ^ 4 ≤ randic (siblingMatchedRadial h) := by
    have hge := randic_siblingMatchedRadial_ge h hh1
    have hpos_term : 0 ≤ ((2 * (h : ℝ)) ^ 2) / Real.sqrt (2 * (2 * (h : ℝ) + 1)) := by positivity
    have hh_sq : (h : ℝ) ^ 2 = u ^ 4 := by rw [← hu_sq]; ring
    linarith
  have hu3_ge1 : (1 : ℝ) ≤ u ^ 3 := one_le_pow₀ hu_ge1
  have hM_le : M ≤ |M| := le_abs_self M
  have hM_nn : 0 ≤ |M| := abs_nonneg M
  rw [hrad]
  dsimp [B] at hu_gt_B
  change randic (siblingMatchedRadial h) - (lambda1 (siblingMatchedRadial h)) ^ 3 > M
  have hdiff : 125 * u ^ 3 + M < u ^ 4 := by
    have hid : u ^ 4 - 125 * u ^ 3 - (u - 125) = (u - 125) * (u ^ 3 - 1) := by ring
    have hprod_nn : 0 ≤ (u - 125) * (u ^ 3 - 1) := mul_nonneg (by linarith) (by linarith)
    linarith
  linarith

end SiblingMatchedRadial

end SpectralRandic
