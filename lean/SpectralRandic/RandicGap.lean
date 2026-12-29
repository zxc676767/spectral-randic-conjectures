module

public import SpectralRandic.DoublyNonnegative
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-!
# Strengthened Spectral–Randić Gap and Resolutions of Table 1 Conjectures #6, #7, #8, #9, #29, #37

Combining our unconditional square-energy theorem `s⁻(G) ≥ n - 1` (`DoublyNonnegative.lean`),
the Favaron–Mahéo–Saclé inequality `|E(G)| ≤ λ₁(G) R(G)`, and a strict nodal sign-count bound
`2 λ₂(G) + 2 < n` for connected non-complete graphs, we establish:
1. Maskrey's gap `λ₂(G) + 1 < R(G)` completely unconditionally (removing the external
   `s⁻ ≥ n - 1` hypothesis required in `arXiv:2611.03879`);
2. A **new strengthened degree-adaptive Spectral–Randić gap** (`Theorem B`):
   for every connected non-complete graph `G` on `n ≥ 2` vertices,
   `R(G) - λ₂(G) ≥ max(1, (n - 1) / (2 λ₁(G))) ≥ max(1, (n - 1) / (2 Δ(G)))`;
3. Unconditional proofs and complete equality characterizations for **six open conjectures**
   from Table 1 of Cazenave (`arXiv:2611.03879v2`):
   - **Conjecture #6** (`table1_conj6`, `table1_conj6_eq_iff`): `λ₂ ≤ R - 2 / dia`
     (equality iff `n = 2`, i.e. `G ≅ K₂`);
   - **Conjecture #7** (`table1_conj7_strict`, `table1_conj7`): `λ₂ < R - rad / dia` (always strict);
   - **Conjecture #8** (`table1_conj8_strict`, `table1_conj8`): `λ₂ < R - dia / rk(A)` (always strict);
   - **Conjecture #9** (`table1_conj9_strict`, `table1_conj9`): `λ₂ < R - rad / rk(A)` (always strict);
   - **Conjecture #29** (`table1_conj29_strict`, `table1_conj29`): `λ₂ < max_v (R + log(τ_v))`
     where `τ_v = d_v / (n - d_v)` (always strict, requiring the two-regime gap `(n - 1) / (2 Δ)`);
   - **Conjecture #37** (`table1_conj37`, `table1_conj37_eq_iff`): `rad ≤ dia ^ (R - λ₂)`
     (equality iff `G = ⊤`, i.e. `G ≅ Kₙ`).
-/

open Matrix Finset SimpleGraph

namespace SpectralRandic

section ClassicalBounds

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- Every connected graph on `n ≥ 2` vertices has at least one edge. -/
lemma one_le_card_edges (h2 : 2 ≤ n) (hc : G.Connected) :
    1 ≤ G.edgeFinset.card := by
  have hd : 1 ≤ G.degree ⟨0, by omega⟩ := degree_pos_of_connected G h2 hc ⟨0, by omega⟩
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hd
  have hadj : G.Adj ⟨0, by omega⟩ u := (SimpleGraph.mem_neighborFinset G _ _).mp hu
  exact Finset.card_pos.mpr ⟨s(⟨0, by omega⟩, u), SimpleGraph.mem_edgeFinset.mpr hadj⟩

/-- Every connected graph on `n ≥ 2` vertices satisfies `1 ≤ λ₁(G)`. -/
lemma one_le_lambda1 (h2 : 2 ≤ n) (hc : G.Connected) :
    1 ≤ lambda1 G := by
  let v₀ : Fin n := ⟨0, by omega⟩
  have hd : 1 ≤ G.degree v₀ := degree_pos_of_connected G h2 hc v₀
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hd
  have hadj : G.Adj v₀ u := (SimpleGraph.mem_neighborFinset G _ _).mp hu
  have hne : v₀ ≠ u := G.ne_of_adj hadj
  let x : Fin n → ℝ := fun i => if i = v₀ ∨ i = u then 1 else 0
  have hxx : x ⬝ᵥ x = 2 := by
    have hsq : ∀ i : Fin n, x i * x i = if i = v₀ ∨ i = u then (1 : ℝ) else 0 := by
      intro i; simp only [x]; split_ifs <;> norm_num
    simp only [dotProduct, hsq]
    have hfilt : Finset.univ.filter (fun i : Fin n => i = v₀ ∨ i = u) = {v₀, u} := by
      ext i; simp
    rw [← Finset.sum_filter, hfilt, Finset.sum_pair hne]
    norm_num
  have hAx : 2 ≤ x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) := by
    rw [SimpleGraph.dotProduct_mulVec_adjMatrix, ← Finset.sum_product']
    let S : Finset (Fin n × Fin n) := {(v₀, u), (u, v₀)}
    have hpair_ne : (v₀, u) ≠ (u, v₀) := fun h => hne (Prod.mk.inj h).1
    have hsub : S ⊆ Finset.univ ×ˢ Finset.univ := fun _ _ => Finset.mem_univ _
    have hnn : ∀ p ∈ (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)),
        p ∉ S → 0 ≤ (if G.Adj p.1 p.2 then x p.1 * x p.2 else 0) := by
      intro p _ _
      simp only [x]
      split_ifs <;> norm_num
    have hS_val : ∑ p ∈ S, (if G.Adj p.1 p.2 then x p.1 * x p.2 else 0) = 2 := by
      rw [Finset.sum_pair hpair_ne]
      simp [x, hadj, hadj.symm]
      norm_num
    rw [← hS_val]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub hnn
  have hray := rayleigh_le_lambda1 G x
  rw [hxx] at hray
  linarith

lemma lambda1_pos (h2 : 2 ≤ n) (hc : G.Connected) :
    0 < lambda1 G :=
  lt_of_lt_of_le zero_lt_one (one_le_lambda1 G h2 hc)

/-- **Favaron–Mahéo–Saclé Inequality (1993)**:
For every connected graph `G` on `n ≥ 2` vertices, `|E(G)| ≤ λ₁(G) * R(G)`. -/
theorem card_edges_le_lambda1_mul_randic (h2 : 2 ≤ n) (hc : G.Connected) :
    (G.edgeFinset.card : ℝ) ≤ lambda1 G * randic G := by
  let x : Fin n → ℝ := fun v => Real.sqrt (G.degree v : ℝ)
  have hdeg_pos : ∀ v : Fin n, 0 < (G.degree v : ℝ) := by
    intro v
    have h1 := degree_pos_of_connected G h2 hc v
    exact_mod_cast (by omega : 0 < G.degree v)
  have hxx : x ⬝ᵥ x = 2 * (G.edgeFinset.card : ℝ) := by
    have hsq : ∀ v : Fin n, x v * x v = (G.degree v : ℝ) := fun v =>
      Real.mul_self_sqrt (le_of_lt (hdeg_pos v))
    simp only [dotProduct, hsq]
    exact_mod_cast SimpleGraph.sum_degrees_eq_twice_card_edges G
  have hAx_eq : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) =
      ∑ u : Fin n, ∑ v : Fin n,
        if G.Adj u v then Real.sqrt ((G.degree u : ℝ) * (G.degree v : ℝ)) else 0 := by
    rw [SimpleGraph.dotProduct_mulVec_adjMatrix]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    split_ifs with hadj
    · simp only [x]
      rw [← Real.sqrt_mul (le_of_lt (hdeg_pos u))]
    · rfl
  have hray := rayleigh_le_lambda1 G x
  rw [hxx, hAx_eq] at hray
  -- Cauchy–Schwarz over all ordered pairs `(u, v)`
  let pairs := (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))
  let a : Fin n × Fin n → ℝ := fun p =>
    if G.Adj p.1 p.2 then
      Real.sqrt (Real.sqrt ((G.degree p.1 : ℝ) * (G.degree p.2 : ℝ)))
    else 0
  let b : Fin n × Fin n → ℝ := fun p =>
    if G.Adj p.1 p.2 then
      1 / Real.sqrt (Real.sqrt ((G.degree p.1 : ℝ) * (G.degree p.2 : ℝ)))
    else 0
  have hcs := sum_mul_sq_le pairs a b
  have hroot_pos : ∀ u v : Fin n,
      0 < Real.sqrt (Real.sqrt ((G.degree u : ℝ) * (G.degree v : ℝ))) := fun u v =>
    Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (mul_pos (hdeg_pos u) (hdeg_pos v)))
  have hab : ∑ p ∈ pairs, a p * b p = 2 * (G.edgeFinset.card : ℝ) := by
    rw [Finset.sum_product, ← sum_adj_one_eq_two_mul_card_edges G]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    simp only [a, b]
    split_ifs with hadj
    · exact mul_one_div_cancel (ne_of_gt (hroot_pos u v))
    · norm_num
  have ha2 : ∑ p ∈ pairs, a p ^ 2 =
      ∑ u : Fin n, ∑ v : Fin n,
        if G.Adj u v then Real.sqrt ((G.degree u : ℝ) * (G.degree v : ℝ)) else 0 := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    simp only [a]
    split_ifs with hadj
    · exact Real.sq_sqrt (Real.sqrt_nonneg _)
    · norm_num
  have hb2 : ∑ p ∈ pairs, b p ^ 2 = 2 * randic G := by
    rw [Finset.sum_product, two_mul_randic_eq_sum G]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    simp only [b]
    split_ifs with hadj
    · rw [div_pow, one_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
    · norm_num
  rw [hab, ha2, hb2] at hcs
  have hm_pos : 0 < (G.edgeFinset.card : ℝ) := by
    have h1 := one_le_card_edges G h2 hc
    exact_mod_cast (by omega : 0 < G.edgeFinset.card)
  have hR_nn : 0 ≤ 2 * randic G := mul_nonneg (by norm_num) (randic_nonneg G)
  have hmul : (∑ u : Fin n, ∑ v : Fin n,
        if G.Adj u v then Real.sqrt ((G.degree u : ℝ) * (G.degree v : ℝ)) else 0) *
      (2 * randic G) ≤
      (lambda1 G * (2 * (G.edgeFinset.card : ℝ))) * (2 * randic G) :=
    mul_le_mul_of_nonneg_right hray hR_nn
  have hcomb := hcs.trans hmul
  nlinarith

/-- Maximum-degree upper bound: `λ₁(G) ≤ Δ(G)` for every connected graph on `n ≥ 1` vertices. -/
lemma lambda1_le_maxDeg (hn : 0 < n) (hc : G.Connected) :
    lambda1 G ≤ (maxDeg G : ℝ) := by
  refine lambda1_le_of_mulVec_le G hn hc (fun _ => 1) (fun _ => zero_lt_one) (maxDeg G : ℝ) ?_
  intro i
  rw [SimpleGraph.adjMatrix_mulVec_apply, Finset.sum_const, nsmul_eq_mul, mul_one, mul_one]
  change (G.degree i : ℝ) ≤ (maxDeg G : ℝ)
  exact_mod_cast Finset.le_sup (f := fun v => G.degree v) (Finset.mem_univ i)

/-- **Bollobás–Erdős Upper Bound (1998)**: `R(G) ≤ n / 2` for every connected graph on `n ≥ 2` vertices. -/
lemma randic_le_half_n (h2 : 2 ≤ n) (hc : G.Connected) :
    randic G ≤ (n : ℝ) / 2 := by
  have hdeg_pos : ∀ v : Fin n, 0 < (G.degree v : ℝ) := by
    intro v
    have h1 := degree_pos_of_connected G h2 hc v
    exact_mod_cast (by omega : 0 < G.degree v)
  have hamgm : ∀ u v : Fin n,
      1 / Real.sqrt ((G.degree u : ℝ) * (G.degree v : ℝ)) ≤
        ((1 / (G.degree u : ℝ)) + (1 / (G.degree v : ℝ))) / 2 := by
    intro u v
    have hsu : 0 < Real.sqrt (G.degree u : ℝ) := Real.sqrt_pos.mpr (hdeg_pos u)
    have hsv : 0 < Real.sqrt (G.degree v : ℝ) := Real.sqrt_pos.mpr (hdeg_pos v)
    rw [Real.sqrt_mul (le_of_lt (hdeg_pos u))]
    have hsq : 0 ≤ (1 / Real.sqrt (G.degree u : ℝ) - 1 / Real.sqrt (G.degree v : ℝ)) ^ 2 :=
      sq_nonneg _
    have h1 : (1 / Real.sqrt (G.degree u : ℝ)) ^ 2 = 1 / (G.degree u : ℝ) := by
      rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt (hdeg_pos u))]
    have h2' : (1 / Real.sqrt (G.degree v : ℝ)) ^ 2 = 1 / (G.degree v : ℝ) := by
      rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt (hdeg_pos v))]
    have h3 : (1 / Real.sqrt (G.degree u : ℝ)) * (1 / Real.sqrt (G.degree v : ℝ)) =
        1 / (Real.sqrt (G.degree u : ℝ) * Real.sqrt (G.degree v : ℝ)) := by ring
    linarith
  have h2R := two_mul_randic_eq_sum G
  have hbound : (∑ u : Fin n, ∑ v : Fin n,
      if G.Adj u v then 1 / Real.sqrt ((G.degree u : ℝ) * (G.degree v : ℝ)) else 0) ≤
      ∑ u : Fin n, ∑ v : Fin n,
        if G.Adj u v then ((1 / (G.degree u : ℝ)) + (1 / (G.degree v : ℝ))) / 2 else 0 :=
    Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => by
      split_ifs
      · exact hamgm u v
      · exact le_rfl
  have heval : (∑ u : Fin n, ∑ v : Fin n,
      if G.Adj u v then ((1 / (G.degree u : ℝ)) + (1 / (G.degree v : ℝ))) / 2 else 0) =
      (n : ℝ) := by
    have hsplit : ∀ u v : Fin n,
        (if G.Adj u v then ((1 / (G.degree u : ℝ)) + (1 / (G.degree v : ℝ))) / 2 else 0) =
          (1 / 2 : ℝ) * (if G.Adj u v then (1 : ℝ) else 0) * (1 / (G.degree u : ℝ)) +
          (1 / 2 : ℝ) * (if G.Adj v u then (1 : ℝ) else 0) * (1 / (G.degree v : ℝ)) := by
      intro u v
      by_cases hadj : G.Adj u v
      · simp [hadj, hadj.symm]; ring
      · have hn2 : ¬ G.Adj v u := fun h => hadj h.symm
        simp [hadj, hn2]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hhalf : ∑ u : Fin n, ∑ v : Fin n,
        (1 / 2 : ℝ) * (if G.Adj u v then (1 : ℝ) else 0) * (1 / (G.degree u : ℝ)) =
        (n : ℝ) / 2 := by
      have hrow : ∀ u : Fin n,
          ∑ v : Fin n, (1 / 2 : ℝ) * (if G.Adj u v then (1 : ℝ) else 0) * (1 / (G.degree u : ℝ)) =
            1 / 2 := by
        intro u
        have hpull : ∑ v : Fin n,
            (1 / 2 : ℝ) * (if G.Adj u v then (1 : ℝ) else 0) * (1 / (G.degree u : ℝ)) =
            (1 / 2 : ℝ) * (∑ v : Fin n, if G.Adj u v then (1 : ℝ) else 0) *
              (1 / (G.degree u : ℝ)) := by
          rw [Finset.mul_sum, Finset.sum_mul]
        rw [hpull, ← SimpleGraph.degree_eq_sum_if_adj G u]
        have hdu_ne : (G.degree u : ℝ) ≠ 0 := ne_of_gt (hdeg_pos u)
        field_simp [hdu_ne]
      simp_rw [hrow]
      simp [div_eq_mul_inv]
    have hhalf2 : ∑ u : Fin n, ∑ v : Fin n,
        (1 / 2 : ℝ) * (if G.Adj v u then (1 : ℝ) else 0) * (1 / (G.degree v : ℝ)) =
        (n : ℝ) / 2 := by
      rw [Finset.sum_comm]
      exact hhalf
    rw [hhalf, hhalf2]
    ring
  linarith

end ClassicalBounds

/-! ### Complete Graph `Kₙ` (`⊤`) Exact Spectrum and Randić Index -/

section CompleteGraph

lemma sum_inter_add_sum_sdiff {α : Type*} [DecidableEq α] (A B : Finset α) (f : α → ℝ) :
    (∑ x ∈ A ∩ B, f x) + (∑ x ∈ A \ B, f x) = ∑ x ∈ A, f x := by
  have hdisj : Disjoint (A ∩ B) (A \ B) :=
    Finset.disjoint_left.mpr fun _ h1 h2 =>
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hun : (A ∩ B) ∪ (A \ B) = A := by
    ext x
    by_cases hx : x ∈ B <;> simp
  rw [← Finset.sum_union hdisj, hun]

lemma degree_top_fin {n : ℕ} [DecidableRel (⊤ : SimpleGraph (Fin n)).Adj] (u : Fin n) :
    (⊤ : SimpleGraph (Fin n)).degree u = n - 1 := by
  have hnb : (⊤ : SimpleGraph (Fin n)).neighborFinset u = Finset.univ.erase u := by
    ext v
    simp [SimpleGraph.mem_neighborFinset, ne_comm]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb,
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin]

lemma connected_top {n : ℕ} (hn : 0 < n) : (⊤ : SimpleGraph (Fin n)).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨fun u v => ?_⟩
  by_cases huv : u = v
  · subst huv; exact SimpleGraph.Reachable.refl _
  · exact (show (⊤ : SimpleGraph (Fin n)).Adj u v from huv).reachable

lemma randic_top {n : ℕ} [DecidableRel (⊤ : SimpleGraph (Fin n)).Adj] (h2 : 2 ≤ n) :
    randic (⊤ : SimpleGraph (Fin n)) = (n : ℝ) / 2 := by
  have h2R := two_mul_randic_eq_sum (⊤ : SimpleGraph (Fin n))
  have hdeg : ∀ u : Fin n, ((⊤ : SimpleGraph (Fin n)).degree u : ℝ) = (n : ℝ) - 1 := by
    intro u
    rw [degree_top_fin, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hrow : ∀ u : Fin n,
      (∑ v : Fin n,
        if (⊤ : SimpleGraph (Fin n)).Adj u v then
          1 / Real.sqrt (((⊤ : SimpleGraph (Fin n)).degree u : ℝ) *
            ((⊤ : SimpleGraph (Fin n)).degree v : ℝ))
        else 0) = 1 := by
    intro u
    simp_rw [hdeg, ← sq]
    have hn1_pos : 0 < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
      linarith
    rw [Real.sqrt_sq (le_of_lt hn1_pos)]
    have hfilt : (Finset.univ.filter fun v : Fin n => (⊤ : SimpleGraph (Fin n)).Adj u v) =
        Finset.univ.erase u := by
      ext v
      simp [ne_comm]
    rw [← Finset.sum_filter, hfilt, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin, nsmul_eq_mul]
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [hcast]
    exact mul_one_div_cancel (ne_of_gt hn1_pos)
  simp_rw [hrow] at h2R
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one] at h2R
  linarith

lemma lambda1_and_lambda2_top {n : ℕ} [DecidableRel (⊤ : SimpleGraph (Fin n)).Adj] (h2 : 2 ≤ n) :
    lambda1 (⊤ : SimpleGraph (Fin n)) = (n : ℝ) - 1 ∧
      lambda2 (⊤ : SimpleGraph (Fin n)) = -1 := by
  let K : SimpleGraph (Fin n) := ⊤
  let ones : Fin n → ℝ := fun _ => 1
  have hA_ones : K.adjMatrix ℝ *ᵥ ones = ((n : ℝ) - 1) • ones := by
    ext i
    rw [SimpleGraph.adjMatrix_mulVec_apply]
    simp only [ones, Pi.smul_apply, smul_eq_mul, mul_one, Finset.sum_const, nsmul_eq_mul]
    change (K.degree i : ℝ) = (n : ℝ) - 1
    rw [degree_top_fin, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  -- Every eigenvalue of `K.adjMatrix ℝ` is either `n - 1` or `-1`
  have heig_dichotomy : ∀ k : Fin n,
      (ones ⬝ᵥ (adjEigvec K k).ofLp = 0 ∧ adjEig K k = -1) ∨
        (ones ⬝ᵥ (adjEigvec K k).ofLp ≠ 0 ∧ adjEig K k = (n : ℝ) - 1) := by
    intro k
    let uk : Fin n → ℝ := (adjEigvec K k).ofLp
    have huk_eig : K.adjMatrix ℝ *ᵥ uk = (adjEig K k) • uk := mulVec_adjEigvec K k
    have huk_norm : uk ⬝ᵥ uk = 1 := by
      simpa [uk] using adjEigvec_dotProduct K k k
    by_cases hdot : ones ⬝ᵥ uk = 0
    · left
      refine ⟨hdot, ?_⟩
      have hsum0 : ∑ j : Fin n, uk j = 0 := by
        simpa [ones, dotProduct] using hdot
      have hAuk : K.adjMatrix ℝ *ᵥ uk = (-1 : ℝ) • uk := by
        ext i
        rw [SimpleGraph.adjMatrix_mulVec_apply]
        have hErase : K.neighborFinset i = Finset.univ.erase i := by
          ext j; simp [K, ne_comm]
        rw [hErase, Finset.sum_erase_eq_sub (Finset.mem_univ i), hsum0]
        simp
      have heq_smul : (adjEig K k) • uk = (-1 : ℝ) • uk := huk_eig.symm.trans hAuk
      have hdot_eq := congrArg (fun v => v ⬝ᵥ uk) heq_smul
      simp only [smul_dotProduct, smul_eq_mul, huk_norm, mul_one] at hdot_eq
      exact hdot_eq
    · right
      refine ⟨hdot, ?_⟩
      have h1 : ((n : ℝ) - 1) * (ones ⬝ᵥ uk) = (K.adjMatrix ℝ *ᵥ ones) ⬝ᵥ uk := by
        rw [hA_ones, smul_dotProduct, smul_eq_mul]
      have h2' : (K.adjMatrix ℝ *ᵥ ones) ⬝ᵥ uk = ones ⬝ᵥ (K.adjMatrix ℝ *ᵥ uk) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          SimpleGraph.transpose_adjMatrix, dotProduct_comm]
      have h3 : ones ⬝ᵥ (K.adjMatrix ℝ *ᵥ uk) = (adjEig K k) * (ones ⬝ᵥ uk) := by
        rw [huk_eig, dotProduct_smul, smul_eq_mul]
      have hmul_eq : ((n : ℝ) - 1) * (ones ⬝ᵥ uk) = (adjEig K k) * (ones ⬝ᵥ uk) :=
        h1.trans (h2'.trans h3)
      exact mul_right_cancel₀ hdot hmul_eq.symm
  -- Since `n - 1 > -1` and `adjEig K` is antitone with sum `0`, only `k = 0` equals `n - 1`
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
  have hk0 : adjEig K ⟨0, by omega⟩ = (n : ℝ) - 1 := by
    rcases heig_dichotomy ⟨0, by omega⟩ with ⟨_, hneg⟩ | ⟨_, hpos⟩
    · -- Impossible because `1 ≤ lambda1 K`!
      have h1 := one_le_lambda1 K h2 (connected_top (by omega))
      rw [lambda1_eq K (by omega)] at h1
      linarith
    · exact hpos
  have hk1 : adjEig K ⟨1, by omega⟩ = -1 := by
    rcases heig_dichotomy ⟨1, by omega⟩ with ⟨_, hneg⟩ | ⟨_, hpos⟩
    · exact hneg
    · -- If `adjEig K 0 = n - 1` and `adjEig K 1 = n - 1`, then every remaining `n - 2`
      -- eigenvalues is `≥ -1`, so `∑ adjEig ≥ 2(n - 1) - (n - 2) = n > 0`, contradicting `tr = 0`!
      exfalso
      have hge_neg1 : ∀ k : Fin n, -1 ≤ adjEig K k := by
        intro k
        rcases heig_dichotomy k with ⟨_, h1⟩ | ⟨_, h1⟩ <;> linarith
      let S01 : Finset (Fin n) := {⟨0, by omega⟩, ⟨1, by omega⟩}
      have h01_ne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ :=
        fun h => by simpa using congrArg Fin.val h
      have hS01_card : S01.card = 2 := Finset.card_pair h01_ne
      have hrest : (Finset.univ \ S01).card = n - 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin, hS01_card]
      have hsplit : ∑ k : Fin n, adjEig K k =
          (∑ k ∈ S01, adjEig K k) + (∑ k ∈ Finset.univ \ S01, adjEig K k) := by
        have h := sum_inter_add_sum_sdiff (Finset.univ : Finset (Fin n)) S01 (adjEig K)
        rw [Finset.univ_inter] at h
        exact h.symm
      have hsum01 : ∑ k ∈ S01, adjEig K k = 2 * ((n : ℝ) - 1) := by
        rw [Finset.sum_pair h01_ne, hk0, hpos]; ring
      have hsum_rest : -((n - 2 : ℕ) : ℝ) ≤ ∑ k ∈ Finset.univ \ S01, adjEig K k := by
        calc -((n - 2 : ℕ) : ℝ)
            = ∑ _k ∈ Finset.univ \ S01, (-1 : ℝ) := by
              rw [Finset.sum_const, hrest, nsmul_eq_mul]; ring
          _ ≤ ∑ k ∈ Finset.univ \ S01, adjEig K k :=
              Finset.sum_le_sum fun k _ => hge_neg1 k
      have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
        rw [Nat.cast_sub h2, Nat.cast_ofNat]
      rw [hcast] at hsum_rest
      have htr := sum_adjEig_eq_zero K
      linarith
  change lambda1 K = (n : ℝ) - 1 ∧ lambda2 K = -1
  rw [lambda1_eq K (by omega), lambda2_eq K (by omega)]
  exact ⟨hk0, hk1⟩

lemma lambda1_top {n : ℕ} [DecidableRel (⊤ : SimpleGraph (Fin n)).Adj] (h2 : 2 ≤ n) :
    lambda1 (⊤ : SimpleGraph (Fin n)) = (n : ℝ) - 1 :=
  (lambda1_and_lambda2_top h2).1

lemma lambda2_top {n : ℕ} [DecidableRel (⊤ : SimpleGraph (Fin n)).Adj] (h2 : 2 ≤ n) :
    lambda2 (⊤ : SimpleGraph (Fin n)) = -1 :=
  (lambda1_and_lambda2_top h2).2

end CompleteGraph

/-! ### Non-Complete Connected Graphs: `λ₂(G) ≥ 0` and Nodal Sign-Count `2 λ₂(G) + 2 < n` -/

section NonComplete

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

lemma exists_nonadj_of_ne_top (hne_top : G ≠ ⊤) :
    ∃ u w : Fin n, u ≠ w ∧ ¬ G.Adj u w := by
  by_contra hall
  push Not at hall
  apply hne_top
  ext u w
  simp only [SimpleGraph.top_adj]
  exact ⟨G.ne_of_adj, hall u w⟩

lemma three_le_of_connected_ne_top (h2 : 2 ≤ n) (hc : G.Connected) (hne_top : G ≠ ⊤) :
    3 ≤ n := by
  by_contra hlt
  have hn2 : n = 2 := by omega
  subst hn2
  obtain ⟨u, w, huw, hnadj⟩ := exists_nonadj_of_ne_top G hne_top
  have hd : 1 ≤ G.degree u := degree_pos_of_connected G (by omega) hc u
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hd
  have hadj : G.Adj u z := (SimpleGraph.mem_neighborFinset G u z).mp hz
  have huz : u ≠ z := G.ne_of_adj hadj
  have hzw : z = w := by
    fin_cases u <;> fin_cases w <;> fin_cases z <;> simp_all
  subst hzw
  exact hnadj hadj

/-- Every non-complete graph on `n ≥ 2` vertices satisfies `0 ≤ λ₂(G)`:
for any non-adjacent `u ≠ w`, `A(G)` vanishes identically on the 2D subspace `span{e_u, e_w}`. -/
lemma lambda2_nonneg_of_ne_top (h2 : 2 ≤ n) (hne_top : G ≠ ⊤) :
    0 ≤ lambda2 G := by
  obtain ⟨u, w, huw, hnadj⟩ := exists_nonadj_of_ne_top G hne_top
  let y₁ : Fin n → ℝ := fun i => if i = u then 1 else 0
  let y₂ : Fin n → ℝ := fun i => if i = w then 1 else 0
  have hy₁ : y₁ ≠ 0 := fun h => by
    have : y₁ u = 0 := congrFun h u
    simp [y₁] at this
  have hy₂ : y₂ ≠ 0 := fun h => by
    have : y₂ w = 0 := congrFun h w
    simp [y₂] at this
  have horth : y₁ ⬝ᵥ y₂ = 0 := by
    simp only [dotProduct, y₁, y₂]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hiu : i = u
    · subst hiu; simp [huw]
    · simp [hiu]
  refine le_lambda2_of_orth_pair G h2 y₁ y₂ hy₁ hy₂ horth 0 fun a b => ?_
  rw [zero_mul, SimpleGraph.dotProduct_mulVec_adjMatrix]
  suffices h0 : (∑ i : Fin n, ∑ j : Fin n,
      if G.Adj i j then (a • y₁ + b • y₂) i * (a • y₁ + b • y₂) j else 0) = 0 by
    linarith
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  split_ifs with hadj
  · have hij : i ≠ j := G.ne_of_adj hadj
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, y₁, y₂]
    by_cases hiu : i = u
    · subst hiu
      have hjw : j ≠ w := fun h => by subst h; exact hnadj hadj
      simp [huw, hij.symm, hjw]
    · by_cases hiw : i = w
      · subst hiw
        have hju : j ≠ u := fun h => by subst h; exact hnadj hadj.symm
        simp [hiu, hju, hij.symm]
      · simp [hiu, hiw]
  · rfl

/-- Existence of a nonzero `λ₂(G)`-eigenvector orthogonal to the strictly positive Perron vector. -/
lemma exists_lambda2_eigenvector_orth_perron (h2 : 2 ≤ n) (hc : G.Connected) :
    ∃ z x : Fin n → ℝ,
      (∀ i, 0 < z i) ∧ x ≠ 0 ∧ z ⬝ᵥ x = 0 ∧
      G.adjMatrix ℝ *ᵥ x = (lambda2 G) • x := by
  obtain ⟨z, hz_pos, _, hz_eig⟩ := exists_pos_eigenvector_lambda1 G (by omega) hc
  let u₀ : Fin n → ℝ := (adjEigvec G ⟨0, by omega⟩).ofLp
  let u₁ : Fin n → ℝ := (adjEigvec G ⟨1, by omega⟩).ofLp
  have hu₁_ne : u₁ ≠ 0 := by
    intro h0
    have hnorm : u₁ ⬝ᵥ u₁ = 1 := by
      simpa [u₁] using adjEigvec_dotProduct G ⟨1, by omega⟩ ⟨1, by omega⟩
    simp [h0] at hnorm
  have hu₁_eig : G.adjMatrix ℝ *ᵥ u₁ = (lambda2 G) • u₁ := by
    rw [lambda2_eq G (by omega)]
    exact mulVec_adjEigvec G ⟨1, by omega⟩
  by_cases hgap : lambda2 G = lambda1 G
  · -- Both `u₀` and `u₁` are orthonormal `lambda2 G`-eigenvectors!
    have hu₀_eig : G.adjMatrix ℝ *ᵥ u₀ = (lambda2 G) • u₀ := by
      rw [hgap, lambda1_eq G (by omega)]
      exact mulVec_adjEigvec G ⟨0, by omega⟩
    let α₀ : ℝ := z ⬝ᵥ u₀
    let α₁ : ℝ := z ⬝ᵥ u₁
    let a : ℝ := if α₀ = 0 ∧ α₁ = 0 then 1 else α₁
    let b : ℝ := if α₀ = 0 ∧ α₁ = 0 then 0 else -α₀
    let x : Fin n → ℝ := a • u₀ + b • u₁
    have hx_orth : z ⬝ᵥ x = 0 := by
      simp only [x, dotProduct_add, dotProduct_smul, smul_eq_mul]
      change a * α₀ + b * α₁ = 0
      by_cases h0 : α₀ = 0 ∧ α₁ = 0
      · simp [a, b, h0]
      · simp [a, b, h0]; ring
    have hx_eig : G.adjMatrix ℝ *ᵥ x = (lambda2 G) • x := by
      simp only [x, Matrix.mulVec_add, Matrix.mulVec_smul, hu₀_eig, hu₁_eig,
        smul_add, smul_comm a (lambda2 G), smul_comm b (lambda2 G)]
    have hx_ne : x ≠ 0 := by
      have hu₀₀ : u₀ ⬝ᵥ u₀ = 1 := by
        simpa [u₀] using adjEigvec_dotProduct G ⟨0, by omega⟩ ⟨0, by omega⟩
      have hu₁₁ : u₁ ⬝ᵥ u₁ = 1 := by
        simpa [u₁] using adjEigvec_dotProduct G ⟨1, by omega⟩ ⟨1, by omega⟩
      have hu₀₁ : u₀ ⬝ᵥ u₁ = 0 := by
        have h := adjEigvec_dotProduct G ⟨0, by omega⟩ ⟨1, by omega⟩
        have hne01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ :=
          fun h01 => by simpa using congrArg Fin.val h01
        simp [u₀, u₁, hne01] at h ⊢
        exact h
      have hu₁₀ : u₁ ⬝ᵥ u₀ = 0 := by rw [dotProduct_comm, hu₀₁]
      have hnorm : x ⬝ᵥ x = a ^ 2 + b ^ 2 := by
        simp only [x, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
          smul_eq_mul, hu₀₀, hu₁₁, hu₀₁, hu₁₀]
        ring
      have hab_pos : 0 < a ^ 2 + b ^ 2 := by
        by_cases h0 : α₀ = 0 ∧ α₁ = 0
        · simp [a, b, h0]
        · simp only [a, b, h0, ↓reduceIte]
          rcases not_and_or.mp h0 with h1 | h2'
          · have : 0 < (-α₀) ^ 2 := sq_pos_of_ne_zero (neg_ne_zero.mpr h1)
            linarith [sq_nonneg α₁]
          · have : 0 < α₁ ^ 2 := sq_pos_of_ne_zero h2'
            linarith [sq_nonneg (-α₀)]
      intro hx0
      rw [hx0] at hnorm
      simp at hnorm
      linarith
    exact ⟨z, x, hz_pos, hx_ne, hx_orth, hx_eig⟩
  · -- `lambda2 G ≠ lambda1 G`, so `z ⬝ᵥ u₁ = 0` automatically!
    have hz_orth : z ⬝ᵥ u₁ = 0 := by
      have h1 : lambda1 G * (z ⬝ᵥ u₁) = (G.adjMatrix ℝ *ᵥ z) ⬝ᵥ u₁ := by
        rw [hz_eig, smul_dotProduct, smul_eq_mul]
      have h2' : (G.adjMatrix ℝ *ᵥ z) ⬝ᵥ u₁ = z ⬝ᵥ (G.adjMatrix ℝ *ᵥ u₁) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          SimpleGraph.transpose_adjMatrix, dotProduct_comm]
      have h3 : z ⬝ᵥ (G.adjMatrix ℝ *ᵥ u₁) = lambda2 G * (z ⬝ᵥ u₁) := by
        rw [hu₁_eig, dotProduct_smul, smul_eq_mul]
      have hsub : (lambda1 G - lambda2 G) * (z ⬝ᵥ u₁) = 0 := by linarith
      rcases mul_eq_zero.mp hsub with hdiff | h0
      · exact (hgap (by linarith)).elim
      · exact h0
    exact ⟨z, u₁, hz_pos, hu₁_ne, hz_orth, hu₁_eig⟩

/-- **Strict Nodal Sign-Count Lemma**:
For every connected non-complete graph `G` on `n ≥ 2` vertices, `2 * λ₂(G) + 2 < n`. -/
lemma two_mul_lambda2_add_two_lt_n_of_ne_top (h2 : 2 ≤ n) (hc : G.Connected) (hne_top : G ≠ ⊤) :
    2 * lambda2 G + 2 < (n : ℝ) := by
  have ht_nn : 0 ≤ lambda2 G := lambda2_nonneg_of_ne_top G h2 hne_top
  obtain ⟨z, x, hz_pos, hx_ne, hzx, hx_eig⟩ := exists_lambda2_eigenvector_orth_perron G h2 hc
  let P : Finset (Fin n) := Finset.univ.filter fun v => 0 < x v
  let N : Finset (Fin n) := Finset.univ.filter fun v => x v < 0
  have hdisj : Disjoint P N := by
    rw [Finset.disjoint_left]
    intro v hvP hvN
    simp only [P, N, Finset.mem_filter] at hvP hvN
    linarith
  have hP_ne : P.Nonempty := by
    by_contra hP_emp
    rw [Finset.not_nonempty_iff_eq_empty] at hP_emp
    have hx_le : ∀ v : Fin n, x v ≤ 0 := by
      intro v
      by_contra hgt
      push Not at hgt
      have : v ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hgt⟩
      rw [hP_emp] at this
      exact Finset.notMem_empty v this
    obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hx_ne
    have hxv₀ : x v₀ < 0 := lt_of_le_of_ne (hx_le v₀) hv₀
    have hterm_neg : z v₀ * x v₀ < 0 := mul_neg_of_pos_of_neg (hz_pos v₀) hxv₀
    have hsum_neg : z ⬝ᵥ x < 0 := by
      simp only [dotProduct]
      calc ∑ v : Fin n, z v * x v
          = z v₀ * x v₀ + ∑ v ∈ Finset.univ.erase v₀, z v * x v :=
            (Finset.add_sum_erase Finset.univ (fun v => z v * x v) (Finset.mem_univ v₀)).symm
        _ ≤ z v₀ * x v₀ + 0 := add_le_add_right
            (Finset.sum_nonpos fun v _ => mul_nonpos_of_nonneg_of_nonpos (le_of_lt (hz_pos v)) (hx_le v)) _
        _ < 0 := by linarith
    linarith
  have hN_ne : N.Nonempty := by
    by_contra hN_emp
    rw [Finset.not_nonempty_iff_eq_empty] at hN_emp
    have hx_ge : ∀ v : Fin n, 0 ≤ x v := by
      intro v
      by_contra hlt
      push Not at hlt
      have : v ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hlt⟩
      rw [hN_emp] at this
      exact Finset.notMem_empty v this
    obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hx_ne
    have hxv₀ : 0 < x v₀ := lt_of_le_of_ne (hx_ge v₀) (Ne.symm hv₀)
    have hterm_pos : 0 < z v₀ * x v₀ := mul_pos (hz_pos v₀) hxv₀
    have hsum_pos : 0 < z ⬝ᵥ x := by
      simp only [dotProduct]
      exact lt_of_lt_of_le hterm_pos
        (Finset.single_le_sum (fun v _ => mul_nonneg (le_of_lt (hz_pos v)) (hx_ge v))
          (Finset.mem_univ v₀))
    linarith
  -- Upper bound `lambda2 G ≤ P.card - 1` via vertex in `P` maximizing `x`
  obtain ⟨v_max, hv_max_mem, hv_max⟩ := P.exists_max_image x hP_ne
  have hxv_max : 0 < x v_max := (Finset.mem_filter.mp hv_max_mem).2
  have hsub_P : ∀ u ∈ P, G.neighborFinset u ∩ P ⊆ P.erase u := by
    intro u _ w hw
    obtain ⟨hw_nb, hwP⟩ := Finset.mem_inter.mp hw
    refine Finset.mem_erase.mpr ⟨?_, hwP⟩
    exact (G.ne_of_adj ((SimpleGraph.mem_neighborFinset G u w).mp hw_nb)).symm
  have hP_card_pos : 1 ≤ P.card := Finset.card_pos.mpr hP_ne
  have hN_card_pos : 1 ≤ N.card := Finset.card_pos.mpr hN_ne
  have ht_le_P : lambda2 G ≤ (P.card : ℝ) - 1 := by
    have heig_v : lambda2 G * x v_max = ∑ w ∈ G.neighborFinset v_max, x w := by
      have h := congrFun hx_eig v_max
      rw [SimpleGraph.adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at h
      exact h.symm
    have hle1 : ∑ w ∈ G.neighborFinset v_max, x w ≤
        ∑ w ∈ G.neighborFinset v_max ∩ P, x w := by
      rw [← sum_inter_add_sum_sdiff (G.neighborFinset v_max) P x]
      have hdiff_le : ∑ w ∈ G.neighborFinset v_max \ P, x w ≤ 0 := by
        refine Finset.sum_nonpos fun w hw => ?_
        have hw_not_P : w ∉ P := (Finset.mem_sdiff.mp hw).2
        by_contra hgt
        push Not at hgt
        exact hw_not_P (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hgt⟩)
      linarith
    have hle2 : ∑ w ∈ G.neighborFinset v_max ∩ P, x w ≤
        ∑ w ∈ P.erase v_max, x w :=
      Finset.sum_le_sum_of_subset_of_nonneg (hsub_P v_max hv_max_mem)
        (fun w hw _ => le_of_lt (Finset.mem_filter.mp (Finset.mem_of_mem_erase hw)).2)
    have hle3 : ∑ w ∈ P.erase v_max, x w ≤ ((P.card : ℝ) - 1) * x v_max := by
      calc ∑ w ∈ P.erase v_max, x w
          ≤ ∑ _w ∈ P.erase v_max, x v_max :=
            Finset.sum_le_sum fun w hw => hv_max w (Finset.mem_of_mem_erase hw)
        _ = ((P.erase v_max).card : ℝ) * x v_max := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((P.card : ℝ) - 1) * x v_max := by
            rw [Finset.card_erase_of_mem hv_max_mem, Nat.cast_sub hP_card_pos, Nat.cast_one]
    exact le_of_mul_le_mul_right (by linarith) hxv_max
  -- Symmetrically, `lambda2 G ≤ N.card - 1` via vertex in `N` maximizing `-x`
  obtain ⟨v_min, hv_min_mem, hv_min⟩ := N.exists_max_image (fun v => -x v) hN_ne
  have hxv_min : 0 < -x v_min := neg_pos.mpr (Finset.mem_filter.mp hv_min_mem).2
  have hsub_N : G.neighborFinset v_min ∩ N ⊆ N.erase v_min := by
    intro w hw
    obtain ⟨hw_nb, hwN⟩ := Finset.mem_inter.mp hw
    refine Finset.mem_erase.mpr ⟨?_, hwN⟩
    exact (G.ne_of_adj ((SimpleGraph.mem_neighborFinset G v_min w).mp hw_nb)).symm
  have ht_le_N : lambda2 G ≤ (N.card : ℝ) - 1 := by
    have heig_v : lambda2 G * (-x v_min) = ∑ w ∈ G.neighborFinset v_min, (-x w) := by
      have h := congrFun hx_eig v_min
      rw [SimpleGraph.adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at h
      rw [Finset.sum_neg_distrib]
      linarith
    have hle1 : ∑ w ∈ G.neighborFinset v_min, (-x w) ≤
        ∑ w ∈ G.neighborFinset v_min ∩ N, (-x w) := by
      rw [← sum_inter_add_sum_sdiff (G.neighborFinset v_min) N (fun w => -x w)]
      have hdiff_le : ∑ w ∈ G.neighborFinset v_min \ N, (-x w) ≤ 0 := by
        refine Finset.sum_nonpos fun w hw => ?_
        have hw_not_N : w ∉ N := (Finset.mem_sdiff.mp hw).2
        by_contra hgt
        push Not at hgt
        have hlt : x w < 0 := by linarith
        exact hw_not_N (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hlt⟩)
      linarith
    have hle2 : ∑ w ∈ G.neighborFinset v_min ∩ N, (-x w) ≤
        ∑ w ∈ N.erase v_min, (-x w) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_N
        (fun w hw _ => le_of_lt (neg_pos.mpr (Finset.mem_filter.mp (Finset.mem_of_mem_erase hw)).2))
    have hle3 : ∑ w ∈ N.erase v_min, (-x w) ≤ ((N.card : ℝ) - 1) * (-x v_min) := by
      calc ∑ w ∈ N.erase v_min, (-x w)
          ≤ ∑ _w ∈ N.erase v_min, (-x v_min) :=
            Finset.sum_le_sum fun w hw => hv_min w (Finset.mem_of_mem_erase hw)
        _ = ((N.erase v_min).card : ℝ) * (-x v_min) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((N.card : ℝ) - 1) * (-x v_min) := by
            rw [Finset.card_erase_of_mem hv_min_mem, Nat.cast_sub hN_card_pos, Nat.cast_one]
    exact le_of_mul_le_mul_right (by linarith) hxv_min
  -- Now prove strictness `2 * lambda2 G + 2 < n`: equality would disconnect `P` from `N`!
  have hPN_card : P.card + N.card ≤ n := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ (P ∪ N)).trans (by rw [Fintype.card_fin])
  by_contra hge
  push Not at hge
  have hPN_cast : (P.card : ℝ) + (N.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hPN_card
  have ht_eq_P : lambda2 G = (P.card : ℝ) - 1 := by linarith
  have hPN_eq_n : (P ∪ N).card = n := by
    rw [Finset.card_union_of_disjoint hdisj]
    have : (P.card : ℝ) + (N.card : ℝ) = (n : ℝ) := by linarith
    exact_mod_cast this
  have hPN_univ : P ∪ N = Finset.univ :=
    Finset.eq_univ_of_card (P ∪ N) (by rwa [Fintype.card_fin])
  -- First deduce `x u = x v_max` for all `u ∈ P`
  have hx_const_P : ∀ u ∈ P, x u = x v_max := by
    have heig_v : ((P.card : ℝ) - 1) * x v_max = ∑ w ∈ G.neighborFinset v_max, x w := by
      have h := congrFun hx_eig v_max
      rw [SimpleGraph.adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, ht_eq_P] at h
      exact h.symm
    have hle1 : ∑ w ∈ G.neighborFinset v_max, x w ≤
        ∑ w ∈ G.neighborFinset v_max ∩ P, x w := by
      rw [← sum_inter_add_sum_sdiff (G.neighborFinset v_max) P x]
      have hdiff_le : ∑ w ∈ G.neighborFinset v_max \ P, x w ≤ 0 := by
        refine Finset.sum_nonpos fun w hw => ?_
        have hw_not_P : w ∉ P := (Finset.mem_sdiff.mp hw).2
        by_contra hgt; push Not at hgt
        exact hw_not_P (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hgt⟩)
      linarith
    have hle2 : ∑ w ∈ G.neighborFinset v_max ∩ P, x w ≤ ∑ w ∈ P.erase v_max, x w :=
      Finset.sum_le_sum_of_subset_of_nonneg (hsub_P v_max hv_max_mem)
        (fun w hw _ => le_of_lt (Finset.mem_filter.mp (Finset.mem_of_mem_erase hw)).2)
    have hle3 : ∑ w ∈ P.erase v_max, x w ≤ ∑ _w ∈ P.erase v_max, x v_max :=
      Finset.sum_le_sum fun w hw => hv_max w (Finset.mem_of_mem_erase hw)
    have htop : ∑ _w ∈ P.erase v_max, x v_max = ((P.card : ℝ) - 1) * x v_max := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hv_max_mem,
        Nat.cast_sub hP_card_pos, Nat.cast_one]
    have hsum_diff_zero : ∑ w ∈ P.erase v_max, (x v_max - x w) = 0 := by
      rw [Finset.sum_sub_distrib]
      linarith
    have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg fun w hw =>
      sub_nonneg.mpr (hv_max w (Finset.mem_of_mem_erase hw))).mp hsum_diff_zero
    intro u hu
    by_cases huv : u = v_max
    · rw [huv]
    · have := hterm_zero u (Finset.mem_erase.mpr ⟨huv, hu⟩)
      linarith
  -- Now no vertex `u ∈ P` can have a neighbor `w ∈ N`!
  have hno_PN : ∀ u ∈ P, ∀ w ∈ N, ¬ G.Adj u w := by
    intro u hu w hw hadj
    have heig_u : ((P.card : ℝ) - 1) * x v_max = ∑ y ∈ G.neighborFinset u, x y := by
      have h := congrFun hx_eig u
      rw [SimpleGraph.adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, ht_eq_P,
        hx_const_P u hu] at h
      exact h.symm
    have hsplit_u : ∑ y ∈ G.neighborFinset u, x y =
        (∑ y ∈ G.neighborFinset u ∩ P, x y) + (∑ y ∈ G.neighborFinset u \ P, x y) :=
      (sum_inter_add_sum_sdiff (G.neighborFinset u) P x).symm
    have hP_part : ∑ y ∈ G.neighborFinset u ∩ P, x y ≤ ((P.card : ℝ) - 1) * x v_max := by
      calc ∑ y ∈ G.neighborFinset u ∩ P, x y
          ≤ ∑ y ∈ P.erase u, x y :=
            Finset.sum_le_sum_of_subset_of_nonneg (hsub_P u hu)
              (fun y hy _ => le_of_lt (Finset.mem_filter.mp (Finset.mem_of_mem_erase hy)).2)
        _ = ∑ _y ∈ P.erase u, x v_max :=
            Finset.sum_congr rfl fun y hy => hx_const_P y (Finset.mem_of_mem_erase hy)
        _ = ((P.card : ℝ) - 1) * x v_max := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hu,
              Nat.cast_sub hP_card_pos, Nat.cast_one]
    have hw_mem_diff : w ∈ G.neighborFinset u \ P := by
      refine Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G u w).mpr hadj, ?_⟩
      exact fun hwP => Finset.disjoint_left.mp hdisj hwP hw
    have hxw_neg : x w < 0 := (Finset.mem_filter.mp hw).2
    have hdiff_neg : ∑ y ∈ G.neighborFinset u \ P, x y < 0 := by
      rw [← Finset.add_sum_erase _ _ hw_mem_diff]
      have herase_le : ∑ y ∈ (G.neighborFinset u \ P).erase w, x y ≤ 0 := by
        refine Finset.sum_nonpos fun y hy => ?_
        have hy_not_P : y ∉ P := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hy)).2
        by_contra hgt; push Not at hgt
        exact hy_not_P (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hgt⟩)
      linarith
    linarith
  -- Connectivity from `p₀ ∈ P` to `n₀ ∈ N` yields a contradiction!
  obtain ⟨p₀, hp₀⟩ := hP_ne
  obtain ⟨n₀, hn₀⟩ := hN_ne
  have hwalk_P : ∀ {a b : Fin n} (q : G.Walk a b), a ∈ P → b ∈ P := by
    intro a b q
    induction q with
    | nil => exact id
    | @cons a a' b hadj _ ih =>
      intro haP
      have ha'_mem : a' ∈ P ∪ N := hPN_univ ▸ Finset.mem_univ a'
      rcases Finset.mem_union.mp ha'_mem with ha'P | ha'N
      · exact ih ha'P
      · exact (hno_PN a haP a' ha'N hadj).elim
  have hn₀_in_P : n₀ ∈ P := hwalk_P (hc p₀ n₀).some hp₀
  exact Finset.disjoint_left.mp hdisj hn₀_in_P hn₀

end NonComplete

/-! ### Unconditional Spectral–Randić Gap and Strengthened Degree-Adaptive Bound -/

section SpectralRandicGap

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- Lower bound `posSqEnergy G ≥ λ₁(G)² + λ₂(G)²` when `G ≠ ⊤` (`λ₁ ≥ λ₂ ≥ 0`). -/
lemma lambda1_sq_add_lambda2_sq_le_posSqEnergy (h2 : 2 ≤ n) (hne_top : G ≠ ⊤) :
    (lambda1 G) ^ 2 + (lambda2 G) ^ 2 ≤ posSqEnergy G := by
  have hl2_nn : 0 ≤ lambda2 G := lambda2_nonneg_of_ne_top G h2 hne_top
  have hl1_nn : 0 ≤ lambda1 G := hl2_nn.trans (lambda2_le_lambda1 G h2)
  unfold posSqEnergy
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have h01_ne : i₀ ≠ i₁ := fun h => by simpa [i₀, i₁] using congrArg Fin.val h
  let S : Finset (Fin n) := {i₀, i₁}
  have hS_val : ∑ i ∈ S, (max (adjEig G i) 0) ^ 2 = (lambda1 G) ^ 2 + (lambda2 G) ^ 2 := by
    rw [Finset.sum_pair h01_ne, ← lambda1_eq G (by omega), ← lambda2_eq G (by omega),
      max_eq_left hl1_nn, max_eq_left hl2_nn]
  rw [← hS_val]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    (fun i _ _ => sq_nonneg _)

/-- **Unconditional Proof of Conjecture S** (`2 |E| > λ₁² + (λ₂ + 1)²` for every connected graph
on `n ≥ 2` vertices, without assuming `s⁻ ≥ n - 1` as an external hypothesis). -/
theorem lambda1_sq_add_lambda2_add_one_sq_lt_two_edges (h2 : 2 ≤ n) (hc : G.Connected) :
    (lambda1 G) ^ 2 + (lambda2 G + 1) ^ 2 < 2 * (G.edgeFinset.card : ℝ) := by
  by_cases htop : G = ⊤
  · subst htop
    rw [lambda1_top h2, lambda2_top h2]
    have h2m : 2 * ((⊤ : SimpleGraph (Fin n)).edgeFinset.card : ℝ) =
        (n : ℝ) * ((n : ℝ) - 1) := by
      rw [← sum_adj_one_eq_two_mul_card_edges]
      have hrow : ∀ u : Fin n,
          (∑ v : Fin n, if (⊤ : SimpleGraph (Fin n)).Adj u v then (1 : ℝ) else 0) =
            (n : ℝ) - 1 := by
        intro u
        rw [← SimpleGraph.degree_eq_sum_if_adj, degree_top_fin,
          Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      simp_rw [hrow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [h2m]
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
    nlinarith
  · have hpos_ge := lambda1_sq_add_lambda2_sq_le_posSqEnergy G h2 htop
    have hneg_ge := n_sub_one_le_negSqEnergy G hc
    have hsum := posSqEnergy_add_negSqEnergy G
    have hnodal := two_mul_lambda2_add_two_lt_n_of_ne_top G h2 hc htop
    nlinarith

/-- **Unconditional Proof of AutoGraphiX Conjecture #643** (`λ₂(G) + 1 < R(G)` for every connected
graph on `n ≥ 2` vertices, without external hypotheses). -/
theorem lambda2_add_one_lt_randic (h2 : 2 ≤ n) (hc : G.Connected) :
    lambda2 G + 1 < randic G := by
  have hS := lambda1_sq_add_lambda2_add_one_sq_lt_two_edges G h2 hc
  have hfms := card_edges_le_lambda1_mul_randic G h2 hc
  have hl1_pos := lambda1_pos G h2 hc
  have hsq : 0 ≤ (lambda1 G - (lambda2 G + 1)) ^ 2 := sq_nonneg _
  have hprod : 2 * lambda1 G * (lambda2 G + 1) < 2 * lambda1 G * randic G := by nlinarith
  have h2l1 : 0 < 2 * lambda1 G := by linarith
  exact lt_of_mul_lt_mul_left hprod (le_of_lt h2l1)

/-- **Theorem B (Strengthened Spectral–Randić Gap for Non-Complete Graphs)**:
For every connected non-complete graph `G` on `n ≥ 2` vertices,
`(n - 1) / (2 λ₁(G)) ≤ R(G) - λ₂(G)` and `(n - 1) / (2 Δ(G)) ≤ R(G) - λ₂(G)`. -/
theorem randic_sub_lambda2_ge_div_lambda1_of_ne_top (h2 : 2 ≤ n) (hc : G.Connected)
    (hne_top : G ≠ ⊤) :
    ((n : ℝ) - 1) / (2 * lambda1 G) ≤ randic G - lambda2 G := by
  have hpos_ge := lambda1_sq_add_lambda2_sq_le_posSqEnergy G h2 hne_top
  have hneg_ge := n_sub_one_le_negSqEnergy G hc
  have hsum := posSqEnergy_add_negSqEnergy G
  have hfms := card_edges_le_lambda1_mul_randic G h2 hc
  have hl1_pos := lambda1_pos G h2 hc
  have hsq : 0 ≤ (lambda1 G - lambda2 G) ^ 2 := sq_nonneg _
  have h2l1_pos : 0 < 2 * lambda1 G := by linarith
  rw [div_le_iff₀ h2l1_pos]
  nlinarith

theorem randic_sub_lambda2_ge_div_maxDeg_of_ne_top (h2 : 2 ≤ n) (hc : G.Connected)
    (hne_top : G ≠ ⊤) :
    ((n : ℝ) - 1) / (2 * (maxDeg G : ℝ)) ≤ randic G - lambda2 G := by
  have hl1_pos := lambda1_pos G h2 hc
  have hl1_le := lambda1_le_maxDeg G (by omega) hc
  have hmax_pos : 0 < (maxDeg G : ℝ) := lt_of_lt_of_le hl1_pos hl1_le
  have hn1_nn : 0 ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
    linarith
  have hdiv : ((n : ℝ) - 1) / (2 * (maxDeg G : ℝ)) ≤ ((n : ℝ) - 1) / (2 * lambda1 G) :=
    div_le_div_of_nonneg_left hn1_nn (by linarith) (by linarith)
  exact hdiv.trans (randic_sub_lambda2_ge_div_lambda1_of_ne_top G h2 hc hne_top)

end SpectralRandicGap

/-! ### Resolutions of Table 1 Conjectures #6, #7, #8, #9, #29, and #37 -/

section Table1Resolutions

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- **Resolution of Table 1 Conjecture #6 (`arXiv:2611.03879`)**:
For every connected graph `G` on `n ≥ 2` vertices, `λ₂(G) ≤ R(G) - 2 / dia(G)`. -/
theorem table1_conj6 (h2 : 2 ≤ n) (hc : G.Connected) :
    lambda2 G ≤ randic G - 2 / (dia G : ℝ) := by
  by_cases htop : G = ⊤
  · subst htop
    have hdia1 : dia (⊤ : SimpleGraph (Fin n)) = 1 :=
      (dia_eq_one_iff_top (⊤ : SimpleGraph (Fin n)) h2 hc).mpr rfl
    rw [hdia1, Nat.cast_one, div_one, randic_top h2, lambda2_top h2]
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
    linarith
  · have hdia_pos := dia_pos G h2 hc
    have hdia_ne1 : dia G ≠ 1 := fun h1 => htop ((dia_eq_one_iff_top G h2 hc).mp h1)
    have hdia_ge2 : (2 : ℝ) ≤ (dia G : ℝ) := by exact_mod_cast (by omega : 2 ≤ dia G)
    have hdiv_le1 : 2 / (dia G : ℝ) ≤ 1 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hgap := lambda2_add_one_lt_randic G h2 hc
    linarith

/-- **Equality Characterization for Table 1 Conjecture #6**:
Equality `λ₂(G) = R(G) - 2 / dia(G)` holds if and only if `n = 2` (so `G ≅ K₂`). -/
theorem table1_conj6_eq_iff (h2 : 2 ≤ n) (hc : G.Connected) :
    lambda2 G = randic G - 2 / (dia G : ℝ) ↔ n = 2 := by
  constructor
  · intro heq
    by_cases htop : G = ⊤
    · subst htop
      have hdia1 : dia (⊤ : SimpleGraph (Fin n)) = 1 :=
        (dia_eq_one_iff_top (⊤ : SimpleGraph (Fin n)) h2 hc).mpr rfl
      rw [hdia1, Nat.cast_one, div_one, randic_top h2, lambda2_top h2] at heq
      have hn_eq : (n : ℝ) = 2 := by linarith
      exact_mod_cast hn_eq
    · exfalso
      have hdia_pos := dia_pos G h2 hc
      have hdia_ne1 : dia G ≠ 1 := fun h1 => htop ((dia_eq_one_iff_top G h2 hc).mp h1)
      have hdia_ge2 : (2 : ℝ) ≤ (dia G : ℝ) := by exact_mod_cast (by omega : 2 ≤ dia G)
      have hdiv_le1 : 2 / (dia G : ℝ) ≤ 1 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      have hgap := lambda2_add_one_lt_randic G h2 hc
      linarith
  · intro hn2
    subst hn2
    have htop : G = ⊤ := by
      by_contra hne
      have h3 := three_le_of_connected_ne_top G (by omega) hc hne
      omega
    subst htop
    have hdia1 : dia (⊤ : SimpleGraph (Fin 2)) = 1 :=
      (dia_eq_one_iff_top (⊤ : SimpleGraph (Fin 2)) (by omega) hc).mpr rfl
    rw [hdia1, Nat.cast_one, div_one, randic_top (by omega), lambda2_top (by omega)]
    norm_num

/-- **Strict Resolution of Table 1 Conjecture #7 (`arXiv:2611.03879`)**:
`λ₂(G) < R(G) - rad(G) / dia(G)` holds strictly for every connected graph on `n ≥ 2` vertices. -/
theorem table1_conj7_strict (h2 : 2 ≤ n) (hc : G.Connected) :
    lambda2 G < randic G - (rad G : ℝ) / (dia G : ℝ) := by
  have hdia_pos : 0 < (dia G : ℝ) := by
    have h1 := dia_pos G h2 hc
    exact_mod_cast (by omega : 0 < dia G)
  have hle : (rad G : ℝ) ≤ (dia G : ℝ) := by exact_mod_cast rad_le_dia G (by omega)
  have hdiv : (rad G : ℝ) / (dia G : ℝ) ≤ 1 := (div_le_one hdia_pos).mpr hle
  have hgap := lambda2_add_one_lt_randic G h2 hc
  linarith

theorem table1_conj7 (h2 : 2 ≤ n) (hc : G.Connected) :
    lambda2 G ≤ randic G - (rad G : ℝ) / (dia G : ℝ) :=
  le_of_lt (table1_conj7_strict G h2 hc)

/-- **Strict Resolution of Table 1 Conjecture #8 (`arXiv:2611.03879`)**:
`λ₂(G) < R(G) - dia(G) / rk(A(G))` holds strictly for every connected graph on `n ≥ 2` vertices. -/
theorem table1_conj8_strict (h2 : 2 ≤ n) (hc : G.Connected) :
    lambda2 G < randic G - (dia G : ℝ) / (rkA G : ℝ) := by
  have hrk_pos : 0 < (rkA G : ℝ) := by
    have h1 := two_le_rkA G h2 hc
    exact_mod_cast (by omega : 0 < rkA G)
  have hle : (dia G : ℝ) ≤ (rkA G : ℝ) := by exact_mod_cast dia_le_rkA G (by omega) hc
  have hdiv : (dia G : ℝ) / (rkA G : ℝ) ≤ 1 := (div_le_one hrk_pos).mpr hle
  have hgap := lambda2_add_one_lt_randic G h2 hc
  linarith

theorem table1_conj8 (h2 : 2 ≤ n) (hc : G.Connected) :
    lambda2 G ≤ randic G - (dia G : ℝ) / (rkA G : ℝ) :=
  le_of_lt (table1_conj8_strict G h2 hc)

/-- **Strict Resolution of Table 1 Conjecture #9 (`arXiv:2611.03879`)**:
`λ₂(G) < R(G) - rad(G) / rk(A(G))` holds strictly for every connected graph on `n ≥ 2` vertices. -/
theorem table1_conj9_strict (h2 : 2 ≤ n) (hc : G.Connected) :
    lambda2 G < randic G - (rad G : ℝ) / (rkA G : ℝ) := by
  have hrk_pos : 0 < (rkA G : ℝ) := by
    have h1 := two_le_rkA G h2 hc
    exact_mod_cast (by omega : 0 < rkA G)
  have hle : (rad G : ℝ) ≤ (rkA G : ℝ) := by
    exact_mod_cast (rad_le_dia G (by omega)).trans (dia_le_rkA G (by omega) hc)
  have hdiv : (rad G : ℝ) / (rkA G : ℝ) ≤ 1 := (div_le_one hrk_pos).mpr hle
  have hgap := lambda2_add_one_lt_randic G h2 hc
  linarith

theorem table1_conj9 (h2 : 2 ≤ n) (hc : G.Connected) :
    lambda2 G ≤ randic G - (rad G : ℝ) / (rkA G : ℝ) :=
  le_of_lt (table1_conj9_strict G h2 hc)

/-- Rational lower bound `8 / 3 < exp(1)` via `(1 + 1/32)^32 < exp(1)`. -/
lemma eight_div_three_lt_exp_one : (8 / 3 : ℝ) < Real.exp 1 := by
  have h1 : (33 / 32 : ℝ) < Real.exp (1 / 32) := by
    have h := Real.add_one_lt_exp (by norm_num : (1 / 32 : ℝ) ≠ 0)
    linarith
  have h2 : (33 / 32 : ℝ) ^ 32 < (Real.exp (1 / 32)) ^ 32 :=
    pow_lt_pow_left₀ h1 (by norm_num) (by decide)
  have h3 : (Real.exp (1 / 32)) ^ 32 = Real.exp 1 := by
    rw [← Real.exp_natCast_mul]
    norm_num
  have h4 : (8 / 3 : ℝ) < (33 / 32 : ℝ) ^ 32 := by norm_num
  linarith

/-- **Strict Resolution of Table 1 Conjecture #29 at Every Vertex of Maximum Degree (`arXiv:2611.03879v2`)**:
For every connected graph `G` on `n ≥ 2` vertices and every vertex `v` satisfying
`G.degree v = maxDeg G`, we have `0 < τ_v` and `λ₂(G) < R(G) + log(τ_v)`. -/
theorem table1_conj29_of_degree_eq_maxDeg (h2 : 2 ≤ n) (hc : G.Connected)
    {v : Fin n} (hv_max : G.degree v = maxDeg G) :
    0 < tau G v ∧ lambda2 G < randic G + Real.log (tau G v) := by
  let D : ℝ := (maxDeg G : ℝ)
  have hD_ge1 : 1 ≤ D := by
    have hd := degree_pos_of_connected G h2 hc v
    rw [hv_max] at hd
    simp only [D]
    exact_mod_cast hd
  have hD_le : D ≤ (n : ℝ) - 1 := by
    have hd := degree_lt_of_connected G v
    rw [hv_max] at hd
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [← hcast]
    simp only [D]
    exact_mod_cast hd
  have hnD_pos : 0 < (n : ℝ) - D := by linarith
  have hD_pos : 0 < D := by linarith
  have htau_eq : tau G v = D / ((n : ℝ) - D) := by
    unfold tau
    rw [hv_max]
  have htau_pos : 0 < tau G v := by
    rw [htau_eq]
    exact div_pos hD_pos hnD_pos
  refine ⟨htau_pos, ?_⟩
  have hlog_inv : Real.log (tau G v) = -Real.log (((n : ℝ) - D) / D) := by
    rw [htau_eq, ← inv_div, Real.log_inv]
  rw [hlog_inv]
  -- Equivalent to `Real.log (((n : ℝ) - D) / D) < randic G - lambda2 G`
  suffices hgoal : Real.log (((n : ℝ) - D) / D) < randic G - lambda2 G by linarith
  let r : ℝ := ((n : ℝ) - D) / D
  have hr_pos : 0 < r := div_pos hnD_pos hD_pos
  by_cases htop : G = ⊤
  · -- Complete graph: `D = n - 1`, `r = 1 / (n - 1) ≤ 1`, `log r ≤ 0 < 1 < R - λ₂`
    have hr_le1 : r ≤ 1 := by
      have hv_top : G.degree v = n - 1 := by
        subst htop
        exact degree_top_fin v
      have hD_eq : D = (n : ℝ) - 1 := by
        have : maxDeg G = n - 1 := hv_max.symm.trans hv_top
        simp only [D, this]
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      simp only [r, hD_eq]
      rw [div_le_one (by linarith)]
      linarith
    have hlog_le0 : Real.log r ≤ 0 := Real.log_nonpos (le_of_lt hr_pos) hr_le1
    have hgap := lambda2_add_one_lt_randic G h2 hc
    linarith
  · -- Non-complete graph: split into `r ≤ exp 1` vs `r > exp 1`
    by_cases hsmall : r ≤ Real.exp 1
    · have hlog_le1 : Real.log r ≤ 1 := by
        calc Real.log r ≤ Real.log (Real.exp 1) := Real.log_le_log hr_pos hsmall
          _ = 1 := Real.log_exp 1
      have hgap := lambda2_add_one_lt_randic G h2 hc
      linarith
    · push Not at hsmall
      have he_gt : (8 / 3 : ℝ) < Real.exp 1 := eight_div_three_lt_exp_one
      -- `r = (n - D) / D > exp 1 > 8/3`, and `D ≥ 1`, so `n > (1 + 8/3) * 1 = 11/3`, hence `n ≥ 4`!
      have hn_gt : (11 / 3 : ℝ) < (n : ℝ) := by
        have hmul : Real.exp 1 * D < (n : ℝ) - D := (lt_div_iff₀ hD_pos).mp hsmall
        nlinarith
      have hn_ge4 : 4 ≤ n := by
        by_contra hlt4
        have hle3 : (n : ℝ) ≤ 3 := by exact_mod_cast (by omega : n ≤ 3)
        linarith
      have hn4_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge4
      -- Apply `log(y) ≤ y - 1` to `y = r / exp 1 > 0`
      have hy_pos : 0 < r / Real.exp 1 := div_pos hr_pos (Real.exp_pos 1)
      have hlog_y := Real.log_le_sub_one_of_pos hy_pos
      rw [Real.log_div (ne_of_gt hr_pos) (ne_of_gt (Real.exp_pos 1)), Real.log_exp] at hlog_y
      have hlog_r : Real.log r ≤ r / Real.exp 1 := by linarith
      -- Compare `r / exp 1 < (3 / 8) * (n / D) ≤ (n - 1) / (2 * D) ≤ R - λ₂`
      have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
      have hstep1 : r / Real.exp 1 < (3 / 8 : ℝ) * ((n : ℝ) / D) := by
        have hr_lt : r < (n : ℝ) / D := by
          simp only [r]
          exact div_lt_div_of_pos_right (by linarith) hD_pos
        have hinv_lt : 1 / Real.exp 1 < (3 / 8 : ℝ) := by
          rw [div_lt_div_iff₀ hexp_pos (by norm_num)]
          linarith
        calc r / Real.exp 1 = r * (1 / Real.exp 1) := by ring
          _ < ((n : ℝ) / D) * (3 / 8 : ℝ) :=
              mul_lt_mul'' hr_lt hinv_lt (le_of_lt hr_pos) (by positivity)
          _ = (3 / 8 : ℝ) * ((n : ℝ) / D) := by ring
      have hstep2 : (3 / 8 : ℝ) * ((n : ℝ) / D) ≤ ((n : ℝ) - 1) / (2 * D) := by
        have hnum : (3 / 4 : ℝ) * (n : ℝ) ≤ (n : ℝ) - 1 := by linarith
        calc (3 / 8 : ℝ) * ((n : ℝ) / D) = ((3 / 4 : ℝ) * (n : ℝ)) / (2 * D) := by ring
          _ ≤ ((n : ℝ) - 1) / (2 * D) :=
              div_le_div_of_nonneg_right hnum (by linarith)
      have hstep3 : ((n : ℝ) - 1) / (2 * D) ≤ randic G - lambda2 G :=
        randic_sub_lambda2_ge_div_maxDeg_of_ne_top G h2 hc htop
      linarith

theorem table1_conj29_exists_vertex (h2 : 2 ≤ n) (hc : G.Connected) :
    ∃ v : Fin n, 0 < tau G v ∧ lambda2 G < randic G + Real.log (tau G v) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨v, _, hv_eq⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun w => G.degree w)
  exact ⟨v, table1_conj29_of_degree_eq_maxDeg G h2 hc hv_eq.symm⟩

theorem table1_conj29_strict (h2 : 2 ≤ n) (hc : G.Connected) :
    lambda2 G <
      Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun v => randic G + Real.log (tau G v)) := by
  obtain ⟨v, _, hv⟩ := table1_conj29_exists_vertex G h2 hc
  exact lt_of_lt_of_le hv
    (Finset.le_sup' (fun w => randic G + Real.log (tau G w)) (Finset.mem_univ v))

theorem table1_conj29 (h2 : 2 ≤ n) (hc : G.Connected) :
    lambda2 G ≤
      Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun v => randic G + Real.log (tau G v)) :=
  le_of_lt (table1_conj29_strict G h2 hc)

/-- **Resolution of Table 1 Conjecture #37 (`arXiv:2611.03879`)**:
For every connected graph `G` on `n ≥ 2` vertices, `rad(G) ≤ dia(G) ^ (R(G) - λ₂(G))`. -/
theorem table1_conj37 (h2 : 2 ≤ n) (hc : G.Connected) :
    (rad G : ℝ) ≤ (dia G : ℝ) ^ (randic G - lambda2 G) := by
  by_cases htop : G = ⊤
  · subst htop
    have hdia1 : dia (⊤ : SimpleGraph (Fin n)) = 1 :=
      (dia_eq_one_iff_top (⊤ : SimpleGraph (Fin n)) h2 hc).mpr rfl
    have hrad1 : rad (⊤ : SimpleGraph (Fin n)) = 1 :=
      le_antisymm ((rad_le_dia _ (by omega)).trans hdia1.le) (rad_pos _ h2 hc)
    rw [hdia1, hrad1, Nat.cast_one, Real.one_rpow]
  · have hdia_pos := dia_pos G h2 hc
    have hdia_ne1 : dia G ≠ 1 := fun h1 => htop ((dia_eq_one_iff_top G h2 hc).mp h1)
    have hdia_gt1 : (1 : ℝ) < (dia G : ℝ) := by exact_mod_cast (by omega : 1 < dia G)
    have hgap : (1 : ℝ) < randic G - lambda2 G := by
      have h := lambda2_add_one_lt_randic G h2 hc
      linarith
    have hrpow : (dia G : ℝ) < (dia G : ℝ) ^ (randic G - lambda2 G) := by
      conv_lhs => rw [← Real.rpow_one (dia G : ℝ)]
      exact Real.rpow_lt_rpow_of_exponent_lt hdia_gt1 hgap
    have hrad_le : (rad G : ℝ) ≤ (dia G : ℝ) := by exact_mod_cast rad_le_dia G (by omega)
    exact le_of_lt (lt_of_le_of_lt hrad_le hrpow)

/-- **Equality Characterization for Table 1 Conjecture #37**:
Equality `rad(G) = dia(G) ^ (R(G) - λ₂(G))` holds if and only if `G = ⊤` (`G ≅ Kₙ`). -/
theorem table1_conj37_eq_iff (h2 : 2 ≤ n) (hc : G.Connected) :
    (rad G : ℝ) = (dia G : ℝ) ^ (randic G - lambda2 G) ↔ G = ⊤ := by
  constructor
  · intro heq
    by_contra htop
    have hdia_pos := dia_pos G h2 hc
    have hdia_ne1 : dia G ≠ 1 := fun h1 => htop ((dia_eq_one_iff_top G h2 hc).mp h1)
    have hdia_gt1 : (1 : ℝ) < (dia G : ℝ) := by exact_mod_cast (by omega : 1 < dia G)
    have hgap : (1 : ℝ) < randic G - lambda2 G := by
      have h := lambda2_add_one_lt_randic G h2 hc
      linarith
    have hrpow : (dia G : ℝ) < (dia G : ℝ) ^ (randic G - lambda2 G) := by
      conv_lhs => rw [← Real.rpow_one (dia G : ℝ)]
      exact Real.rpow_lt_rpow_of_exponent_lt hdia_gt1 hgap
    have hrad_le : (rad G : ℝ) ≤ (dia G : ℝ) := by exact_mod_cast rad_le_dia G (by omega)
    linarith
  · rintro rfl
    have hdia1 : dia (⊤ : SimpleGraph (Fin n)) = 1 :=
      (dia_eq_one_iff_top (⊤ : SimpleGraph (Fin n)) h2 hc).mpr rfl
    have hrad1 : rad (⊤ : SimpleGraph (Fin n)) = 1 :=
      le_antisymm ((rad_le_dia _ (by omega)).trans hdia1.le) (rad_pos _ h2 hc)
    rw [hdia1, hrad1, Nat.cast_one, Real.one_rpow]

end Table1Resolutions

end SpectralRandic
