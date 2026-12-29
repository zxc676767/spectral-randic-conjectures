module

public import SpectralRandic.Defs
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

/-!
# Unconditional Doubly Nonnegative Edge-Root and Square-Energy Theorems

This module proves from first principles (with zero external hypotheses and zero custom axioms):
1. **The Doubly Nonnegative Edge-Root Inequality** (`doublyNonnegative_edgeRoot_sq_le`,
   Liu–Tang–Zhang 2026): For every finite connected simple graph `G = (V, E)` and every
   doubly nonnegative matrix `M : Matrix V V ℝ` (`M.PosSemidef` and `∀ u v, 0 ≤ M u v`),
   `4 * (∑_{uv ∈ E} √(M u v))² ≤ (2 |E| - |V| + 1) * ∑_{u, v ∈ V} M u v`.
2. **Schur Product Closure for Real PSD Squares** (`posSemidef_hadamard_self`):
   If `X : Matrix V V ℝ` is symmetric, then `(X ⊙ X)` is positive semidefinite whenever
   `X` is positive semidefinite (and in fact for any spectral combination with nonnegative weights).
3. **The Unconditional Square-Energy Theorem** (`n_sub_one_le_posSqEnergy`,
   `n_sub_one_le_negSqEnergy`, `n_sub_one_le_min_sqEnergy`, resolving the Elphick–Farber–Goldberg–Wocjan
   conjecture): For every connected graph `G : SimpleGraph (Fin n)` with `1 ≤ n`,
   `n - 1 ≤ posSqEnergy G` and `n - 1 ≤ negSqEnergy G`.
-/

open Matrix Finset SimpleGraph

namespace SpectralRandic

section DoublyNonnegative

/-! ### Auxiliary Quantities over Arbitrary Finite Vertex Types -/

/-- Ordered edge-root sum `∑_{u, v} [u ~ v] √(M u v) = 2 ∑_{uv ∈ E} √(M u v)`. -/
noncomputable def orderedEdgeRootSum {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : Matrix V V ℝ) : ℝ :=
  ∑ u : V, ∑ v : V, if G.Adj u v then Real.sqrt (M u v) else 0

/-- Total entry sum `1ᵀ M 1 = ∑_{u, v} M u v`. -/
def entrySum {V : Type*} [Fintype V] (M : Matrix V V ℝ) : ℝ :=
  ∑ u : V, ∑ v : V, M u v

/-- Graph cyclomatic-excess parameter `q(G) = (∑_u deg(u)) - |V| + 1 = 2 |E| - |V| + 1`. -/
def qParam {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  (∑ u : V, (G.degree u : ℝ)) - (Fintype.card V : ℝ) + 1

lemma qParam_eq_two_mul_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    qParam G = 2 * (G.edgeFinset.card : ℝ) - (Fintype.card V : ℝ) + 1 := by
  unfold qParam
  have h : (∑ u : V, (G.degree u : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast SimpleGraph.sum_degrees_eq_twice_card_edges G
  rw [h]

lemma sum_degree_eq_sum_adj {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ u : V, (G.degree u : ℝ)) = ∑ u : V, ∑ v : V, if G.Adj u v then (1 : ℝ) else 0 := by
  refine Finset.sum_congr rfl fun u _ => ?_
  exact SimpleGraph.degree_eq_sum_if_adj G u

lemma orderedEdgeRootSum_nonneg {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : Matrix V V ℝ) :
    0 ≤ orderedEdgeRootSum G M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
    split_ifs <;> positivity

lemma entrySum_nonneg {V : Type*} [Fintype V] {M : Matrix V V ℝ} (hNN : ∀ u v, 0 ≤ M u v) :
    0 ≤ entrySum M :=
  Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => hNN u v

lemma symm_of_posSemidef_real {V : Type*} {M : Matrix V V ℝ} (hPSD : M.PosSemidef) (u v : V) :
    M u v = M v u := by
  have h := hPSD.isHermitian
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  exact congrFun (congrFun h v) u

/-- Finite Cauchy–Schwarz inequality `(∑_i a_i b_i)² ≤ (∑_i a_i²) (∑_i b_i²)`. -/
lemma sum_mul_sq_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 2) := by
  have hdiff : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexpand : ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 =
      2 * ((∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 2) - (∑ i ∈ s, a i * b i) ^ 2) := by
    have h1 : ∀ i j, (a i * b j - a j * b i) ^ 2 =
        a i ^ 2 * b j ^ 2 + a j ^ 2 * b i ^ 2 - 2 * ((a i * b i) * (a j * b j)) := by
      intro i j; ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have ha : ∑ i ∈ s, ∑ j ∈ s, a i ^ 2 * b j ^ 2 =
        (∑ i ∈ s, a i ^ 2) * (∑ j ∈ s, b j ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    have hb : ∑ i ∈ s, ∑ j ∈ s, a j ^ 2 * b i ^ 2 =
        (∑ i ∈ s, a i ^ 2) * (∑ j ∈ s, b j ^ 2) := by
      rw [Finset.sum_comm]
      exact ha
    have hc : ∑ i ∈ s, ∑ j ∈ s, 2 * ((a i * b i) * (a j * b j)) =
        2 * (∑ i ∈ s, a i * b i) ^ 2 := by
      have hc1 : ∀ i, ∑ j ∈ s, 2 * ((a i * b i) * (a j * b j)) =
          2 * ((a i * b i) * ∑ j ∈ s, a j * b j) := by
        intro i
        rw [← Finset.mul_sum, ← Finset.mul_sum]
      simp_rw [hc1]
      rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
    rw [ha, hb, hc]
    ring
  linarith

/-! ### Non-Edge Folding -/

/-- Difference indicator vector `e_u - e_v : V → ℝ`. -/
def diffVec {V : Type*} [DecidableEq V] (u v : V) (i : V) : ℝ :=
  (if i = u then 1 else 0) - (if i = v then 1 else 0)

/-- Elementary rank-1 difference matrix `(e_u - e_v)(e_u - e_v)ᵀ`. -/
def diffMat {V : Type*} [DecidableEq V] (u v : V) : Matrix V V ℝ :=
  Matrix.of fun i j => diffVec u v i * diffVec u v j

lemma posSemidef_diffMat {V : Type*} [Fintype V] [DecidableEq V] (u v : V) :
    (diffMat u v).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun x => ?_)
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    simp [diffMat, mul_comm]
  · rw [star_trivial]
    have h : x ⬝ᵥ (diffMat u v *ᵥ x) = (x u - x v) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, diffMat]
      have hrow : ∀ i : V,
          ∑ j : V, (diffVec u v i * diffVec u v j) * x j =
          diffVec u v i * (x u - x v) := by
        intro i
        simp_rw [mul_assoc, ← Finset.mul_sum]
        congr 1
        simp only [diffVec, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      change ∑ i : V, x i * ∑ j : V, (diffVec u v i * diffVec u v j) * x j = _
      simp_rw [hrow, ← mul_assoc, mul_comm (x _) (diffVec u v _), ← Finset.sum_mul]
      have hcol : ∑ i : V, diffVec u v i * x i = x u - x v := by
        simp only [diffVec, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hcol, sq]
    rw [h]
    exact sq_nonneg _

lemma entrySum_diffMat {V : Type*} [Fintype V] [DecidableEq V] (u v : V) :
    entrySum (diffMat u v) = 0 := by
  unfold entrySum diffMat
  have h1 : ∀ i : V, ∑ j : V, diffVec u v i * diffVec u v j = 0 := by
    intro i
    rw [← Finset.mul_sum]
    have h0 : ∑ j : V, diffVec u v j = 0 := by
      simp [diffVec]
    rw [h0, mul_zero]
  exact Finset.sum_eq_zero fun i _ => h1 i

/-- Fold all off-diagonal non-edge mass onto the diagonal using rank-1 PSD difference matrices. -/
noncomputable def foldNonEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : Matrix V V ℝ) : Matrix V V ℝ :=
  M + ∑ u : V, ∑ v : V,
    (if u ≠ v ∧ ¬ G.Adj u v then ((1 / 2 : ℝ) * M u v) else 0) • diffMat u v

lemma foldNonEdges_posSemidef {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {M : Matrix V V ℝ}
    (hPSD : M.PosSemidef) (hNN : ∀ u v, 0 ≤ M u v) :
    (foldNonEdges G M).PosSemidef := by
  refine hPSD.add ?_
  refine Matrix.posSemidef_sum Finset.univ fun u _ => ?_
  refine Matrix.posSemidef_sum Finset.univ fun v _ => ?_
  refine (posSemidef_diffMat u v).smul ?_
  split_ifs
  · linarith [hNN u v]
  · norm_num

lemma foldNonEdges_apply_of_adj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : Matrix V V ℝ)
    {i j : V} (hadj : G.Adj i j) :
    foldNonEdges G M i j = M i j := by
  have hij : i ≠ j := G.ne_of_adj hadj
  unfold foldNonEdges
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  suffices h0 : ∑ u : V, ∑ v : V,
      (if u ≠ v ∧ ¬ G.Adj u v then (1 / 2 : ℝ) * M u v else 0) * diffMat u v i j = 0 by
    linarith
  refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
  split_ifs with huv
  · rcases huv with ⟨huv_ne, hnot_adj⟩
    suffices hdiff0 : diffMat u v i j = 0 by rw [hdiff0, mul_zero]
    change diffVec u v i * diffVec u v j = 0
    unfold diffVec
    by_cases hui : i = u
    · subst hui
      by_cases hvj : j = v
      · subst hvj; exact (hnot_adj hadj).elim
      · simp [hij.symm, hvj]
    · by_cases hvi : i = v
      · subst hvi
        by_cases huj : j = u
        · subst huj; exact (hnot_adj hadj.symm).elim
        · simp [hui, huj, hij.symm]
      · simp [hui, hvi]
  · ring

lemma foldNonEdges_apply_of_nonedge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {M : Matrix V V ℝ} (hPSD : M.PosSemidef)
    {i j : V} (hij : i ≠ j) (hnadj : ¬ G.Adj i j) :
    foldNonEdges G M i j = 0 := by
  have hsymM : M j i = M i j := symm_of_posSemidef_real hPSD j i
  unfold foldNonEdges
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hterm : ∀ u v : V,
      (if u ≠ v ∧ ¬ G.Adj u v then (1 / 2 : ℝ) * M u v else 0) * diffMat u v i j =
        if (u = i ∧ v = j) ∨ (u = j ∧ v = i) then -((1 / 2 : ℝ) * M i j) else 0 := by
    intro u v
    by_cases hcase : (u = i ∧ v = j) ∨ (u = j ∧ v = i)
    · simp only [hcase, ↓reduceIte]
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hdij : diffMat u v u v = -1 := by
          change diffVec u v u * diffVec u v v = -1
          simp [diffVec, hij, hij.symm]
        simp [hij, hnadj, hdij]
      · have hnadj' : ¬ G.Adj u v := fun h => hnadj h.symm
        have hdji : diffMat u v v u = -1 := by
          change diffVec u v v * diffVec u v u = -1
          simp [diffVec, hij, hij.symm]
        simp [hij.symm, hnadj', hdji, hsymM]
    · simp only [hcase, ↓reduceIte]
      split_ifs with huv
      · suffices hdiff0 : diffMat u v i j = 0 by rw [hdiff0, mul_zero]
        change diffVec u v i * diffVec u v j = 0
        unfold diffVec
        by_cases hui : i = u
        · subst hui
          have hvj : j ≠ v := fun h => hcase (Or.inl ⟨rfl, h.symm⟩)
          simp [hij.symm, hvj]
        · by_cases hvi : i = v
          · subst hvi
            have huj : j ≠ u := fun h => hcase (Or.inr ⟨h.symm, rfl⟩)
            simp [hui, huj, hij.symm]
          · simp [hui, hvi]
      · ring
  simp_rw [hterm]
  have hsum : ∑ u : V, ∑ v : V,
      (if (u = i ∧ v = j) ∨ (u = j ∧ v = i) then -((1 / 2 : ℝ) * M i j) else 0) =
      - M i j := by
    have hinner : ∀ u : V,
        ∑ v : V, (if (u = i ∧ v = j) ∨ (u = j ∧ v = i) then -((1 / 2 : ℝ) * M i j) else 0) =
          if u = i ∨ u = j then -((1 / 2 : ℝ) * M i j) else 0 := by
      intro u
      by_cases hui : u = i
      · subst hui
        simp only [true_or, ↓reduceIte]
        rw [Finset.sum_eq_single j]
        · simp
        · intro v _ hvj
          have hfalse : ¬ (v = j ∨ u = j ∧ v = u) := by
            rintro (h | ⟨h, _⟩); exact hvj h; exact hij h
          simp [hfalse]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      · by_cases huj : u = j
        · subst huj
          simp only [or_true, ↓reduceIte]
          rw [Finset.sum_eq_single i]
          · simp
          · intro v _ hvi
            have hfalse : ¬ ((u = i ∧ v = u) ∨ v = i) := by
              rintro (⟨h, _⟩ | h); exact hij.symm h; exact hvi h
            simp [hfalse]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        · have hnot_or : ¬ (u = i ∨ u = j) := by tauto
          simp only [hnot_or, ↓reduceIte]
          refine Finset.sum_eq_zero fun v _ => ?_
          simp [hui, huj]
    simp_rw [hinner]
    have hfilt : Finset.univ.filter (fun u : V => u = i ∨ u = j) = {i, j} := by
      ext u; simp
    rw [← Finset.sum_filter, hfilt, Finset.sum_pair hij]
    ring
  linarith

lemma foldNonEdges_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {M : Matrix V V ℝ}
    (hPSD : M.PosSemidef) (hNN : ∀ u v, 0 ≤ M u v) (i j : V) :
    0 ≤ foldNonEdges G M i j := by
  by_cases hij : i = j
  · subst hij
    exact (foldNonEdges_posSemidef G hPSD hNN).diag_nonneg
  · by_cases hadj : G.Adj i j
    · rw [foldNonEdges_apply_of_adj G M hadj]
      exact hNN i j
    · rw [foldNonEdges_apply_of_nonedge G hPSD hij hadj]

lemma orderedEdgeRootSum_foldNonEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : Matrix V V ℝ) :
    orderedEdgeRootSum G (foldNonEdges G M) = orderedEdgeRootSum G M := by
  unfold orderedEdgeRootSum
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  split_ifs with hadj
  · rw [foldNonEdges_apply_of_adj G M hadj]
  · rfl

lemma entrySum_foldNonEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : Matrix V V ℝ) :
    entrySum (foldNonEdges G M) = entrySum M := by
  unfold entrySum foldNonEdges
  simp only [Matrix.add_apply, Finset.sum_add_distrib]
  suffices h0 : ∑ x : V, ∑ y : V,
      (∑ u : V, ∑ v : V,
        (if u ≠ v ∧ ¬ G.Adj u v then (1 / 2 : ℝ) * M u v else 0) • diffMat u v) x y = 0 by
    linarith
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2
    ext y
    rw [Finset.sum_comm]
  -- Reorder `(x, y)` inside `(u, v)`
  trans ∑ u : V, ∑ v : V,
      (if u ≠ v ∧ ¬ G.Adj u v then (1 / 2 : ℝ) * M u v else 0) * entrySum (diffMat u v)
  · trans ∑ u : V, ∑ x : V, ∑ v : V, ∑ y : V,
        (if u ≠ v ∧ ¬ G.Adj u v then (1 / 2 : ℝ) * M u v else 0) * diffMat u v x y
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      unfold entrySum
      simp_rw [← Finset.mul_sum]
  · simp [entrySum_diffMat]

/-! ### All-Ones Matrix Trick and Gram Matrix Representation -/

lemma posSemidef_allOnes {V : Type*} [Fintype V] :
    (Matrix.of (fun (_ _ : V) => (1 : ℝ))).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun x => ?_)
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext; simp
  · rw [star_trivial]
    have h : x ⬝ᵥ (Matrix.of (fun (_ _ : V) => (1 : ℝ)) *ᵥ x) = (∑ i : V, x i) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, sq, Finset.sum_mul]
    rw [h]
    exact sq_nonneg _

/-- Gram representation of a real positive semidefinite matrix in `EuclideanSpace ℝ V`. -/
lemma exists_gram_vectors {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hPSD : M.PosSemidef) :
    ∃ z : V → EuclideanSpace ℝ V, ∀ u v : V, inner ℝ (z u) (z v) = M u v := by
  let hH := hPSD.isHermitian
  let z : V → EuclideanSpace ℝ V := fun u =>
    WithLp.toLp 2 fun k : V =>
      Real.sqrt (hH.eigenvalues k) * (hH.eigenvectorBasis k).ofLp u
  refine ⟨z, fun u v => ?_⟩
  simp only [z, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  have hterm : ∀ k : V,
      (Real.sqrt (hH.eigenvalues k) * (hH.eigenvectorBasis k).ofLp v) *
        (Real.sqrt (hH.eigenvalues k) * (hH.eigenvectorBasis k).ofLp u) =
      hH.eigenvalues k * (hH.eigenvectorBasis k).ofLp u * (hH.eigenvectorBasis k).ofLp v := by
    intro k
    have hnn : 0 ≤ hH.eigenvalues k := hPSD.eigenvalues_nonneg k
    calc (Real.sqrt (hH.eigenvalues k) * (hH.eigenvectorBasis k).ofLp v) *
          (Real.sqrt (hH.eigenvalues k) * (hH.eigenvectorBasis k).ofLp u)
        = (Real.sqrt (hH.eigenvalues k) * Real.sqrt (hH.eigenvalues k)) *
            (hH.eigenvectorBasis k).ofLp u * (hH.eigenvectorBasis k).ofLp v := by ring
      _ = hH.eigenvalues k * (hH.eigenvectorBasis k).ofLp u *
            (hH.eigenvectorBasis k).ofLp v := by rw [Real.mul_self_sqrt hnn]
  simp_rw [hterm]
  have hspec := congrFun (congrFun hH.spectral_theorem u) v
  rw [hspec]
  simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, star_apply, star_trivial,
    Matrix.IsHermitian.eigenvectorUnitary_apply]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma posSemidef_of_gram {W E : Type*} [Fintype W] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z : W → E) :
    (Matrix.of fun i j : W => inner ℝ (z i) (z j)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun x => ?_)
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    simp [real_inner_comm]
  · rw [star_trivial]
    have h : x ⬝ᵥ ((Matrix.of fun i j : W => inner ℝ (z i) (z j)) *ᵥ x) =
        inner ℝ (∑ i : W, x i • z i) (∑ j : W, x j • z j) := by
      rw [sum_inner]
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_smul_left, real_inner_smul_right]
      ring
    rw [h]
    exact real_inner_self_nonneg

/-! ### Core Induction Proof of the Doubly Nonnegative Edge-Root Inequality -/

theorem orderedEdgeRootSum_sq_le_core :
    ∀ (n : ℕ) (V : Type) [Fintype V] [DecidableEq V] (_ : Fintype.card V = n)
      (G : SimpleGraph V) [DecidableRel G.Adj] (_ : G.Connected)
      (M : Matrix V V ℝ) (_ : M.PosSemidef) (_ : ∀ u v, 0 ≤ M u v),
      (orderedEdgeRootSum G M) ^ 2 ≤ qParam G * entrySum M := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ hcard G _ hc M hPSD hNN
    rcases n with _ | _ | _ | n'
    · -- `n = 0`: impossible since `G` is connected
      exfalso
      have ⟨v⟩ := hc.nonempty
      exact Nat.ne_zero_of_lt (Fintype.card_pos_iff.mpr ⟨v⟩) hcard
    · -- `n = 1`: single vertex, `0` edges, `qParam G = 0`
      have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have hno : ∀ u v : V, ¬ G.Adj u v := fun u v hadj => G.ne_of_adj hadj (Subsingleton.elim u v)
      have hS : orderedEdgeRootSum G M = 0 := by
        unfold orderedEdgeRootSum; simp [hno]
      have hq : qParam G = 0 := by
        unfold qParam
        rw [sum_degree_eq_sum_adj, hcard]
        simp [hno]
      rw [hS, hq]
      norm_num
    · -- `n = 2`: connected 2-vertex graph is `K₂`
      let e : Fin 2 ≃ V := (Fintype.equivFinOfCardEq hcard).symm
      have h01_ne : e 0 ≠ e 1 := e.injective.ne (by decide)
      have hadj01 : G.Adj (e 0) (e 1) := by
        have hpos : 0 < G.dist (e 0) (e 1) := hc.pos_dist_of_ne h01_ne
        obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist (e 0) (e 1)
        have hnp : ¬ p.Nil := fun hn0 => by rw [hn0.length_eq_zero] at hp; omega
        have hadj := p.adj_snd hnp
        obtain ⟨k, hk⟩ := e.surjective p.snd
        rw [← hk] at hadj
        fin_cases k
        · exact (SimpleGraph.irrefl G hadj).elim
        · exact hadj
      have hsum2 : ∀ f : V → ℝ, ∑ u : V, f u = f (e 0) + f (e 1) := by
        intro f
        rw [← Equiv.sum_comp e f, Fin.sum_univ_two]
      have hAdj : ∀ i j : Fin 2, G.Adj (e i) (e j) ↔ i ≠ j := by
        intro i j
        fin_cases i <;> fin_cases j <;> simp [hadj01, hadj01.symm]
      have hsym : M (e 1) (e 0) = M (e 0) (e 1) := symm_of_posSemidef_real hPSD (e 1) (e 0)
      have hS : orderedEdgeRootSum G M = 2 * Real.sqrt (M (e 0) (e 1)) := by
        unfold orderedEdgeRootSum
        rw [hsum2, hsum2, hsum2]
        simp [hadj01, hadj01.symm, hsym]
        ring
      have hq : qParam G = 1 := by
        unfold qParam
        rw [sum_degree_eq_sum_adj, hcard, hsum2, hsum2, hsum2]
        simp [hadj01, hadj01.symm]
        norm_num
      have hT : entrySum M = M (e 0) (e 0) + M (e 1) (e 1) + 2 * M (e 0) (e 1) := by
        unfold entrySum
        rw [hsum2, hsum2, hsum2, hsym]
        ring
      -- Apply PSD to `x = e_0 - e_1`
      let x : V → ℝ := fun v => if v = e 0 then 1 else -1
      have hx0 : x (e 0) = 1 := by simp [x]
      have hx1 : x (e 1) = -1 := by simp [x, h01_ne.symm]
      have hquad : 0 ≤ x ⬝ᵥ (M *ᵥ x) := by
        simpa using hPSD.dotProduct_mulVec_nonneg x
      have hquad_val : x ⬝ᵥ (M *ᵥ x) = M (e 0) (e 0) + M (e 1) (e 1) - 2 * M (e 0) (e 1) := by
        simp only [dotProduct, Matrix.mulVec]
        rw [hsum2]
        simp only [hsum2, hx0, hx1, hsym]
        ring
      have hsq : (2 * Real.sqrt (M (e 0) (e 1))) ^ 2 = 4 * M (e 0) (e 1) := by
        rw [mul_pow, Real.sq_sqrt (hNN (e 0) (e 1))]
        ring
      rw [hS, hsq, hq, hT]
      linarith
    · -- `n = n' + 3 ≥ 3`: first fold all non-edges onto the diagonal
      set hn : n' + 3 = Fintype.card V := hcard.symm
      let M' := foldNonEdges G M
      have hPSD' : M'.PosSemidef := foldNonEdges_posSemidef G hPSD hNN
      have hNN' : ∀ u v, 0 ≤ M' u v := foldNonEdges_nonneg G hPSD hNN
      have hZero' : ∀ u v, u ≠ v → ¬ G.Adj u v → M' u v = 0 :=
        fun u v huv hnadj => foldNonEdges_apply_of_nonedge G hPSD huv hnadj
      rw [← orderedEdgeRootSum_foldNonEdges G M, ← entrySum_foldNonEdges G M]
      -- Helper: for any connected graph `H` on `W : Type` with `Fintype.card W < n' + 3`,
      -- `0 ≤ qParam H` follows immediately from the induction hypothesis applied to the all-ones matrix!
      have hq_nonneg_of_lt :
          ∀ (W : Type) [Fintype W] [DecidableEq W] (hlt : Fintype.card W < n' + 3)
            (H : SimpleGraph W) [DecidableRel H.Adj] (hHc : H.Connected),
            0 ≤ qParam H := by
        intro W _ _ hlt H _ hHc
        let J : Matrix W W ℝ := Matrix.of fun _ _ => 1
        have hJ := ih (Fintype.card W) hlt W rfl H hHc J posSemidef_allOnes (fun _ _ => by simp [J])
        have hTJ : entrySum J = (Fintype.card W : ℝ) ^ 2 := by
          unfold entrySum J
          simp [sq]
        have hWpos : 0 < (Fintype.card W : ℝ) ^ 2 := by
          have ⟨w⟩ := hHc.nonempty
          have : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨w⟩
          positivity
        rw [hTJ] at hJ
        have h0 : 0 ≤ qParam H * (Fintype.card W : ℝ) ^ 2 :=
          (sq_nonneg (orderedEdgeRootSum H J)).trans hJ
        exact nonneg_of_mul_nonneg_left h0 hWpos
      -- Branch on whether `G` has a cut-vertex
      by_cases hcut : ∃ v : V, ¬ (G.induce {u : V | u ≠ v}).Connected
      · -- Cut-vertex case
        obtain ⟨v, hv_not_conn⟩ := hcut
        let H : SimpleGraph {u : V // u ≠ v} := G.induce {u : V | u ≠ v}
        have hHcard : Fintype.card {u : V // u ≠ v} = n' + 2 := by
          have heq : Fintype.card {u : V // u ≠ v} = (Finset.univ.erase v).card := by
            rw [← Fintype.card_coe]
            exact Fintype.card_congr (Equiv.subtypeEquivRight fun x => by simp)
          rw [heq, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]
          omega
        have hHne : Nonempty {u : V // u ≠ v} :=
          Fintype.card_pos_iff.mp (by omega)
        have hnot_pre : ¬ H.Preconnected := fun hpre => hv_not_conn ⟨hpre⟩
        unfold SimpleGraph.Preconnected at hnot_pre
        push Not at hnot_pre
        obtain ⟨u₀, w₀, huw_unreach⟩ := hnot_pre
        classical
        let U₀ : Finset V := Finset.univ.filter fun x => ∃ hx : x ≠ v, H.Reachable u₀ ⟨x, hx⟩
        let W₀ : Finset V := Finset.univ.filter fun x => ∃ hx : x ≠ v, ¬ H.Reachable u₀ ⟨x, hx⟩
        have hu₀_mem : u₀.1 ∈ U₀ :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₀.2, SimpleGraph.Reachable.refl u₀⟩
        have hw₀_mem : w₀.1 ∈ W₀ :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, w₀.2, huw_unreach⟩
        have hv_not_U : v ∉ U₀ := by simp [U₀]
        have hv_not_W : v ∉ W₀ := by simp [W₀]
        have hdisj_UW : Disjoint U₀ W₀ := by
          rw [Finset.disjoint_left]
          intro x hxU hxW
          obtain ⟨_, hx1, hr1⟩ := Finset.mem_filter.mp hxU
          obtain ⟨_, _, hr2⟩ := Finset.mem_filter.mp hxW
          exact hr2 hr1
        have hno_cross : ∀ x ∈ U₀, ∀ y ∈ W₀, ¬ G.Adj x y := by
          intro x hxU y hyW hadj
          obtain ⟨_, hx, hrx⟩ := Finset.mem_filter.mp hxU
          obtain ⟨_, hy, hry⟩ := Finset.mem_filter.mp hyW
          have hHadj : H.Adj ⟨x, hx⟩ ⟨y, hy⟩ := hadj
          exact hry (hrx.trans hHadj.reachable)
        have hpart : ∀ x : V, x = v ∨ x ∈ U₀ ∨ x ∈ W₀ := by
          intro x
          by_cases hxv : x = v
          · exact Or.inl hxv
          · by_cases hr : H.Reachable u₀ ⟨x, hxv⟩
            · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxv, hr⟩))
            · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxv, hr⟩))
        let V₁ : Finset V := insert v U₀
        let V₂ : Finset V := insert v W₀
        have hcard_union : U₀.card + W₀.card + 1 = n' + 3 := by
          have huniv : insert v (U₀ ∪ W₀) = Finset.univ := by
            ext x
            simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_univ, iff_true]
            exact hpart x
          have hv_not_UW : v ∉ U₀ ∪ W₀ := by
            simp [hv_not_U, hv_not_W]
          have h1 : (insert v (U₀ ∪ W₀)).card = n' + 3 := by
            rw [huniv, Finset.card_univ, hcard]
          rw [Finset.card_insert_of_notMem hv_not_UW,
            Finset.card_union_of_disjoint hdisj_UW] at h1
          omega
        have hU_pos : 0 < U₀.card := Finset.card_pos.mpr ⟨u₀.1, hu₀_mem⟩
        have hW_pos : 0 < W₀.card := Finset.card_pos.mpr ⟨w₀.1, hw₀_mem⟩
        have hV₁_card : Fintype.card {x : V // x ∈ V₁} = U₀.card + 1 := by
          rw [Fintype.card_coe, Finset.card_insert_of_notMem hv_not_U]
        have hV₂_card : Fintype.card {x : V // x ∈ V₂} = W₀.card + 1 := by
          rw [Fintype.card_coe, Finset.card_insert_of_notMem hv_not_W]
        have hV₁_lt : Fintype.card {x : V // x ∈ V₁} < n' + 3 := by omega
        have hV₂_lt : Fintype.card {x : V // x ∈ V₂} < n' + 3 := by omega
        let G₁ : SimpleGraph {x : V // x ∈ V₁} := G.induce (V₁ : Set V)
        let G₂ : SimpleGraph {x : V // x ∈ V₂} := G.induce (V₂ : Set V)
        -- Helper proving `G.induce (insert v A)` is connected when `A, B` partition `V \ {v}` with no `A-B` edges
        have hind_conn :
            ∀ (A B : Finset V),
              (∀ x : V, x = v ∨ x ∈ A ∨ x ∈ B) →
              (∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) →
              (G.induce ((insert v A : Finset V) : Set V)).Connected := by
          intro A B hcov hnoAB
          let S : Finset V := insert v A
          let GS : SimpleGraph {x : V // x ∈ S} := G.induce (S : Set V)
          have hvS : v ∈ S := Finset.mem_insert_self v A
          have hreach_v : ∀ {y z : V} (p : G.Walk y z),
              ∀ (hy : y ∈ S), z = v → GS.Reachable ⟨y, hy⟩ ⟨v, hvS⟩ := by
            intro y z p
            induction p with
            | nil =>
              intro hy hzv
              subst hzv
              exact SimpleGraph.Reachable.refl _
            | @cons y y' z hadj p' ihp =>
              intro hy hzv
              by_cases hyv : y = v
              · subst hyv; exact SimpleGraph.Reachable.refl _
              · have hyA : y ∈ A := by
                  rcases Finset.mem_insert.mp hy with rfl | hA
                  · exact (hyv rfl).elim
                  · exact hA
                have hy'S : y' ∈ S := by
                  rcases hcov y' with rfl | hA' | hB'
                  · exact hvS
                  · exact Finset.mem_insert_of_mem hA'
                  · exact (hnoAB y hyA y' hB' hadj).elim
                have hGS_adj : GS.Adj ⟨y, hy⟩ ⟨y', hy'S⟩ := hadj
                exact hGS_adj.reachable.trans (ihp hy'S hzv)
          have : Nonempty {x : V // x ∈ S} := ⟨⟨v, hvS⟩⟩
          exact ⟨fun a b =>
            (hreach_v (hc a.1 v).some a.2 rfl).trans (hreach_v (hc b.1 v).some b.2 rfl).symm⟩
        have hG₁c : G₁.Connected := hind_conn U₀ W₀ hpart hno_cross
        have hG₂c : G₂.Connected :=
          hind_conn W₀ U₀
            (fun x => by rcases hpart x with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h))
            (fun x hx y hy hadj => hno_cross y hy x hx hadj.symm)
        -- Gram representation and orthogonal projection onto `span(z '' W₀)`
        obtain ⟨z, hz⟩ := exists_gram_vectors hPSD'
        let EW : Submodule ℝ (EuclideanSpace ℝ V) := Submodule.span ℝ (z '' (W₀ : Set V))
        have : CompleteSpace EW := FiniteDimensional.completeSpace ℝ EW
        obtain ⟨pW, hpW_mem, hqU_orth⟩ :=
          Submodule.HasOrthogonalProjection.exists_orthogonal (K := EW) (z v)
        let qU : EuclideanSpace ℝ V := z v - pW
        have hqU_add_pW : qU + pW = z v := sub_add_cancel (z v) pW
        have hUW_orth : ∀ x ∈ U₀, ∀ y ∈ W₀, inner ℝ (z x) (z y) = 0 := by
          intro x hx y hy
          rw [hz]
          have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hdisj_UW hx (h ▸ hy)
          exact hZero' x y hxy (hno_cross x hx y hy)
        have hzU_orth_EW : ∀ x ∈ U₀, z x ∈ EWᗮ := by
          intro x hx
          rw [Submodule.mem_orthogonal]
          intro u hu
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
          · rintro _ ⟨y, hyW, rfl⟩
            rw [real_inner_comm]
            exact hUW_orth x hx y hyW
          · simp
          · intro a b _ _ ha hb; rw [inner_add_left, ha, hb, add_zero]
          · intro c a _ ha; rw [real_inner_smul_left, ha, mul_zero]
        have hpW_orth_U : ∀ x ∈ U₀, inner ℝ (z x) pW = 0 := by
          intro x hx
          rw [real_inner_comm]
          exact (EW.mem_orthogonal (z x)).mp (hzU_orth_EW x hx) pW hpW_mem
        have hqU_orth_W : ∀ y ∈ W₀, inner ℝ (z y) qU = 0 := by
          intro y hy
          have hzy : z y ∈ EW := Submodule.subset_span ⟨y, hy, rfl⟩
          exact (EW.mem_orthogonal qU).mp hqU_orth (z y) hzy
        have hpW_orth_qU : inner ℝ pW qU = 0 :=
          (EW.mem_orthogonal qU).mp hqU_orth pW hpW_mem
        have hqU_inner_U : ∀ x ∈ U₀, inner ℝ (z x) qU = M' x v := by
          intro x hx
          change inner ℝ (z x) (z v - pW) = M' x v
          rw [inner_sub_right, hpW_orth_U x hx, sub_zero, hz]
        have hpW_inner_W : ∀ y ∈ W₀, inner ℝ (z y) pW = M' y v := by
          intro y hy
          have : pW = z v - qU := by simp [qU]
          rw [this, inner_sub_right, hqU_orth_W y hy, sub_zero, hz]
        have hpyth : inner ℝ qU qU + inner ℝ pW pW = M' v v := by
          have hqp : inner ℝ qU pW = 0 := by rw [real_inner_comm, hpW_orth_qU]
          rw [← hz v v, ← hqU_add_pW, inner_add_left, inner_add_right, inner_add_right,
            hpW_orth_qU, hqp]
          ring
        let z₁ : {x : V // x ∈ V₁} → EuclideanSpace ℝ V :=
          fun x => if x.1 = v then qU else z x.1
        let z₂ : {x : V // x ∈ V₂} → EuclideanSpace ℝ V :=
          fun x => if x.1 = v then pW else z x.1
        let M₁ : Matrix {x : V // x ∈ V₁} {x : V // x ∈ V₁} ℝ :=
          Matrix.of fun i j => inner ℝ (z₁ i) (z₁ j)
        let M₂ : Matrix {x : V // x ∈ V₂} {x : V // x ∈ V₂} ℝ :=
          Matrix.of fun i j => inner ℝ (z₂ i) (z₂ j)
        have hM₁_PSD : M₁.PosSemidef := posSemidef_of_gram z₁
        have hM₂_PSD : M₂.PosSemidef := posSemidef_of_gram z₂
        have hM₁_off : ∀ (i j : {x : V // x ∈ V₁}), ¬ (i.1 = v ∧ j.1 = v) → M₁ i j = M' i.1 j.1 := by
          intro i j hnot
          simp only [M₁, z₁]
          change inner ℝ (if i.1 = v then qU else z i.1) (if j.1 = v then qU else z j.1) = M' i.1 j.1
          by_cases hiv : i.1 = v
          · have hjv : j.1 ≠ v := fun h => hnot ⟨hiv, h⟩
            have hjU : j.1 ∈ U₀ := by
              rcases Finset.mem_insert.mp j.2 with h | h
              · exact (hjv h).elim
              · exact h
            simp only [hiv, hjv, ↓reduceIte]
            rw [real_inner_comm, hqU_inner_U j.1 hjU, symm_of_posSemidef_real hPSD']
          · have hiU : i.1 ∈ U₀ := by
              rcases Finset.mem_insert.mp i.2 with h | h
              · exact (hiv h).elim
              · exact h
            by_cases hjv : j.1 = v
            · simp only [hiv, hjv, ↓reduceIte]
              exact hqU_inner_U i.1 hiU
            · simp only [hiv, hjv, ↓reduceIte]
              exact hz i.1 j.1
        have hM₂_off : ∀ (i j : {x : V // x ∈ V₂}), ¬ (i.1 = v ∧ j.1 = v) → M₂ i j = M' i.1 j.1 := by
          intro i j hnot
          simp only [M₂, z₂]
          change inner ℝ (if i.1 = v then pW else z i.1) (if j.1 = v then pW else z j.1) = M' i.1 j.1
          by_cases hiv : i.1 = v
          · have hjv : j.1 ≠ v := fun h => hnot ⟨hiv, h⟩
            have hjW : j.1 ∈ W₀ := by
              rcases Finset.mem_insert.mp j.2 with h | h
              · exact (hjv h).elim
              · exact h
            simp only [hiv, hjv, ↓reduceIte]
            rw [real_inner_comm, hpW_inner_W j.1 hjW, symm_of_posSemidef_real hPSD']
          · have hiW : i.1 ∈ W₀ := by
              rcases Finset.mem_insert.mp i.2 with h | h
              · exact (hiv h).elim
              · exact h
            by_cases hjv : j.1 = v
            · simp only [hiv, hjv, ↓reduceIte]
              exact hpW_inner_W i.1 hiW
            · simp only [hiv, hjv, ↓reduceIte]
              exact hz i.1 j.1
        have hM₁_NN : ∀ i j, 0 ≤ M₁ i j := by
          intro i j
          by_cases hvv : i.1 = v ∧ j.1 = v
          · have hij : i = j := Subtype.ext (hvv.1.trans hvv.2.symm)
            subst hij
            exact hM₁_PSD.diag_nonneg
          · rw [hM₁_off i j hvv]; exact hNN' i.1 j.1
        have hM₂_NN : ∀ i j, 0 ≤ M₂ i j := by
          intro i j
          by_cases hvv : i.1 = v ∧ j.1 = v
          · have hij : i = j := Subtype.ext (hvv.1.trans hvv.2.symm)
            subst hij
            exact hM₂_PSD.diag_nonneg
          · rw [hM₂_off i j hvv]; exact hNN' i.1 j.1
        -- Partition helper for double sums over `V₁ × V₁` and `V₂ × V₂`
        have hdouble_split :
            ∀ (f : V → V → ℝ) (hf_cross1 : ∀ x ∈ U₀, ∀ y ∈ W₀, f x y = 0)
              (hf_cross2 : ∀ x ∈ W₀, ∀ y ∈ U₀, f x y = 0),
              (∑ i : {x // x ∈ V₁}, ∑ j : {x // x ∈ V₁}, f i.1 j.1) +
                (∑ i : {x // x ∈ V₂}, ∑ j : {x // x ∈ V₂}, f i.1 j.1) =
              (∑ x : V, ∑ y : V, f x y) + f v v := by
          intro f hfc1 hfc2
          simp_rw [Finset.univ_eq_attach]
          rw [Finset.sum_attach V₁ (fun a => ∑ j ∈ V₁.attach, f a j.1),
            Finset.sum_attach V₂ (fun a => ∑ j ∈ V₂.attach, f a j.1)]
          simp_rw [Finset.sum_attach V₁, Finset.sum_attach V₂]
          have huniv : Finset.univ = insert v (U₀ ∪ W₀) := by
            ext x
            simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, true_iff]
            exact hpart x
          have hv_not_UW : v ∉ U₀ ∪ W₀ := by simp [hv_not_U, hv_not_W]
          have hsumV : ∀ g : V → ℝ, ∑ x : V, g x = g v + ∑ x ∈ U₀, g x + ∑ x ∈ W₀, g x := by
            intro g
            rw [huniv, Finset.sum_insert hv_not_UW, Finset.sum_union hdisj_UW, add_assoc]
          have hsumV₁ : ∀ g : V → ℝ, ∑ x ∈ V₁, g x = g v + ∑ x ∈ U₀, g x :=
            fun g => Finset.sum_insert hv_not_U
          have hsumV₂ : ∀ g : V → ℝ, ∑ x ∈ V₂, g x = g v + ∑ x ∈ W₀, g x :=
            fun g => Finset.sum_insert hv_not_W
          have hc1 : ∑ x ∈ U₀, ∑ y ∈ W₀, f x y = 0 :=
            Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => hfc1 x hx y hy
          have hc2 : ∑ x ∈ W₀, ∑ y ∈ U₀, f x y = 0 :=
            Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => hfc2 x hx y hy
          have h1 : ∑ x ∈ V₁, ∑ y ∈ V₁, f x y =
              f v v + (∑ y ∈ U₀, f v y) + (∑ x ∈ U₀, f x v) + ∑ x ∈ U₀, ∑ y ∈ U₀, f x y := by
            rw [hsumV₁, hsumV₁]
            have hinner : ∑ x ∈ U₀, ∑ y ∈ V₁, f x y =
                (∑ x ∈ U₀, f x v) + ∑ x ∈ U₀, ∑ y ∈ U₀, f x y := by
              simp_rw [hsumV₁]
              rw [Finset.sum_add_distrib]
            rw [hinner]
            ring
          have h2 : ∑ x ∈ V₂, ∑ y ∈ V₂, f x y =
              f v v + (∑ y ∈ W₀, f v y) + (∑ x ∈ W₀, f x v) + ∑ x ∈ W₀, ∑ y ∈ W₀, f x y := by
            rw [hsumV₂, hsumV₂]
            have hinner : ∑ x ∈ W₀, ∑ y ∈ V₂, f x y =
                (∑ x ∈ W₀, f x v) + ∑ x ∈ W₀, ∑ y ∈ W₀, f x y := by
              simp_rw [hsumV₂]
              rw [Finset.sum_add_distrib]
            rw [hinner]
            ring
          have h3 : ∑ x : V, ∑ y : V, f x y =
              f v v + (∑ y ∈ U₀, f v y) + (∑ y ∈ W₀, f v y) +
                ((∑ x ∈ U₀, f x v) + (∑ x ∈ U₀, ∑ y ∈ U₀, f x y)) +
                ((∑ x ∈ W₀, f x v) + (∑ x ∈ W₀, ∑ y ∈ W₀, f x y)) := by
            rw [hsumV (fun x => ∑ y : V, f x y), hsumV (fun y => f v y)]
            have hU : ∑ x ∈ U₀, ∑ y : V, f x y =
                (∑ x ∈ U₀, f x v) + (∑ x ∈ U₀, ∑ y ∈ U₀, f x y) := by
              simp_rw [hsumV]
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hc1, add_zero]
            have hW : ∑ x ∈ W₀, ∑ y : V, f x y =
                (∑ x ∈ W₀, f x v) + (∑ x ∈ W₀, ∑ y ∈ W₀, f x y) := by
              simp_rw [hsumV]
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hc2, add_zero]
            rw [hU, hW]
          rw [h1, h2, h3]
          ring
        have hS_split : orderedEdgeRootSum G₁ M₁ + orderedEdgeRootSum G₂ M₂ =
            orderedEdgeRootSum G M' := by
          have h1 : orderedEdgeRootSum G₁ M₁ =
              ∑ i : {x // x ∈ V₁}, ∑ j : {x // x ∈ V₁},
                if G.Adj i.1 j.1 then Real.sqrt (M' i.1 j.1) else 0 := by
            unfold orderedEdgeRootSum
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            change (if G.Adj i.1 j.1 then Real.sqrt (M₁ i j) else 0) = _
            split_ifs with hadj
            · rw [hM₁_off i j (fun ⟨h1, h2⟩ => G.ne_of_adj hadj (h1.trans h2.symm))]
            · rfl
          have h2 : orderedEdgeRootSum G₂ M₂ =
              ∑ i : {x // x ∈ V₂}, ∑ j : {x // x ∈ V₂},
                if G.Adj i.1 j.1 then Real.sqrt (M' i.1 j.1) else 0 := by
            unfold orderedEdgeRootSum
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            change (if G.Adj i.1 j.1 then Real.sqrt (M₂ i j) else 0) = _
            split_ifs with hadj
            · rw [hM₂_off i j (fun ⟨h1, h2⟩ => G.ne_of_adj hadj (h1.trans h2.symm))]
            · rfl
          rw [h1, h2]
          have hd := hdouble_split (fun x y => if G.Adj x y then Real.sqrt (M' x y) else 0)
            (fun x hx y hy => by simp [hno_cross x hx y hy])
            (fun x hx y hy => by
              have hna : ¬ G.Adj x y := fun h => hno_cross y hy x hx h.symm
              simp [hna])
          simp only [SimpleGraph.irrefl G, ↓reduceIte, add_zero] at hd
          exact hd
        have hq_split : qParam G₁ + qParam G₂ = qParam G := by
          unfold qParam
          rw [sum_degree_eq_sum_adj G₁, sum_degree_eq_sum_adj G₂, sum_degree_eq_sum_adj G,
            hV₁_card, hV₂_card, hcard]
          have hd := hdouble_split (fun x y => if G.Adj x y then (1 : ℝ) else 0)
            (fun x hx y hy => by simp [hno_cross x hx y hy])
            (fun x hx y hy => by
              have hna : ¬ G.Adj x y := fun h => hno_cross y hy x hx h.symm
              simp [hna])
          simp only [SimpleGraph.irrefl G, ↓reduceIte, add_zero] at hd
          have hcast : ((U₀.card + 1 : ℕ) : ℝ) + ((W₀.card + 1 : ℕ) : ℝ) =
              ((n' + 3 : ℕ) : ℝ) + 1 := by
            exact_mod_cast (by omega : (U₀.card + 1) + (W₀.card + 1) = (n' + 3) + 1)
          change (∑ i : {x // x ∈ V₁}, ∑ j : {x // x ∈ V₁}, if G.Adj i.1 j.1 then (1 : ℝ) else 0) -
              ((U₀.card + 1 : ℕ) : ℝ) + 1 +
              ((∑ i : {x // x ∈ V₂}, ∑ j : {x // x ∈ V₂}, if G.Adj i.1 j.1 then (1 : ℝ) else 0) -
              ((W₀.card + 1 : ℕ) : ℝ) + 1) = _
          linarith
        have hT_split : entrySum M₁ + entrySum M₂ = entrySum M' := by
          let hv₁ : {x : V // x ∈ V₁} := ⟨v, Finset.mem_insert_self v U₀⟩
          let hv₂ : {x : V // x ∈ V₂} := ⟨v, Finset.mem_insert_self v W₀⟩
          have h1 : entrySum M₁ =
              (∑ i : {x // x ∈ V₁}, ∑ j : {x // x ∈ V₁}, M' i.1 j.1) - M' v v + M₁ hv₁ hv₁ := by
            unfold entrySum
            have hdiff : ∀ (i j : {x // x ∈ V₁}),
                M₁ i j - M' i.1 j.1 = if i = hv₁ ∧ j = hv₁ then M₁ hv₁ hv₁ - M' v v else 0 := by
              intro i j
              by_cases hvv : i = hv₁ ∧ j = hv₁
              · rcases hvv with ⟨rfl, rfl⟩; simp [hv₁]
              · simp only [hvv, ↓reduceIte]
                have hvv' : ¬ (i.1 = v ∧ j.1 = v) := fun ⟨h1, h2⟩ =>
                  hvv ⟨Subtype.ext h1, Subtype.ext h2⟩
                rw [hM₁_off i j hvv', sub_self]
            have hsum_diff : ∑ i : {x // x ∈ V₁}, ∑ j : {x // x ∈ V₁}, (M₁ i j - M' i.1 j.1) =
                M₁ hv₁ hv₁ - M' v v := by
              simp_rw [hdiff]
              rw [Finset.sum_eq_single hv₁]
              · rw [Finset.sum_eq_single hv₁]
                · simp
                · intro j _ hj; simp [hj]
                · intro h; exact (h (Finset.mem_univ _)).elim
              · intro i _ hi; refine Finset.sum_eq_zero fun j _ => by simp [hi]
              · intro h; exact (h (Finset.mem_univ _)).elim
            simp only [Finset.sum_sub_distrib] at hsum_diff
            linarith
          have h2 : entrySum M₂ =
              (∑ i : {x // x ∈ V₂}, ∑ j : {x // x ∈ V₂}, M' i.1 j.1) - M' v v + M₂ hv₂ hv₂ := by
            unfold entrySum
            have hdiff : ∀ (i j : {x // x ∈ V₂}),
                M₂ i j - M' i.1 j.1 = if i = hv₂ ∧ j = hv₂ then M₂ hv₂ hv₂ - M' v v else 0 := by
              intro i j
              by_cases hvv : i = hv₂ ∧ j = hv₂
              · rcases hvv with ⟨rfl, rfl⟩; simp [hv₂]
              · simp only [hvv, ↓reduceIte]
                have hvv' : ¬ (i.1 = v ∧ j.1 = v) := fun ⟨h1, h2⟩ =>
                  hvv ⟨Subtype.ext h1, Subtype.ext h2⟩
                rw [hM₂_off i j hvv', sub_self]
            have hsum_diff : ∑ i : {x // x ∈ V₂}, ∑ j : {x // x ∈ V₂}, (M₂ i j - M' i.1 j.1) =
                M₂ hv₂ hv₂ - M' v v := by
              simp_rw [hdiff]
              rw [Finset.sum_eq_single hv₂]
              · rw [Finset.sum_eq_single hv₂]
                · simp
                · intro j _ hj; simp [hj]
                · intro h; exact (h (Finset.mem_univ _)).elim
              · intro i _ hi; refine Finset.sum_eq_zero fun j _ => by simp [hi]
              · intro h; exact (h (Finset.mem_univ _)).elim
            simp only [Finset.sum_sub_distrib] at hsum_diff
            linarith
          have hdiag_sum : M₁ hv₁ hv₁ + M₂ hv₂ hv₂ = M' v v := by
            simpa [M₁, M₂, z₁, z₂, hv₁, hv₂] using hpyth
          have hd := hdouble_split (fun x y => M' x y)
            (fun x hx y hy => hZero' x y (fun h => Finset.disjoint_left.mp hdisj_UW hx (h ▸ hy)) (hno_cross x hx y hy))
            (fun x hx y hy => hZero' x y (fun h => Finset.disjoint_left.mp hdisj_UW hy (h ▸ hx)) (fun h => hno_cross y hy x hx h.symm))
          unfold entrySum at *
          linarith
        -- Apply induction hypothesis to `(G₁, M₁)` and `(G₂, M₂)`
        have ih₁ := ih _ hV₁_lt _ rfl G₁ hG₁c M₁ hM₁_PSD hM₁_NN
        have ih₂ := ih _ hV₂_lt _ rfl G₂ hG₂c M₂ hM₂_PSD hM₂_NN
        have hq₁ : 0 ≤ qParam G₁ := hq_nonneg_of_lt _ hV₁_lt G₁ hG₁c
        have hq₂ : 0 ≤ qParam G₂ := hq_nonneg_of_lt _ hV₂_lt G₂ hG₂c
        have hT₁ : 0 ≤ entrySum M₁ := entrySum_nonneg hM₁_NN
        have hT₂ : 0 ≤ entrySum M₂ := entrySum_nonneg hM₂_NN
        have hS₁_le : orderedEdgeRootSum G₁ M₁ ≤ Real.sqrt (qParam G₁) * Real.sqrt (entrySum M₁) := by
          rw [← Real.sqrt_mul hq₁, ← Real.sqrt_sq (orderedEdgeRootSum_nonneg G₁ M₁)]
          exact Real.sqrt_le_sqrt ih₁
        have hS₂_le : orderedEdgeRootSum G₂ M₂ ≤ Real.sqrt (qParam G₂) * Real.sqrt (entrySum M₂) := by
          rw [← Real.sqrt_mul hq₂, ← Real.sqrt_sq (orderedEdgeRootSum_nonneg G₂ M₂)]
          exact Real.sqrt_le_sqrt ih₂
        have hS_nonneg := orderedEdgeRootSum_nonneg G M'
        have hsum_le : orderedEdgeRootSum G M' ≤
            Real.sqrt (qParam G₁) * Real.sqrt (entrySum M₁) +
              Real.sqrt (qParam G₂) * Real.sqrt (entrySum M₂) := by
          linarith
        have hsq_le : (orderedEdgeRootSum G M') ^ 2 ≤
            (Real.sqrt (qParam G₁) * Real.sqrt (entrySum M₁) +
              Real.sqrt (qParam G₂) * Real.sqrt (entrySum M₂)) ^ 2 :=
          pow_le_pow_left₀ hS_nonneg hsum_le 2
        have hcs : (Real.sqrt (qParam G₁) * Real.sqrt (entrySum M₁) +
              Real.sqrt (qParam G₂) * Real.sqrt (entrySum M₂)) ^ 2 ≤
            (qParam G₁ + qParam G₂) * (entrySum M₁ + entrySum M₂) := by
          have hdiff_nn : 0 ≤ (Real.sqrt (qParam G₁) * Real.sqrt (entrySum M₂) -
              Real.sqrt (qParam G₂) * Real.sqrt (entrySum M₁)) ^ 2 := sq_nonneg _
          have hsq1 := Real.sq_sqrt hq₁
          have hsq2 := Real.sq_sqrt hq₂
          have hsq3 := Real.sq_sqrt hT₁
          have hsq4 := Real.sq_sqrt hT₂
          nlinarith
        rw [hq_split, hT_split] at hcs
        exact hsq_le.trans hcs
      · -- No-cut-vertex case: for every `v : V`, `G - v` is connected!
        push Not at hcut
        let Gv : ∀ v : V, SimpleGraph {u : V // u ≠ v} := fun v => G.induce {u : V | u ≠ v}
        let Mv : ∀ v : V, Matrix {u : V // u ≠ v} {u : V // u ≠ v} ℝ :=
          fun v => M'.submatrix Subtype.val Subtype.val
        have hGv_card : ∀ v : V, Fintype.card {u : V // u ≠ v} = n' + 2 := by
          intro v
          have heq : Fintype.card {u : V // u ≠ v} = (Finset.univ.erase v).card := by
            rw [← Fintype.card_coe]
            exact Fintype.card_congr (Equiv.subtypeEquivRight fun x => by simp)
          rw [heq, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]
          omega
        have hGv_lt : ∀ v : V, Fintype.card {u : V // u ≠ v} < n' + 3 := by
          intro v; rw [hGv_card v]; omega
        have hqv_nn : ∀ v : V, 0 ≤ qParam (Gv v) :=
          fun v => hq_nonneg_of_lt _ (hGv_lt v) (Gv v) (hcut v)
        have hTv_nn : ∀ v : V, 0 ≤ entrySum (Mv v) :=
          fun v => entrySum_nonneg (fun i j => hNN' i.1 j.1)
        have hih_v : ∀ v : V, orderedEdgeRootSum (Gv v) (Mv v) ≤
            Real.sqrt (qParam (Gv v)) * Real.sqrt (entrySum (Mv v)) := by
          intro v
          have h0 := ih _ (hGv_lt v) _ rfl (Gv v) (hcut v) (Mv v)
            (hPSD'.submatrix _) (fun i j => hNN' i.1 j.1)
          rw [← Real.sqrt_mul (hqv_nn v),
            ← Real.sqrt_sq (orderedEdgeRootSum_nonneg (Gv v) (Mv v))]
          exact Real.sqrt_le_sqrt h0
        -- Helper converting `∑ i : {u // u ≠ v}, ∑ j : {u // u ≠ v}, g i.1 j.1`
        have hsub_double : ∀ (v : V) (g : V → V → ℝ),
            (∑ i : {u : V // u ≠ v}, ∑ j : {u : V // u ≠ v}, g i.1 j.1) =
              ∑ x : V, ∑ y : V, if x ≠ v ∧ y ≠ v then g x y else 0 := by
          intro v g
          classical
          let Sv : Finset V := Finset.univ.filter (· ≠ v)
          have h1 : (∑ i : {u : V // u ≠ v}, ∑ j : {u : V // u ≠ v}, g i.1 j.1) =
              ∑ x ∈ Sv, ∑ y ∈ Sv, g x y := by
            trans ∑ i ∈ Sv.attach, ∑ j ∈ Sv.attach, g i.1 j.1
            · refine Fintype.sum_equiv
                (Equiv.subtypeEquivRight fun x => by simp [Sv]) _ _ fun i => ?_
              exact Fintype.sum_equiv
                (Equiv.subtypeEquivRight fun y => by simp [Sv]) _ _ fun j => rfl
            · rw [Finset.sum_attach Sv (fun a => ∑ j ∈ Sv.attach, g a j.1)]
              refine Finset.sum_congr rfl fun x _ => Finset.sum_attach Sv (fun y => g x y)
          rw [h1, Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ => ?_
          split_ifs with hxv
          · rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun y _ => by simp [hxv]
          · symm
            refine Finset.sum_eq_zero fun y _ => by simp [hxv]
        -- Helper summing `if x ≠ v ∧ y ≠ v` over `v : V`
        have hcount_v : ∀ x y : V,
            (∑ v : V, if x ≠ v ∧ y ≠ v then (1 : ℝ) else 0) =
              if x = y then ((n' + 2 : ℕ) : ℝ) else ((n' + 1 : ℕ) : ℝ) := by
          intro x y
          by_cases hxy : x = y
          · subst hxy
            simp only [↓reduceIte]
            have hfilt : (Finset.univ.filter fun v : V => x ≠ v ∧ x ≠ v) =
                Finset.univ.erase x := by
              ext v; simp [ne_comm]
            rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_one,
              Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hcard]
            norm_cast
          · simp only [hxy, ↓reduceIte]
            have hfilt : (Finset.univ.filter fun v : V => x ≠ v ∧ y ≠ v) =
                (Finset.univ.erase x).erase y := by
              ext v; simp [ne_comm, and_comm]
            have hy_mem : y ∈ Finset.univ.erase x :=
              Finset.mem_erase.mpr ⟨Ne.symm hxy, Finset.mem_univ y⟩
            rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_one,
              Finset.card_erase_of_mem hy_mem,
              Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hcard]
            norm_cast
        have hsum_over_v : ∀ (g : V → V → ℝ),
            (∑ v : V, ∑ x : V, ∑ y : V, if x ≠ v ∧ y ≠ v then g x y else 0) =
              ((n' + 1 : ℕ) : ℝ) * (∑ x : V, ∑ y : V, g x y) + ∑ x : V, g x x := by
          intro g
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
          have hterm : ∀ x y : V,
              (∑ v : V, if x ≠ v ∧ y ≠ v then g x y else 0) =
                ((n' + 1 : ℕ) : ℝ) * g x y + (if x = y then g x y else 0) := by
            intro x y
            have hc_xy : (∑ v : V, if x ≠ v ∧ y ≠ v then g x y else 0) =
                (∑ v : V, if x ≠ v ∧ y ≠ v then (1 : ℝ) else 0) * g x y := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
            rw [hc_xy, hcount_v x y]
            split_ifs <;> push_cast <;> ring
          simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun x _ => ?_
          simp
        -- 1. Sum of `orderedEdgeRootSum (Gv v) (Mv v)` over `v`
        have hsum_S : ∑ v : V, orderedEdgeRootSum (Gv v) (Mv v) =
            ((n' + 1 : ℕ) : ℝ) * orderedEdgeRootSum G M' := by
          have hv_eq : ∀ v : V, orderedEdgeRootSum (Gv v) (Mv v) =
              ∑ x : V, ∑ y : V,
                if x ≠ v ∧ y ≠ v then (if G.Adj x y then Real.sqrt (M' x y) else 0) else 0 := by
            intro v
            exact hsub_double v (fun x y => if G.Adj x y then Real.sqrt (M' x y) else 0)
          simp_rw [hv_eq]
          rw [hsum_over_v]
          have hdiag0 : ∑ x : V, (if G.Adj x x then Real.sqrt (M' x x) else 0) = 0 := by
            simp
          rw [hdiag0, add_zero]
          rfl
        -- 2. Sum of `qParam (Gv v)` over `v`
        have hsum_q : ∑ v : V, qParam (Gv v) = ((n' + 1 : ℕ) : ℝ) * (qParam G - 1) := by
          have hv_eq : ∀ v : V, qParam (Gv v) =
              (∑ x : V, ∑ y : V,
                if x ≠ v ∧ y ≠ v then (if G.Adj x y then (1 : ℝ) else 0) else 0) -
                ((n' + 2 : ℕ) : ℝ) + 1 := by
            intro v
            unfold qParam
            rw [sum_degree_eq_sum_adj (Gv v), hGv_card v]
            congr 2
            exact hsub_double v (fun x y => if G.Adj x y then (1 : ℝ) else 0)
          simp_rw [hv_eq]
          have hlin : ∑ v : V,
              ((∑ x : V, ∑ y : V,
                if x ≠ v ∧ y ≠ v then (if G.Adj x y then (1 : ℝ) else 0) else 0) -
                ((n' + 2 : ℕ) : ℝ) + 1) =
              (∑ v : V, ∑ x : V, ∑ y : V,
                if x ≠ v ∧ y ≠ v then (if G.Adj x y then (1 : ℝ) else 0) else 0) -
                ((n' + 3 : ℕ) : ℝ) * (((n' + 2 : ℕ) : ℝ) - 1) := by
            simp only [sub_add, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
              hcard, nsmul_eq_mul]
            push_cast
            ring
          rw [hlin, hsum_over_v]
          have hdiag0 : ∑ x : V, (if G.Adj x x then (1 : ℝ) else 0) = 0 := by simp
          rw [hdiag0, add_zero]
          unfold qParam
          rw [sum_degree_eq_sum_adj G, hcard]
          push_cast
          ring
        -- 3. Sum of `entrySum (Mv v)` over `v`, and split `entrySum M' = d₀ + w`
        let d₀ : ℝ := ∑ x : V, M' x x
        let w : ℝ := ∑ x : V, ∑ y : V, if G.Adj x y then M' x y else 0
        have hd₀_nn : 0 ≤ d₀ := Finset.sum_nonneg fun x _ => hNN' x x
        have hw_nn : 0 ≤ w :=
          Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by
            split_ifs; exact hNN' x y; norm_num
        have hT_decomp : entrySum M' = d₀ + w := by
          unfold entrySum d₀ w
          have hrow : ∀ x y : V, M' x y =
              (if x = y then M' x x else 0) + (if G.Adj x y then M' x y else 0) := by
            intro x y
            by_cases hxy : x = y
            · subst hxy; simp
            · simp only [hxy, ↓reduceIte, zero_add]
              by_cases hadj : G.Adj x y
              · simp [hadj]
              · simp [hadj, hZero' x y hxy hadj]
          conv_lhs =>
            arg 2; ext x; arg 2; ext y; rw [hrow x y]
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        have hsum_T : ∑ v : V, entrySum (Mv v) = ((n' + 1 : ℕ) : ℝ) * entrySum M' + d₀ := by
          have hv_eq : ∀ v : V, entrySum (Mv v) =
              ∑ x : V, ∑ y : V, if x ≠ v ∧ y ≠ v then M' x y else 0 :=
            fun v => hsub_double v (fun x y => M' x y)
          simp_rw [hv_eq]
          exact hsum_over_v (fun x y => M' x y)
        -- Averaged IH estimate via Cauchy–Schwarz over `v : V`
        have havg : ((n' + 1 : ℕ) : ℝ) * (orderedEdgeRootSum G M') ^ 2 ≤
            (qParam G - 1) * (((n' + 1 : ℕ) : ℝ) * entrySum M' + d₀) := by
          have h1 : ((n' + 1 : ℕ) : ℝ) * orderedEdgeRootSum G M' ≤
              ∑ v : V, Real.sqrt (qParam (Gv v)) * Real.sqrt (entrySum (Mv v)) := by
            rw [← hsum_S]
            exact Finset.sum_le_sum fun v _ => hih_v v
          have h1_nn : 0 ≤ ((n' + 1 : ℕ) : ℝ) * orderedEdgeRootSum G M' :=
            mul_nonneg (by positivity) (orderedEdgeRootSum_nonneg G M')
          have hsq1 : (((n' + 1 : ℕ) : ℝ) * orderedEdgeRootSum G M') ^ 2 ≤
              (∑ v : V, Real.sqrt (qParam (Gv v)) * Real.sqrt (entrySum (Mv v))) ^ 2 :=
            pow_le_pow_left₀ h1_nn h1 2
          have hcs := sum_mul_sq_le Finset.univ
            (fun v : V => Real.sqrt (qParam (Gv v)))
            (fun v : V => Real.sqrt (entrySum (Mv v)))
          have hsq_q : ∑ v : V, (Real.sqrt (qParam (Gv v))) ^ 2 = ∑ v : V, qParam (Gv v) :=
            Finset.sum_congr rfl fun v _ => Real.sq_sqrt (hqv_nn v)
          have hsq_T : ∑ v : V, (Real.sqrt (entrySum (Mv v))) ^ 2 = ∑ v : V, entrySum (Mv v) :=
            Finset.sum_congr rfl fun v _ => Real.sq_sqrt (hTv_nn v)
          rw [hsq_q, hsq_T, hsum_q, hsum_T] at hcs
          have hcomb := hsq1.trans hcs
          have hn1_pos : (0 : ℝ) < ((n' + 1 : ℕ) : ℝ) := by positivity
          have hrew1 : (((n' + 1 : ℕ) : ℝ) * orderedEdgeRootSum G M') ^ 2 =
              ((n' + 1 : ℕ) : ℝ) * (((n' + 1 : ℕ) : ℝ) * (orderedEdgeRootSum G M') ^ 2) := by
            ring
          have hrew2 : ((n' + 1 : ℕ) : ℝ) * (qParam G - 1) *
                (((n' + 1 : ℕ) : ℝ) * entrySum M' + d₀) =
              ((n' + 1 : ℕ) : ℝ) *
                ((qParam G - 1) * (((n' + 1 : ℕ) : ℝ) * entrySum M' + d₀)) := by
            ring
          rw [hrew1, hrew2] at hcomb
          exact le_of_mul_le_mul_left hcomb hn1_pos
        -- Flat Cauchy–Schwarz estimate over ordered edges
        have hflat : (orderedEdgeRootSum G M') ^ 2 ≤
            (qParam G + ((n' + 2 : ℕ) : ℝ)) * w := by
          let pairs := (Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V)
          let a : V × V → ℝ := fun p => if G.Adj p.1 p.2 then 1 else 0
          let b : V × V → ℝ := fun p => if G.Adj p.1 p.2 then Real.sqrt (M' p.1 p.2) else 0
          have hcs := sum_mul_sq_le pairs a b
          have hLHS : ∑ p ∈ pairs, a p * b p = orderedEdgeRootSum G M' := by
            rw [Finset.sum_product]
            unfold orderedEdgeRootSum
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            simp only [a, b]
            split_ifs <;> ring
          have hA : ∑ p ∈ pairs, a p ^ 2 = qParam G + ((n' + 2 : ℕ) : ℝ) := by
            rw [Finset.sum_product]
            have hdeg : ∑ x : V, ∑ y : V, a (x, y) ^ 2 =
                ∑ x : V, ∑ y : V, if G.Adj x y then (1 : ℝ) else 0 :=
              Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
                simp only [a]; split_ifs <;> norm_num
            rw [hdeg]
            unfold qParam
            rw [sum_degree_eq_sum_adj G, hcard]
            push_cast
            ring
          have hB : ∑ p ∈ pairs, b p ^ 2 = w := by
            rw [Finset.sum_product]
            unfold w
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            simp only [b]
            split_ifs with hadj
            · exact Real.sq_sqrt (hNN' x y)
            · norm_num
          rw [hLHS, hA, hB] at hcs
          exact hcs
        -- Upper bound `qParam G ≤ (n - 1)² = (n' + 2)²` for simple graphs
        have hq_upper : qParam G ≤ ((n' + 2 : ℕ) : ℝ) ^ 2 := by
          unfold qParam
          have hdeg_le : ∀ u : V, (G.degree u : ℝ) ≤ ((n' + 2 : ℕ) : ℝ) := by
            intro u
            have hlt := G.degree_lt_card_verts u
            rw [hcard] at hlt
            exact_mod_cast (by omega : G.degree u ≤ n' + 2)
          have hsum_le : ∑ u : V, (G.degree u : ℝ) ≤
              ((n' + 3 : ℕ) : ℝ) * ((n' + 2 : ℕ) : ℝ) := by
            calc ∑ u : V, (G.degree u : ℝ)
                ≤ ∑ _u : V, ((n' + 2 : ℕ) : ℝ) := Finset.sum_le_sum fun u _ => hdeg_le u
              _ = ((n' + 3 : ℕ) : ℝ) * ((n' + 2 : ℕ) : ℝ) := by
                rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
          rw [hcard]
          push_cast at hsum_le ⊢
          nlinarith
        -- Also `1 ≤ qParam G` from `0 ≤ ∑ v, qParam (Gv v) = (n' + 1) * (qParam G - 1)`
        have hq_ge_one : 1 ≤ qParam G := by
          have h0 : 0 ≤ ∑ v : V, qParam (Gv v) := Finset.sum_nonneg fun v _ => hqv_nn v
          rw [hsum_q] at h0
          have hn1_pos : (0 : ℝ) < ((n' + 1 : ℕ) : ℝ) := by positivity
          have : 0 ≤ qParam G - 1 := nonneg_of_mul_nonneg_right h0 hn1_pos
          linarith
        -- Final split comparing `((n' + 2) : ℝ) * w` with `qParam G * d₀`
        rw [hT_decomp] at havg ⊢
        by_cases hcase : ((n' + 2 : ℕ) : ℝ) * w ≤ qParam G * d₀
        · nlinarith
        · push Not at hcase
          have hn1_pos : (0 : ℝ) < ((n' + 1 : ℕ) : ℝ) := by positivity
          by_cases hq_small : qParam G ≤ ((n' + 2 : ℕ) : ℝ)
          · have hdiff : (qParam G - 1) * (((n' + 1 : ℕ) : ℝ) * (d₀ + w) + d₀) ≤
                ((n' + 1 : ℕ) : ℝ) * (qParam G * (d₀ + w)) := by
              have : 0 ≤ ((n' + 1 : ℕ) : ℝ) * w + (((n' + 2 : ℕ) : ℝ) - qParam G) * d₀ := by
                nlinarith
              push_cast at this havg ⊢
              nlinarith
            exact le_of_mul_le_mul_left (havg.trans hdiff) hn1_pos
          · push Not at hq_small
            have hq_pos : 0 < qParam G := by linarith
            have hprod : 0 ≤ qParam G *
                (((n' + 1 : ℕ) : ℝ) * w - (qParam G - ((n' + 2 : ℕ) : ℝ)) * d₀) := by
              have h1 : (qParam G - ((n' + 2 : ℕ) : ℝ)) * (qParam G * d₀) ≤
                  (qParam G - ((n' + 2 : ℕ) : ℝ)) * (((n' + 2 : ℕ) : ℝ) * w) :=
                mul_le_mul_of_nonneg_left (le_of_lt hcase) (by linarith)
              have h2 : 0 ≤ (((n' + 2 : ℕ) : ℝ) ^ 2 - qParam G) * w :=
                mul_nonneg (by linarith) hw_nn
              push_cast at h1 h2 ⊢
              nlinarith
            have hinner : 0 ≤ ((n' + 1 : ℕ) : ℝ) * w - (qParam G - ((n' + 2 : ℕ) : ℝ)) * d₀ :=
              nonneg_of_mul_nonneg_right hprod hq_pos
            have hdiff : (qParam G - 1) * (((n' + 1 : ℕ) : ℝ) * (d₀ + w) + d₀) ≤
                ((n' + 1 : ℕ) : ℝ) * (qParam G * (d₀ + w)) := by
              push_cast at hinner ⊢
              nlinarith
            exact le_of_mul_le_mul_left (havg.trans hdiff) hn1_pos

/-- **Theorem (Doubly Nonnegative Edge-Root Inequality)**:
For every connected simple graph `G : SimpleGraph V` on a `Fintype V` (`V : Type`) and every
doubly nonnegative matrix `M : Matrix V V ℝ`,
`4 * (∑ e ∈ G.edgeFinset, √(M_e))² ≤ (2 |E(G)| - |V| + 1) * ∑_{u, v} M u v`. -/
theorem doublyNonnegative_edgeRoot_sq_le {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (M : Matrix V V ℝ) (hPSD : M.PosSemidef) (hNN : ∀ u v, 0 ≤ M u v) :
    4 * (∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v => Real.sqrt (M u v),
          fun u v => congrArg Real.sqrt (symm_of_posSemidef_real hPSD u v)⟩ e) ^ 2 ≤
      (2 * (G.edgeFinset.card : ℝ) - (Fintype.card V : ℝ) + 1) *
        (∑ u : V, ∑ v : V, M u v) := by
  have hord := sum_adj_ordered_eq_two_mul_sum_edgeFinset G
    (fun u v => Real.sqrt (M u v))
    (fun u v => congrArg Real.sqrt (symm_of_posSemidef_real hPSD u v))
  have hcore := orderedEdgeRootSum_sq_le_core (Fintype.card V) V rfl G hc M hPSD hNN
  unfold orderedEdgeRootSum entrySum at hcore
  rw [hord, qParam_eq_two_mul_edges] at hcore
  linarith [hcore]

end DoublyNonnegative

/-! ### Schur Product Closure & Unconditional Square-Energy Theorem (`min(s⁺, s⁻) ≥ n - 1`) -/

section SquareEnergy

/-- Fourfold Fubini helper swapping `(i, j)` with `(k, l)`. -/
lemma sum_four_swap {α β : Type*} [Fintype α] [Fintype β] (f : α → α → β → β → ℝ) :
    (∑ i : α, ∑ j : α, ∑ k : β, ∑ l : β, f i j k l) =
      ∑ k : β, ∑ l : β, ∑ i : α, ∑ j : α, f i j k l := by
  trans ∑ i : α, ∑ k : β, ∑ j : α, ∑ l : β, f i j k l
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
  trans ∑ k : β, ∑ i : α, ∑ j : α, ∑ l : β, f i j k l
  · exact Finset.sum_comm
  trans ∑ k : β, ∑ i : α, ∑ l : β, ∑ j : α, f i j k l
  · refine Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun i _ => Finset.sum_comm
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_comm

/-- If `X = ∑ k, w k • u_k u_kᵀ` is a real spectral matrix, then its Hadamard square `X ⊙ X`
is positive semidefinite: `vᵀ (X ⊙ X) v = ∑_{k, l} (w k * w l) (∑_i v_i u_{k,i} u_{l,i})²`
whenever all weights `w k ≥ 0`! -/
lemma posSemidef_hadamard_sq_of_nonneg_weights {n : ℕ}
    (w : Fin n → ℝ) (hw : ∀ k, 0 ≤ w k) (u : Fin n → Fin n → ℝ) :
    (Matrix.of fun i j : Fin n =>
      (∑ k : Fin n, w k * u k i * u k j) ^ 2).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun x => ?_)
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    simp [mul_comm, mul_left_comm]
  · rw [star_trivial]
    have hquad :
        x ⬝ᵥ ((Matrix.of fun i j : Fin n =>
          (∑ k : Fin n, w k * u k i * u k j) ^ 2) *ᵥ x) =
        ∑ k : Fin n, ∑ l : Fin n,
          (w k * w l) * (∑ i : Fin n, x i * u k i * u l i) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec]
      have hentry : ∀ i j : Fin n,
          x i * (((∑ k : Fin n, w k * u k i * u k j) ^ 2) * x j) =
          ∑ k : Fin n, ∑ l : Fin n,
            (w k * w l) * ((x i * u k i * u l i) * (x j * u k j * u l j)) := by
        intro i j
        rw [sq, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
      have hsum_ij :
          (∑ i : Fin n, x i * ∑ j : Fin n, (∑ k : Fin n, w k * u k i * u k j) ^ 2 * x j) =
          ∑ i : Fin n, ∑ j : Fin n,
            ∑ k : Fin n, ∑ l : Fin n,
              (w k * w l) * ((x i * u k i * u l i) * (x j * u k j * u l j)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => hentry i j
      change (∑ i : Fin n, x i * ∑ j : Fin n, (∑ k : Fin n, w k * u k i * u k j) ^ 2 * x j) = _
      rw [hsum_ij, sum_four_swap]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      have hpull : ∀ i : Fin n,
          ∑ j : Fin n, (w k * w l) * ((x i * u k i * u l i) * (x j * u k j * u l j)) =
          (w k * w l) * ((x i * u k i * u l i) * ∑ j : Fin n, (x j * u k j * u l j)) := by
        intro i
        rw [← Finset.mul_sum, ← Finset.mul_sum]
      simp_rw [hpull]
      rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
    rw [hquad]
    exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ =>
      mul_nonneg (mul_nonneg (hw k) (hw l)) (sq_nonneg _)

/-- General spectral upper bound via the doubly nonnegative cone:
if `w : Fin n → ℝ` satisfies `w ≥ 0` and `∑_k w_k² ≤ ∑_k (adjEig G k) * w_k`, then
`∑_k w_k² ≤ 2 |E(G)| - n + 1`. -/
lemma sum_sq_le_qParam_of_spectral_weights {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hc : G.Connected) (w : Fin n → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hinner : ∑ k : Fin n, w k ^ 2 ≤ ∑ k : Fin n, adjEig G k * w k) :
    ∑ k : Fin n, w k ^ 2 ≤ 2 * (G.edgeFinset.card : ℝ) - (n : ℝ) + 1 := by
  let u : Fin n → Fin n → ℝ := fun k i => (adjEigvec G k).ofLp i
  let X : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => ∑ k : Fin n, w k * u k i * u k j
  let M : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => (X i j) ^ 2
  have hM_PSD : M.PosSemidef := posSemidef_hadamard_sq_of_nonneg_weights w hw u
  have hM_NN : ∀ i j, 0 ≤ M i j := fun i j => sq_nonneg _
  have hcore := orderedEdgeRootSum_sq_le_core n (Fin n) (Fintype.card_fin n) G hc M hM_PSD hM_NN
  rw [qParam_eq_two_mul_edges, Fintype.card_fin] at hcore
  have hT : entrySum M = ∑ k : Fin n, w k ^ 2 := by
    change (∑ i : Fin n, ∑ j : Fin n, (∑ k : Fin n, w k * u k i * u k j) ^ 2) = _
    have hexp : ∀ i j : Fin n,
        (∑ k : Fin n, w k * u k i * u k j) ^ 2 =
        ∑ k : Fin n, ∑ l : Fin n, (w k * w l) * (u k i * u l i) * (u k j * u l j) := by
      intro i j
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    simp_rw [hexp]
    rw [sum_four_swap]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpull_l : ∀ l : Fin n,
        (∑ i : Fin n, ∑ j : Fin n, (w k * w l) * (u k i * u l i) * (u k j * u l j)) =
        (w k * w l) * (∑ i : Fin n, u k i * u l i) * (∑ j : Fin n, u k j * u l j) := by
      intro l
      have hrow_i : ∀ i : Fin n,
          ∑ j : Fin n, (w k * w l) * (u k i * u l i) * (u k j * u l j) =
          ((w k * w l) * (u k i * u l i)) * ∑ j : Fin n, u k j * u l j :=
        fun i => (Finset.mul_sum _ _ _).symm
      simp_rw [hrow_i]
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    simp_rw [hpull_l]
    rw [Finset.sum_eq_single k]
    · have hkk : ∑ i : Fin n, u k i * u k i = 1 := by
        simpa [u, dotProduct] using adjEigvec_dotProduct G k k
      rw [hkk]; ring
    · intro l _ hlk
      have hkl : ∑ i : Fin n, u k i * u l i = 0 := by
        have h := adjEigvec_dotProduct G k l
        split_ifs at h with heq
        · exact (hlk heq.symm).elim
        · simpa [u, dotProduct] using h
      rw [hkl]; ring
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  have hAX : (∑ i : Fin n, ∑ j : Fin n, G.adjMatrix ℝ i j * X i j) =
      ∑ k : Fin n, adjEig G k * w k := by
    simp_rw [adjMatrix_spectral_decomp G]
    have hprod : ∀ i j : Fin n,
        (∑ k : Fin n, adjEig G k * u k i * u k j) * (∑ l : Fin n, w l * u l i * u l j) =
        ∑ k : Fin n, ∑ l : Fin n,
          (adjEig G k * w l) * (u k i * u l i) * (u k j * u l j) := by
      intro i j
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    change (∑ i : Fin n, ∑ j : Fin n,
        (∑ k : Fin n, adjEig G k * u k i * u k j) * (∑ l : Fin n, w l * u l i * u l j)) = _
    simp_rw [hprod]
    rw [sum_four_swap]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpull_l : ∀ l : Fin n,
        (∑ i : Fin n, ∑ j : Fin n, (adjEig G k * w l) * (u k i * u l i) * (u k j * u l j)) =
        (adjEig G k * w l) * (∑ i : Fin n, u k i * u l i) * (∑ j : Fin n, u k j * u l j) := by
      intro l
      have hrow_i : ∀ i : Fin n,
          ∑ j : Fin n, (adjEig G k * w l) * (u k i * u l i) * (u k j * u l j) =
          ((adjEig G k * w l) * (u k i * u l i)) * ∑ j : Fin n, u k j * u l j :=
        fun i => (Finset.mul_sum _ _ _).symm
      simp_rw [hrow_i]
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    simp_rw [hpull_l]
    rw [Finset.sum_eq_single k]
    · have hkk : ∑ i : Fin n, u k i * u k i = 1 := by
        simpa [u, dotProduct] using adjEigvec_dotProduct G k k
      rw [hkk]; ring
    · intro l _ hlk
      have hkl : ∑ i : Fin n, u k i * u l i = 0 := by
        have h := adjEigvec_dotProduct G k l
        split_ifs at h with heq
        · exact (hlk heq.symm).elim
        · simpa [u, dotProduct] using h
      rw [hkl]; ring
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  have hS_ge : ∑ k : Fin n, w k ^ 2 ≤ orderedEdgeRootSum G M := by
    refine hinner.trans ?_
    rw [← hAX]
    unfold orderedEdgeRootSum
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    change G.adjMatrix ℝ i j * X i j ≤ if G.Adj i j then Real.sqrt ((X i j) ^ 2) else 0
    rw [SimpleGraph.adjMatrix_apply, Real.sqrt_sq_eq_abs]
    split_ifs with hadj
    · rw [one_mul]; exact le_abs_self (X i j)
    · simp
  rw [hT] at hcore
  by_cases hsum0 : ∑ k : Fin n, w k ^ 2 = 0
  · rw [hsum0]
    let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ => 1
    have hJ := orderedEdgeRootSum_sq_le_core n (Fin n) (Fintype.card_fin n) G hc J
      posSemidef_allOnes (fun _ _ => by simp [J])
    rw [qParam_eq_two_mul_edges, Fintype.card_fin] at hJ
    have hTJ : entrySum J = (n : ℝ) ^ 2 := by
      unfold entrySum J; simp [sq]
    rw [hTJ] at hJ
    have hn_pos : 0 < (n : ℝ) ^ 2 := by
      have ⟨v⟩ := hc.nonempty
      have : 0 < n := Nat.zero_lt_of_lt v.isLt
      positivity
    exact nonneg_of_mul_nonneg_left ((sq_nonneg _).trans hJ) hn_pos
  · have hsum_pos : 0 < ∑ k : Fin n, w k ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun k _ => sq_nonneg _) (Ne.symm hsum0)
    have hsq_le : (∑ k : Fin n, w k ^ 2) ^ 2 ≤ (orderedEdgeRootSum G M) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hsum_pos) hS_ge 2
    have hcomb := hsq_le.trans hcore
    rw [sq] at hcomb
    exact le_of_mul_le_mul_right hcomb hsum_pos

lemma posSqEnergy_le_qParam {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hc : G.Connected) :
    posSqEnergy G ≤ 2 * (G.edgeFinset.card : ℝ) - (n : ℝ) + 1 := by
  unfold posSqEnergy
  refine sum_sq_le_qParam_of_spectral_weights G hc
    (fun k => max (adjEig G k) 0) (fun _ => le_max_right _ _) ?_
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases hk : 0 ≤ adjEig G k
  · rw [max_eq_left hk, sq]
  · push Not at hk
    rw [max_eq_right (le_of_lt hk)]
    simp

lemma negSqEnergy_le_qParam {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hc : G.Connected) :
    negSqEnergy G ≤ 2 * (G.edgeFinset.card : ℝ) - (n : ℝ) + 1 := by
  let w : Fin n → ℝ := fun k => max (-adjEig G k) 0
  let u : Fin n → Fin n → ℝ := fun k i => (adjEigvec G k).ofLp i
  let X : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => ∑ k : Fin n, w k * u k i * u k j
  let M : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => (X i j) ^ 2
  have hw : ∀ k, 0 ≤ w k := fun _ => le_max_right _ _
  have hM_PSD : M.PosSemidef := posSemidef_hadamard_sq_of_nonneg_weights w hw u
  have hM_NN : ∀ i j, 0 ≤ M i j := fun i j => sq_nonneg _
  have hcore := orderedEdgeRootSum_sq_le_core n (Fin n) (Fintype.card_fin n) G hc M hM_PSD hM_NN
  rw [qParam_eq_two_mul_edges, Fintype.card_fin] at hcore
  have hT : entrySum M = negSqEnergy G := by
    change (∑ i : Fin n, ∑ j : Fin n, (∑ k : Fin n, w k * u k i * u k j) ^ 2) = negSqEnergy G
    unfold negSqEnergy
    have hexp : ∀ i j : Fin n,
        (∑ k : Fin n, w k * u k i * u k j) ^ 2 =
        ∑ k : Fin n, ∑ l : Fin n, (w k * w l) * (u k i * u l i) * (u k j * u l j) := by
      intro i j
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    simp_rw [hexp]
    rw [sum_four_swap]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpull_l : ∀ l : Fin n,
        (∑ i : Fin n, ∑ j : Fin n, (w k * w l) * (u k i * u l i) * (u k j * u l j)) =
        (w k * w l) * (∑ i : Fin n, u k i * u l i) * (∑ j : Fin n, u k j * u l j) := by
      intro l
      have hrow_i : ∀ i : Fin n,
          ∑ j : Fin n, (w k * w l) * (u k i * u l i) * (u k j * u l j) =
          ((w k * w l) * (u k i * u l i)) * ∑ j : Fin n, u k j * u l j :=
        fun i => (Finset.mul_sum _ _ _).symm
      simp_rw [hrow_i]
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    simp_rw [hpull_l]
    rw [Finset.sum_eq_single k]
    · have hkk : ∑ i : Fin n, u k i * u k i = 1 := by
        simpa [u, dotProduct] using adjEigvec_dotProduct G k k
      rw [hkk]; simp [w]; ring
    · intro l _ hlk
      have hkl : ∑ i : Fin n, u k i * u l i = 0 := by
        have h := adjEigvec_dotProduct G k l
        split_ifs at h with heq
        · exact (hlk heq.symm).elim
        · simpa [u, dotProduct] using h
      rw [hkl]; ring
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  have hAX : -(∑ i : Fin n, ∑ j : Fin n, G.adjMatrix ℝ i j * X i j) = negSqEnergy G := by
    simp_rw [adjMatrix_spectral_decomp G]
    have hprod : ∀ i j : Fin n,
        (∑ k : Fin n, adjEig G k * u k i * u k j) * (∑ l : Fin n, w l * u l i * u l j) =
        ∑ k : Fin n, ∑ l : Fin n,
          (adjEig G k * w l) * (u k i * u l i) * (u k j * u l j) := by
      intro i j
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    have hinner_sum : (∑ i : Fin n, ∑ j : Fin n,
        (∑ k : Fin n, adjEig G k * u k i * u k j) * (∑ l : Fin n, w l * u l i * u l j)) =
        ∑ k : Fin n, adjEig G k * w k := by
      simp_rw [hprod]
      rw [sum_four_swap]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hpull_l : ∀ l : Fin n,
          (∑ i : Fin n, ∑ j : Fin n, (adjEig G k * w l) * (u k i * u l i) * (u k j * u l j)) =
          (adjEig G k * w l) * (∑ i : Fin n, u k i * u l i) * (∑ j : Fin n, u k j * u l j) := by
        intro l
        have hrow_i : ∀ i : Fin n,
            ∑ j : Fin n, (adjEig G k * w l) * (u k i * u l i) * (u k j * u l j) =
            ((adjEig G k * w l) * (u k i * u l i)) * ∑ j : Fin n, u k j * u l j :=
          fun i => (Finset.mul_sum _ _ _).symm
        simp_rw [hrow_i]
        rw [← Finset.sum_mul, ← Finset.mul_sum]
      simp_rw [hpull_l]
      rw [Finset.sum_eq_single k]
      · have hkk : ∑ i : Fin n, u k i * u k i = 1 := by
          simpa [u, dotProduct] using adjEigvec_dotProduct G k k
        rw [hkk]; ring
      · intro l _ hlk
        have hkl : ∑ i : Fin n, u k i * u l i = 0 := by
          have h := adjEigvec_dotProduct G k l
          split_ifs at h with heq
          · exact (hlk heq.symm).elim
          · simpa [u, dotProduct] using h
        rw [hkl]; ring
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    change -(∑ i : Fin n, ∑ j : Fin n,
        (∑ k : Fin n, adjEig G k * u k i * u k j) * (∑ l : Fin n, w l * u l i * u l j)) = _
    rw [hinner_sum, ← Finset.sum_neg_distrib]
    unfold negSqEnergy
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [w]
    by_cases hk : adjEig G k ≤ 0
    · rw [max_eq_left (by linarith)]; ring
    · push Not at hk
      rw [max_eq_right (by linarith)]; ring
  have hS_ge : negSqEnergy G ≤ orderedEdgeRootSum G M := by
    rw [← hAX, ← Finset.sum_neg_distrib]
    unfold orderedEdgeRootSum
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    change -(G.adjMatrix ℝ i j * X i j) ≤ if G.Adj i j then Real.sqrt ((X i j) ^ 2) else 0
    rw [SimpleGraph.adjMatrix_apply, Real.sqrt_sq_eq_abs]
    split_ifs with hadj
    · rw [one_mul]; exact neg_le_abs (X i j)
    · simp
  rw [hT] at hcore
  by_cases h0 : negSqEnergy G = 0
  · rw [h0]
    let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ => 1
    have hJ := orderedEdgeRootSum_sq_le_core n (Fin n) (Fintype.card_fin n) G hc J
      posSemidef_allOnes (fun _ _ => by simp [J])
    rw [qParam_eq_two_mul_edges, Fintype.card_fin] at hJ
    have hTJ : entrySum J = (n : ℝ) ^ 2 := by unfold entrySum J; simp [sq]
    rw [hTJ] at hJ
    have hn_pos : 0 < (n : ℝ) ^ 2 := by
      have ⟨v⟩ := hc.nonempty
      have : 0 < n := Nat.zero_lt_of_lt v.isLt
      positivity
    exact nonneg_of_mul_nonneg_left ((sq_nonneg _).trans hJ) hn_pos
  · have hpos : 0 < negSqEnergy G :=
      lt_of_le_of_ne (negSqEnergy_nonneg G) (Ne.symm h0)
    have hsq : (negSqEnergy G) ^ 2 ≤ (orderedEdgeRootSum G M) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hpos) hS_ge 2
    have hcomb := hsq.trans hcore
    rw [sq] at hcomb
    exact le_of_mul_le_mul_right hcomb hpos

/-- **Unconditional Positive Square-Energy Lower Bound (`s⁺(G) ≥ n - 1`)**. -/
theorem n_sub_one_le_posSqEnergy {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hc : G.Connected) :
    (n : ℝ) - 1 ≤ posSqEnergy G := by
  have hsum := posSqEnergy_add_negSqEnergy G
  have hneg := negSqEnergy_le_qParam G hc
  linarith

/-- **Unconditional Negative Square-Energy Lower Bound (`s⁻(G) ≥ n - 1`)**. -/
theorem n_sub_one_le_negSqEnergy {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hc : G.Connected) :
    (n : ℝ) - 1 ≤ negSqEnergy G := by
  have hsum := posSqEnergy_add_negSqEnergy G
  have hpos := posSqEnergy_le_qParam G hc
  linarith

/-- **Unconditional Square-Energy Theorem** (Elphick–Farber–Goldberg–Wocjan Conjecture,
proved unconditionally in Lean 4 without external hypotheses):
`min(s⁺(G), s⁻(G)) ≥ n - 1` for every connected graph `G` on `n` vertices. -/
theorem n_sub_one_le_min_sqEnergy {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hc : G.Connected) :
    (n : ℝ) - 1 ≤ min (posSqEnergy G) (negSqEnergy G) :=
  le_min (n_sub_one_le_posSqEnergy G hc) (n_sub_one_le_negSqEnergy G hc)

end SquareEnergy

end SpectralRandic
