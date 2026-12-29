module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-!
# Spectral, Metric, and Degree-Based Graph Invariants

This module defines the graph invariants matching the formal specification of
Cazenave (*Lemmas and Conjectures in Spectral Graph Theory*, `arXiv:2611.03879v2`)
for simple graphs `G : SimpleGraph (Fin n)`:
- Adjacency eigenvalues `adjEig G i` in nonincreasing order (`λ₁ ≥ λ₂ ≥ ⋯ ≥ λₙ`),
  with shortcuts `lambda1 G` and `lambda2 G`, and an aligned orthonormal eigenbasis `adjEigvec G`;
- Positive and negative square-energies `posSqEnergy G` (`s⁺(G)`) and `negSqEnergy G` (`s⁻(G)`);
- The Randić index `randic G` (`R(G) = ∑_{uv ∈ E} (d_u d_v)^{-1/2}`);
- Metric invariants: eccentricity `ecc G v`, radius `rad G`, and diameter `dia G`;
- Algebraic invariants: adjacency rank `rkA G`, Laplacian rank `rkLap G`, maximum degree `maxDeg G`,
  and normalized degree ratio `tau G v = d_v / (n - d_v)`.

We also establish fundamental trace, Frobenius, Rayleigh–Courant–Fischer, Laplacian-rank,
and lower-triangular geodesic/induced-path rank lemmas used across all subsequent modules.
-/

open Matrix Finset SimpleGraph

namespace SpectralRandic

section Invariants

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- The eigenvalues of the real adjacency matrix `G.adjMatrix ℝ`, indexed by `Fin n`
in nonincreasing order `adjEig G 0 ≥ adjEig G 1 ≥ ⋯`. -/
noncomputable def adjEig (i : Fin n) : ℝ :=
  (G.isHermitian_adjMatrix ℝ).eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i)

lemma adjEig_antitone : Antitone (adjEig G) := by
  intro i j hij
  exact (G.isHermitian_adjMatrix ℝ).eigenvalues₀_antitone (by simpa using hij)

/-- Permutation aligning `Fin n` with `(G.isHermitian_adjMatrix ℝ).eigenvalues`. -/
noncomputable def adjEigEquiv (n : ℕ) : Fin n ≃ Fin n :=
  (Fin.castOrderIso (Fintype.card_fin n).symm).toEquiv.trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))))

lemma adjEig_eq_eigenvalues (k : Fin n) :
    adjEig G k = (G.isHermitian_adjMatrix ℝ).eigenvalues (adjEigEquiv n k) := by
  simp [adjEig, adjEigEquiv, Matrix.IsHermitian.eigenvalues]

lemma eigenvalues_eq_adjEig (i : Fin n) :
    (G.isHermitian_adjMatrix ℝ).eigenvalues i = adjEig G ((adjEigEquiv n).symm i) := by
  rw [adjEig_eq_eigenvalues, Equiv.apply_symm_apply]

/-- Orthonormal basis of `EuclideanSpace ℝ (Fin n)` consisting of eigenvectors of `G.adjMatrix ℝ`
aligned with `adjEig G`. -/
noncomputable def adjEigvec : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  (G.isHermitian_adjMatrix ℝ).eigenvectorBasis.reindex (adjEigEquiv n).symm

lemma adjEigvec_apply (k : Fin n) :
    adjEigvec G k = (G.isHermitian_adjMatrix ℝ).eigenvectorBasis (adjEigEquiv n k) := by
  simp [adjEigvec]

lemma mulVec_adjEigvec (k : Fin n) :
    G.adjMatrix ℝ *ᵥ ⇑(adjEigvec G k) = (adjEig G k) • ⇑(adjEigvec G k) := by
  rw [adjEigvec_apply, adjEig_eq_eigenvalues]
  exact (G.isHermitian_adjMatrix ℝ).mulVec_eigenvectorBasis (adjEigEquiv n k)

/-- Largest adjacency eigenvalue `λ₁(G)` (defaults to `0` if `n = 0`). -/
noncomputable def lambda1 : ℝ :=
  if h : 0 < n then adjEig G ⟨0, h⟩ else 0

/-- Second-largest adjacency eigenvalue `λ₂(G)` (defaults to `0` if `n ≤ 1`). -/
noncomputable def lambda2 : ℝ :=
  if h : 1 < n then adjEig G ⟨1, h⟩ else 0

@[simp]
lemma lambda1_eq (h : 0 < n) : lambda1 G = adjEig G ⟨0, h⟩ := by
  simp [lambda1, h]

@[simp]
lemma lambda2_eq (h : 1 < n) : lambda2 G = adjEig G ⟨1, h⟩ := by
  simp [lambda2, h]

lemma lambda2_le_lambda1 (h2 : 2 ≤ n) : lambda2 G ≤ lambda1 G := by
  rw [lambda1_eq G (by omega), lambda2_eq G (by omega)]
  exact adjEig_antitone G (by simp [Fin.le_iff_val_le_val])

lemma adjEig_le_lambda1 {k : Fin n} : adjEig G k ≤ lambda1 G := by
  have hk : 0 < n := Nat.zero_lt_of_lt k.isLt
  rw [lambda1_eq G hk]
  exact adjEig_antitone G (by simp [Fin.le_iff_val_le_val])

lemma adjEig_le_lambda2 (h2 : 2 ≤ n) {k : Fin n} (hk : 1 ≤ k.val) :
    adjEig G k ≤ lambda2 G := by
  rw [lambda2_eq G (by omega)]
  exact adjEig_antitone G (by simpa [Fin.le_iff_val_le_val] using hk)

/-- Positive square-energy `s⁺(G) = ∑_{λ_i > 0} λ_i²`. -/
noncomputable def posSqEnergy : ℝ :=
  ∑ i : Fin n, (max (adjEig G i) 0) ^ 2

/-- Negative square-energy `s⁻(G) = ∑_{λ_i < 0} λ_i²`. -/
noncomputable def negSqEnergy : ℝ :=
  ∑ i : Fin n, (max (-adjEig G i) 0) ^ 2

lemma posSqEnergy_nonneg : 0 ≤ posSqEnergy G :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma negSqEnergy_nonneg : 0 ≤ negSqEnergy G :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Randić index `R(G) = ∑_{uv ∈ E(G)} 1 / √(d_u d_v)`. -/
noncomputable def randic : ℝ :=
  ∑ e ∈ G.edgeFinset,
    Sym2.lift ⟨fun u v => 1 / Real.sqrt ((G.degree u : ℝ) * (G.degree v : ℝ)),
      fun u v => by simp [mul_comm]⟩ e

lemma randic_nonneg : 0 ≤ randic G := by
  refine Finset.sum_nonneg fun e _ => ?_
  induction e using Sym2.ind with
  | _ u v =>
    change 0 ≤ 1 / Real.sqrt ((G.degree u : ℝ) * (G.degree v : ℝ))
    positivity

/-- Eccentricity `ecc(v) = max_{w ∈ V} dist(v, w)`. -/
noncomputable def ecc {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  Finset.univ.sup (fun w => G.dist v w)

/-- Radius `rad(G) = min_{v ∈ V} ecc(v)` (defaults to `0` if `n = 0`). -/
noncomputable def rad {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  if h : (Finset.univ : Finset (Fin n)).Nonempty then Finset.univ.inf' h (ecc G) else 0

/-- Diameter `dia(G) = max_{v ∈ V} ecc(v)`. -/
noncomputable def dia {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  Finset.univ.sup (ecc G)

/-- Rank of the real adjacency matrix `rk(A)`. -/
noncomputable def rkA : ℕ :=
  (G.adjMatrix ℝ).rank

/-- Rank of the real Laplacian matrix `rk(L)`. -/
noncomputable def rkLap : ℕ :=
  (G.lapMatrix ℝ).rank

/-- Maximum vertex degree `Δ(G)`. -/
def maxDeg : ℕ :=
  Finset.univ.sup (fun v => G.degree v)

/-- Normalized degree ratio `τ_v = d_v / (n - d_v)` from Table 1 of Cazenave (`arXiv:2611.03879v2`). -/
noncomputable def tau (v : Fin n) : ℝ :=
  (G.degree v : ℝ) / ((n : ℝ) - (G.degree v : ℝ))

end Invariants

/-! ### Ordered-Pair Identities for Edges and the Randić Index -/

section EdgeSums

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For a symmetric weight `f : V → V → ℝ`, summing `f` over ordered adjacent pairs equals twice
the sum over `G.edgeFinset`. -/
lemma sum_adj_ordered_eq_two_mul_sum_edgeFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → V → ℝ) (hsym : ∀ u v, f u v = f v u) :
    (∑ u : V, ∑ v : V, if G.Adj u v then f u v else 0) =
      2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨f, hsym⟩ e := by
  classical
  let dartWeight : G.Dart → ℝ := fun d => f d.toProd.1 d.toProd.2
  have h1 : (∑ u : V, ∑ v : V, if G.Adj u v then f u v else 0) =
      ∑ d : G.Dart, dartWeight d := by
    have h1a : (∑ u : V, ∑ v : V, if G.Adj u v then f u v else 0) =
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : V × V => G.Adj p.1 p.2),
          f p.1 p.2 := by
      rw [← Finset.sum_product', Finset.sum_filter]
    rw [h1a]
    exact Finset.sum_bij'
      (fun p hp => ⟨p, (Finset.mem_filter.mp hp).2⟩)
      (fun (d : G.Dart) _ => d.toProd)
      (fun _ _ => Finset.mem_univ _)
      (fun d _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.adj⟩)
      (fun _ _ => rfl)
      (fun d _ => by cases d; rfl)
      (fun _ _ => rfl)
  rw [h1]
  have h2 : (∑ d : G.Dart, dartWeight d) =
      ∑ e ∈ G.edgeFinset, ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.edge = e),
        dartWeight d := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext d
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
      exact ⟨d.edge, SimpleGraph.mem_edgeFinset.mpr d.adj, rfl⟩
    · intro e₁ _ e₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro d hd₁ hd₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd₁ hd₂
      exact hne (hd₁.symm.trans hd₂)
  rw [h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [SimpleGraph.mem_edgeFinset] at he
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := he
    have hne : u ≠ v := G.ne_of_adj hadj
    let d₁ : G.Dart := ⟨(u, v), hadj⟩
    let d₂ : G.Dart := ⟨(v, u), hadj.symm⟩
    have hd_ne : d₁ ≠ d₂ := by
      intro h
      have : (u, v) = (v, u) := congrArg SimpleGraph.Dart.toProd h
      exact hne (Prod.mk.inj this).1
    have hfilt : Finset.univ.filter (fun d : G.Dart => d.edge = s(u, v)) = {d₁, d₂} := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      change s(d.toProd.1, d.toProd.2) = s(u, v) ↔ d = d₁ ∨ d = d₂
      rw [Sym2.eq_iff]
      constructor
      · cases d
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · left; rfl
        · right; rfl
      · rintro (rfl | rfl)
        · left; exact ⟨rfl, rfl⟩
        · right; exact ⟨rfl, rfl⟩
    rw [hfilt, Finset.sum_pair hd_ne]
    simp only [dartWeight, d₁, d₂, Sym2.lift_mk, hsym v u]
    ring

lemma two_mul_randic_eq_sum {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    2 * randic G =
      ∑ u : Fin n, ∑ v : Fin n,
        if G.Adj u v then 1 / Real.sqrt ((G.degree u : ℝ) * (G.degree v : ℝ)) else 0 := by
  symm
  exact sum_adj_ordered_eq_two_mul_sum_edgeFinset G
    (fun u v => 1 / Real.sqrt ((G.degree u : ℝ) * (G.degree v : ℝ)))
    (fun u v => by simp [mul_comm])

lemma sum_adj_one_eq_two_mul_card_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ u : V, ∑ v : V, if G.Adj u v then (1 : ℝ) else 0) = 2 * (G.edgeFinset.card : ℝ) := by
  have h1 : (∑ u : V, ∑ v : V, if G.Adj u v then (1 : ℝ) else 0) =
      ∑ u : V, (G.degree u : ℝ) := by
    refine Finset.sum_congr rfl fun u _ => (SimpleGraph.degree_eq_sum_if_adj G u).symm
  rw [h1]
  exact_mod_cast SimpleGraph.sum_degrees_eq_twice_card_edges G

end EdgeSums

/-! ### Spectral Decomposition, Trace, Frobenius, and Variational Lemmas -/

section Spectral

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

lemma sum_adjEig_eq_zero : ∑ k : Fin n, adjEig G k = 0 := by
  have htr : (G.adjMatrix ℝ).trace = ∑ i : Fin n, (G.isHermitian_adjMatrix ℝ).eigenvalues i := by
    simpa using (G.isHermitian_adjMatrix ℝ).trace_eq_sum_eigenvalues
  rw [SimpleGraph.trace_adjMatrix ℝ G] at htr
  have hsum : ∑ k : Fin n, adjEig G k =
      ∑ i : Fin n, (G.isHermitian_adjMatrix ℝ).eigenvalues i := by
    simp_rw [adjEig_eq_eigenvalues]
    exact Equiv.sum_comp (adjEigEquiv n) (G.isHermitian_adjMatrix ℝ).eigenvalues
  linarith

/-- Entrywise spectral decomposition of the real adjacency matrix `G.adjMatrix ℝ`. -/
lemma adjMatrix_spectral_decomp (i j : Fin n) :
    G.adjMatrix ℝ i j =
      ∑ k : Fin n, adjEig G k * (adjEigvec G k).ofLp i * (adjEigvec G k).ofLp j := by
  let b := adjEigvec G
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single j (1 : ℝ))
  have hx : x = ∑ k : Fin n, inner ℝ (b k) x • b k := (b.sum_repr' x).symm
  have hAx : G.adjMatrix ℝ *ᵥ x.ofLp =
      ∑ k : Fin n, (inner ℝ (b k) x * adjEig G k) • (b k).ofLp := by
    have h1 : x.ofLp = ∑ k : Fin n, inner ℝ (b k) x • (b k).ofLp := by
      simpa using congrArg WithLp.ofLp hx
    rw [h1, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mulVec_smul, mulVec_adjEigvec, smul_smul]
  have h_entry : G.adjMatrix ℝ i j = (G.adjMatrix ℝ *ᵥ x.ofLp) i := by
    simp [x]
  rw [h_entry, hAx]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hinner : inner ℝ (b k) x = (b k).ofLp j := by
    simp [x, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  rw [hinner]
  ring

/-- Orthonormality of `adjEigvec G` expressed via standard `dotProduct`. -/
lemma adjEigvec_dotProduct (k l : Fin n) :
    (adjEigvec G k).ofLp ⬝ᵥ (adjEigvec G l).ofLp = if k = l then 1 else 0 := by
  have h := (adjEigvec G).orthonormal
  rw [orthonormal_iff_ite] at h
  have hkl := h k l
  simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using hkl

/-- Parseval expansion of `x ⬝ᵥ x` in the eigenbasis `adjEigvec G`. -/
lemma dotProduct_self_eq_sum_adjEigvec (x : Fin n → ℝ) :
    x ⬝ᵥ x = ∑ k : Fin n, ((adjEigvec G k).ofLp ⬝ᵥ x) ^ 2 := by
  let b := adjEigvec G
  let xE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  have hrepr : ∀ k, b.repr xE k = (b k).ofLp ⬝ᵥ x := by
    intro k
    rw [OrthonormalBasis.repr_apply_apply]
    simp [xE, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hiso : ‖xE‖ ^ 2 = ‖b.repr xE‖ ^ 2 := by
    rw [LinearIsometryEquiv.norm_map]
  have h1 : ‖xE‖ ^ 2 = x ⬝ᵥ x := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => by positivity)]
    simp [xE, dotProduct, sq]
  have h2 : ‖b.repr xE‖ ^ 2 = ∑ k : Fin n, (b.repr xE k) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => by positivity)]
    simp [sq]
  rw [← h1, hiso, h2]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hrepr]

/-- Spectral expansion of the quadratic form `x ⬝ᵥ (A *ᵥ x)`. -/
lemma quadratic_eq_sum_adjEig (x : Fin n → ℝ) :
    x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) =
      ∑ k : Fin n, adjEig G k * ((adjEigvec G k).ofLp ⬝ᵥ x) ^ 2 := by
  let b := adjEigvec G
  let xE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  have hxE : xE = ∑ k : Fin n, inner ℝ (b k) xE • b k := (b.sum_repr' xE).symm
  have hx : x = ∑ k : Fin n, ((b k).ofLp ⬝ᵥ x) • (b k).ofLp := by
    have h0 := congrArg WithLp.ofLp hxE
    simpa [xE, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using h0
  have hAx : G.adjMatrix ℝ *ᵥ x =
      ∑ k : Fin n, (((b k).ofLp ⬝ᵥ x) * adjEig G k) • (b k).ofLp := by
    conv_lhs => rw [hx]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mulVec_smul, mulVec_adjEigvec, smul_smul]
  rw [hAx, dotProduct_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dotProduct_smul, smul_eq_mul, dotProduct_comm]
  ring

/-- Frobenius trace identity: `∑_{k} λ_k² = 2 |E(G)|`. -/
lemma sum_adjEig_sq_eq_two_mul_card_edges :
    ∑ k : Fin n, (adjEig G k) ^ 2 = 2 * (G.edgeFinset.card : ℝ) := by
  have hA2 : ∑ i : Fin n, (G.adjMatrix ℝ * G.adjMatrix ℝ) i i =
      2 * (G.edgeFinset.card : ℝ) := by
    have hd : ∀ i : Fin n, (G.adjMatrix ℝ * G.adjMatrix ℝ) i i = (G.degree i : ℝ) := by
      intro i
      exact_mod_cast SimpleGraph.adjMatrix_mul_self_apply_self G i
    simp_rw [hd]
    have hdeg := SimpleGraph.sum_degrees_eq_twice_card_edges G
    exact_mod_cast hdeg
  rw [← hA2]
  have hLHS : ∑ i : Fin n, (G.adjMatrix ℝ * G.adjMatrix ℝ) i i =
      ∑ i : Fin n, ∑ j : Fin n, (G.adjMatrix ℝ i j) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsym : G.adjMatrix ℝ j i = G.adjMatrix ℝ i j := by
      simpa using congrFun (congrFun (SimpleGraph.transpose_adjMatrix G (α := ℝ)) i) j
    rw [hsym, sq]
  rw [hLHS]
  have hcol : ∀ i : Fin n, ∑ j : Fin n, (G.adjMatrix ℝ i j) ^ 2 =
      (G.adjMatrix ℝ *ᵥ Pi.single i 1) ⬝ᵥ (G.adjMatrix ℝ *ᵥ Pi.single i 1) := by
    intro i
    have hAe : ∀ j : Fin n, (G.adjMatrix ℝ *ᵥ Pi.single i 1) j = G.adjMatrix ℝ i j := by
      intro j
      rw [Matrix.mulVec_single_one, Matrix.col_apply]
      simpa using congrFun (congrFun (SimpleGraph.transpose_adjMatrix G (α := ℝ)) i) j
    simp only [dotProduct, hAe, sq]
  simp_rw [hcol, dotProduct_self_eq_sum_adjEigvec G]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hcoef : ∀ i : Fin n,
      (adjEigvec G k).ofLp ⬝ᵥ (G.adjMatrix ℝ *ᵥ Pi.single i 1) =
        adjEig G k * (adjEigvec G k).ofLp i := by
    intro i
    have hsymA : (G.adjMatrix ℝ)ᵀ = G.adjMatrix ℝ := SimpleGraph.transpose_adjMatrix G
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymA, mulVec_adjEigvec]
    simp [dotProduct, Pi.single_apply]
  simp_rw [hcoef, mul_pow]
  rw [← Finset.mul_sum]
  have hnorm : ∑ i : Fin n, ((adjEigvec G k).ofLp i) ^ 2 = 1 := by
    have h1 := adjEigvec_dotProduct G k k
    simp only [↓reduceIte, dotProduct] at h1
    simpa [sq] using h1
  rw [hnorm, mul_one]

/-- Decomposition `s⁺(G) + s⁻(G) = 2 |E(G)|`. -/
lemma posSqEnergy_add_negSqEnergy :
    posSqEnergy G + negSqEnergy G = 2 * (G.edgeFinset.card : ℝ) := by
  unfold posSqEnergy negSqEnergy
  rw [← Finset.sum_add_distrib, ← sum_adjEig_sq_eq_two_mul_card_edges G]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : 0 ≤ adjEig G k
  · have h1 : max (adjEig G k) 0 = adjEig G k := max_eq_left hk
    have h2 : max (-adjEig G k) 0 = 0 := max_eq_right (by linarith)
    rw [h1, h2]; ring
  · push Not at hk
    have h1 : max (adjEig G k) 0 = 0 := max_eq_right (le_of_lt hk)
    have h2 : max (-adjEig G k) 0 = -adjEig G k := max_eq_left (by linarith)
    rw [h1, h2]; ring

/-- Rayleigh quotient upper bound: `xᵀ A x ≤ λ₁(G) ‖x‖²`. -/
lemma rayleigh_le_lambda1 (x : Fin n → ℝ) :
    x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) ≤ lambda1 G * (x ⬝ᵥ x) := by
  rw [quadratic_eq_sum_adjEig G x, dotProduct_self_eq_sum_adjEigvec G x, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  exact mul_le_mul_of_nonneg_right (adjEig_le_lambda1 G) (sq_nonneg _)

/-- Two-dimensional Courant–Fischer lower bound for `λ₂(G)`: if `y₁, y₂` are nonzero orthogonal
vectors such that `xᵀ A x ≥ c ‖x‖²` for every `x ∈ span{y₁, y₂}`, then `λ₂(G) ≥ c`. -/
lemma le_lambda2_of_orth_pair (h2 : 2 ≤ n) (y₁ y₂ : Fin n → ℝ)
    (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) (horth : y₁ ⬝ᵥ y₂ = 0) (c : ℝ)
    (hquad : ∀ a b : ℝ,
      c * ((a • y₁ + b • y₂) ⬝ᵥ (a • y₁ + b • y₂)) ≤
        (a • y₁ + b • y₂) ⬝ᵥ (G.adjMatrix ℝ *ᵥ (a • y₁ + b • y₂))) :
    c ≤ lambda2 G := by
  let u₀ : Fin n → ℝ := (adjEigvec G ⟨0, by omega⟩).ofLp
  let α₁ : ℝ := u₀ ⬝ᵥ y₁
  let α₂ : ℝ := u₀ ⬝ᵥ y₂
  let a : ℝ := if α₁ = 0 ∧ α₂ = 0 then 1 else α₂
  let b : ℝ := if α₁ = 0 ∧ α₂ = 0 then 0 else -α₁
  let x : Fin n → ℝ := a • y₁ + b • y₂
  have hx_orth : u₀ ⬝ᵥ x = 0 := by
    simp only [x, dotProduct_add, dotProduct_smul, smul_eq_mul]
    change a * α₁ + b * α₂ = 0
    by_cases h0 : α₁ = 0 ∧ α₂ = 0
    · simp [a, b, h0]
    · simp [a, b, h0]; ring
  have hdot_pos : ∀ {y : Fin n → ℝ}, y ≠ 0 → 0 < y ⬝ᵥ y := by
    intro y hy
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    have hi_pos : 0 < y i * y i := mul_self_pos.mpr hi
    exact lt_of_lt_of_le hi_pos
      (Finset.single_le_sum (fun j _ => mul_self_nonneg (y j)) (Finset.mem_univ i))
  have hy₁_pos : 0 < y₁ ⬝ᵥ y₁ := hdot_pos hy₁
  have hy₂_pos : 0 < y₂ ⬝ᵥ y₂ := hdot_pos hy₂
  have hab_pos : 0 < a ^ 2 + b ^ 2 := by
    by_cases h0 : α₁ = 0 ∧ α₂ = 0
    · simp [a, b, h0]
    · simp only [a, b, h0, ↓reduceIte]
      rcases not_and_or.mp h0 with h1 | h2'
      · have : 0 < (-α₁) ^ 2 := sq_pos_of_ne_zero (neg_ne_zero.mpr h1)
        linarith [sq_nonneg α₂]
      · have : 0 < α₂ ^ 2 := sq_pos_of_ne_zero h2'
        linarith [sq_nonneg (-α₁)]
  have hx_norm : x ⬝ᵥ x = a ^ 2 * (y₁ ⬝ᵥ y₁) + b ^ 2 * (y₂ ⬝ᵥ y₂) := by
    have h21 : y₂ ⬝ᵥ y₁ = 0 := by rw [dotProduct_comm, horth]
    simp only [x, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, horth, h21]
    ring
  have hx_pos : 0 < x ⬝ᵥ x := by
    rw [hx_norm]
    by_cases ha : a = 0
    · have hb : b ≠ 0 := by
        intro hb0
        rw [ha, hb0] at hab_pos
        norm_num at hab_pos
      have : 0 < b ^ 2 * (y₂ ⬝ᵥ y₂) := mul_pos (sq_pos_of_ne_zero hb) hy₂_pos
      rw [ha]; linarith
    · have : 0 < a ^ 2 * (y₁ ⬝ᵥ y₁) := mul_pos (sq_pos_of_ne_zero ha) hy₁_pos
      have : 0 ≤ b ^ 2 * (y₂ ⬝ᵥ y₂) := mul_nonneg (sq_nonneg b) (le_of_lt hy₂_pos)
      linarith
  have hlow : c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) := hquad a b
  have hupp : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) ≤ lambda2 G * (x ⬝ᵥ x) := by
    rw [quadratic_eq_sum_adjEig G x, dotProduct_self_eq_sum_adjEigvec G x, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk0 : k.val = 0
    · have hkeq : k = ⟨0, by omega⟩ := Fin.ext hk0
      rw [hkeq]
      change adjEig G ⟨0, _⟩ * (u₀ ⬝ᵥ x) ^ 2 ≤ lambda2 G * (u₀ ⬝ᵥ x) ^ 2
      rw [hx_orth]
      simp
    · have hk1 : 1 ≤ k.val := Nat.one_le_iff_ne_zero.mpr hk0
      exact mul_le_mul_of_nonneg_right (adjEig_le_lambda2 G h2 hk1) (sq_nonneg _)
  exact le_of_mul_le_mul_right (hlow.trans hupp) hx_pos

/-- Nonnegative Perron vector existence: for connected `G` on `n ≥ 1` vertices, there exists a
strictly positive unit vector `z > 0` achieving `G.adjMatrix ℝ *ᵥ z = lambda1 G • z`. -/
lemma exists_pos_eigenvector_lambda1 (hn : 0 < n) (hc : G.Connected) :
    ∃ z : Fin n → ℝ, (∀ i, 0 < z i) ∧ z ⬝ᵥ z = 1 ∧
      G.adjMatrix ℝ *ᵥ z = (lambda1 G) • z := by
  let u₀ : Fin n → ℝ := (adjEigvec G ⟨0, hn⟩).ofLp
  let z : Fin n → ℝ := fun i => |u₀ i|
  have hz_norm : z ⬝ᵥ z = 1 := by
    have hu : u₀ ⬝ᵥ u₀ = 1 := by
      simpa [u₀] using adjEigvec_dotProduct G ⟨0, hn⟩ ⟨0, hn⟩
    simpa [z, dotProduct, sq_abs, ← sq] using hu
  have hu_quad : u₀ ⬝ᵥ (G.adjMatrix ℝ *ᵥ u₀) = lambda1 G := by
    have hmul : G.adjMatrix ℝ *ᵥ u₀ = (lambda1 G) • u₀ := by
      rw [lambda1_eq G hn]
      exact mulVec_adjEigvec G ⟨0, hn⟩
    have hu : u₀ ⬝ᵥ u₀ = 1 := by
      simpa [u₀] using adjEigvec_dotProduct G ⟨0, hn⟩ ⟨0, hn⟩
    rw [hmul, dotProduct_smul, smul_eq_mul, hu, mul_one]
  have hz_ge : lambda1 G ≤ z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) := by
    rw [← hu_quad, SimpleGraph.dotProduct_mulVec_adjMatrix,
      SimpleGraph.dotProduct_mulVec_adjMatrix]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    split_ifs with hadj
    · simpa [z, abs_mul] using le_abs_self (u₀ i * u₀ j)
    · exact le_rfl
  have hz_le : z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) ≤ lambda1 G := by
    have h := rayleigh_le_lambda1 G z
    rwa [hz_norm, mul_one] at h
  have hz_eq : z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) = lambda1 G := le_antisymm hz_le hz_ge
  have hz_eig : G.adjMatrix ℝ *ᵥ z = (lambda1 G) • z := by
    have hsum_zero : ∑ k : Fin n,
        (lambda1 G - adjEig G k) * ((adjEigvec G k).ofLp ⬝ᵥ z) ^ 2 = 0 := by
      have h1 := quadratic_eq_sum_adjEig G z
      have h2 := dotProduct_self_eq_sum_adjEigvec G z
      rw [hz_eq] at h1
      rw [hz_norm] at h2
      calc ∑ k : Fin n, (lambda1 G - adjEig G k) * ((adjEigvec G k).ofLp ⬝ᵥ z) ^ 2
          = lambda1 G * ∑ k : Fin n, ((adjEigvec G k).ofLp ⬝ᵥ z) ^ 2 -
              ∑ k : Fin n, adjEig G k * ((adjEigvec G k).ofLp ⬝ᵥ z) ^ 2 := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ => by ring
        _ = lambda1 G * 1 - lambda1 G := by rw [← h2, ← h1]
        _ = 0 := by ring
    have hterm_zero : ∀ k : Fin n,
        (lambda1 G - adjEig G k) * ((adjEigvec G k).ofLp ⬝ᵥ z) ^ 2 = 0 :=
      fun k => (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        mul_nonneg (sub_nonneg.mpr (adjEig_le_lambda1 G)) (sq_nonneg _)).mp
        hsum_zero k (Finset.mem_univ k)
    let b := adjEigvec G
    let zE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 z
    have hz_decomp : z = ∑ k : Fin n, ((b k).ofLp ⬝ᵥ z) • (b k).ofLp := by
      have h0 := congrArg WithLp.ofLp (b.sum_repr' zE).symm
      simpa [zE, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using h0
    conv_lhs => rw [hz_decomp]
    conv_rhs => rw [hz_decomp]
    rw [Matrix.mulVec_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change G.adjMatrix ℝ *ᵥ (((b k).ofLp ⬝ᵥ z) • (b k).ofLp) =
      lambda1 G • (((b k).ofLp ⬝ᵥ z) • (b k).ofLp)
    rw [Matrix.mulVec_smul]
    change ((b k).ofLp ⬝ᵥ z) • (G.adjMatrix ℝ *ᵥ (adjEigvec G k).ofLp) =
      lambda1 G • (((b k).ofLp ⬝ᵥ z) • (adjEigvec G k).ofLp)
    rw [mulVec_adjEigvec, smul_smul, smul_smul]
    have hk0 := hterm_zero k
    rcases mul_eq_zero.mp hk0 with hlam | hdot
    · have heq : adjEig G k = lambda1 G := by linarith
      rw [heq, mul_comm]
    · have hd0 : (b k).ofLp ⬝ᵥ z = 0 := sq_eq_zero_iff.mp hdot
      simp [hd0]
  have hz_nonneg : ∀ i, 0 ≤ z i := fun i => abs_nonneg _
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, 0 < z i₀ := by
    by_contra hall
    push Not at hall
    have hzero : ∀ i, z i = 0 := fun i => le_antisymm (hall i) (hz_nonneg i)
    have : z ⬝ᵥ z = 0 := by simp [dotProduct, hzero]
    linarith
  have hadj_pos : ∀ {u v : Fin n}, G.Adj u v → 0 < z u → 0 < z v := by
    intro u v hadj hzu
    by_contra hzv_le
    push Not at hzv_le
    have hzv0 : z v = 0 := le_antisymm hzv_le (hz_nonneg v)
    have hAv : (G.adjMatrix ℝ *ᵥ z) v = 0 := by
      rw [hz_eig, Pi.smul_apply, smul_eq_mul, hzv0, mul_zero]
    rw [SimpleGraph.adjMatrix_mulVec_apply] at hAv
    have hmem : u ∈ G.neighborFinset v :=
      (SimpleGraph.mem_neighborFinset G v u).mpr hadj.symm
    have hle : z u ≤ ∑ x ∈ G.neighborFinset v, z x :=
      Finset.single_le_sum (fun x _ => hz_nonneg x) hmem
    linarith
  have hwalk_pos : ∀ {u v : Fin n} (p : G.Walk u v), 0 < z u → 0 < z v := by
    intro u v p
    induction p with
    | nil => exact id
    | cons hadj _ ih => exact fun hu => ih (hadj_pos hadj hu)
  exact ⟨z, fun j => hwalk_pos (hc i₀ j).some hi₀, hz_norm, hz_eig⟩

/-- Collatz–Wielandt upper bound: if `w > 0` entrywise and `A *ᵥ w ≤ c • w` entrywise,
then `lambda1 G ≤ c`. -/
lemma lambda1_le_of_mulVec_le (hn : 0 < n) (hc : G.Connected)
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (c : ℝ)
    (hAw : ∀ i, (G.adjMatrix ℝ *ᵥ w) i ≤ c * w i) :
    lambda1 G ≤ c := by
  obtain ⟨z, hz_pos, _, hz_eig⟩ := exists_pos_eigenvector_lambda1 G hn hc
  have hzw_pos : 0 < z ⬝ᵥ w :=
    Finset.sum_pos (fun i _ => mul_pos (hz_pos i) (hw i)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have h1 : lambda1 G * (z ⬝ᵥ w) = (G.adjMatrix ℝ *ᵥ z) ⬝ᵥ w := by
    rw [hz_eig, smul_dotProduct, smul_eq_mul]
  have h2 : (G.adjMatrix ℝ *ᵥ z) ⬝ᵥ w = z ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, SimpleGraph.transpose_adjMatrix,
      dotProduct_comm]
  have h3 : z ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) ≤ c * (z ⬝ᵥ w) := by
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    calc z i * (G.adjMatrix ℝ *ᵥ w) i
        ≤ z i * (c * w i) := mul_le_mul_of_nonneg_left (hAw i) (le_of_lt (hz_pos i))
      _ = c * (z i * w i) := by ring
  exact le_of_mul_le_mul_right (by linarith) hzw_pos

/-- Perron eigen-equality characterization: if `w > 0` entrywise and `A *ᵥ w = c • w` entrywise,
then `lambda1 G = c`. -/
lemma lambda1_eq_of_mulVec_eq (hn : 0 < n) (hc : G.Connected)
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (c : ℝ)
    (hAw : ∀ i, (G.adjMatrix ℝ *ᵥ w) i = c * w i) :
    lambda1 G = c := by
  obtain ⟨z, hz_pos, _, hz_eig⟩ := exists_pos_eigenvector_lambda1 G hn hc
  have hzw_pos : 0 < z ⬝ᵥ w :=
    Finset.sum_pos (fun i _ => mul_pos (hz_pos i) (hw i)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have h1 : lambda1 G * (z ⬝ᵥ w) = (G.adjMatrix ℝ *ᵥ z) ⬝ᵥ w := by
    rw [hz_eig, smul_dotProduct, smul_eq_mul]
  have h2 : (G.adjMatrix ℝ *ᵥ z) ⬝ᵥ w = z ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, SimpleGraph.transpose_adjMatrix,
      dotProduct_comm]
  have h3 : z ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) = c * (z ⬝ᵥ w) := by
    simp only [dotProduct, Finset.mul_sum, hAw]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hmul : (lambda1 G - c) * (z ⬝ᵥ w) = 0 := by linarith
  linarith [(mul_eq_zero.mp hmul).resolve_right (ne_of_gt hzw_pos)]

end Spectral

/-! ### Metric, Laplacian-Rank, and Lower-Triangular Adjacency-Rank Lemmas -/

section MetricAndRank

variable {n : ℕ} (G : SimpleGraph (Fin n))

lemma dist_le_ecc (v w : Fin n) : G.dist v w ≤ ecc G v :=
  Finset.le_sup (f := fun w => G.dist v w) (Finset.mem_univ w)

lemma ecc_le_dia (v : Fin n) : ecc G v ≤ dia G :=
  Finset.le_sup (f := ecc G) (Finset.mem_univ v)

lemma rad_le_ecc (v : Fin n) : rad G ≤ ecc G v := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨v, Finset.mem_univ v⟩
  simp only [rad, hne, ↓reduceDIte]
  exact Finset.inf'_le (ecc G) (Finset.mem_univ v)

lemma exists_center (hn : 0 < n) : ∃ c : Fin n, ecc G c = rad G := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  simp only [rad, hne, ↓reduceDIte]
  obtain ⟨c, _, hc⟩ := Finset.exists_mem_eq_inf' hne (ecc G)
  exact ⟨c, hc.symm⟩

lemma exists_ecc_eq_dist (hn : 0 < n) (v : Fin n) : ∃ w : Fin n, G.dist v w = ecc G v := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun w => G.dist v w)
  exact ⟨w, hw.symm⟩

lemma exists_dia_pair (hn : 0 < n) : ∃ u v : Fin n, G.dist u v = dia G := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_sup Finset.univ hne (ecc G)
  obtain ⟨v, hv⟩ := exists_ecc_eq_dist G hn u
  exact ⟨u, v, hv.trans hu.symm⟩

lemma rad_le_dia (hn : 0 < n) : rad G ≤ dia G :=
  (rad_le_ecc G ⟨0, hn⟩).trans (ecc_le_dia G ⟨0, hn⟩)

lemma rad_pos (h2 : 2 ≤ n) (hc : G.Connected) : 1 ≤ rad G := by
  obtain ⟨c, hce⟩ := exists_center G (by omega)
  rw [← hce]
  let w : Fin n := if c.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hcw : c ≠ w := by
    intro heq
    by_cases hc0 : c.val = 0
    · have : w.val = 1 := by simp [w, hc0]
      omega
    · have : w.val = 0 := by simp [w, hc0]
      omega
  have hpos : 0 < G.dist c w := hc.pos_dist_of_ne hcw
  exact Nat.succ_le_of_lt (lt_of_lt_of_le hpos (dist_le_ecc G c w))

lemma dia_pos (h2 : 2 ≤ n) (hc : G.Connected) : 1 ≤ dia G :=
  (rad_pos G h2 hc).trans (rad_le_dia G (by omega))

lemma dia_le_two_mul_rad (hn : 0 < n) (hc : G.Connected) : dia G ≤ 2 * rad G := by
  obtain ⟨c, hce⟩ := exists_center G hn
  obtain ⟨u, v, huv⟩ := exists_dia_pair G hn
  calc dia G = G.dist u v := huv.symm
    _ ≤ G.dist u c + G.dist c v := hc.dist_triangle
    _ = G.dist c u + G.dist c v := by rw [SimpleGraph.dist_comm]
    _ ≤ ecc G c + ecc G c := Nat.add_le_add (dist_le_ecc G c u) (dist_le_ecc G c v)
    _ = 2 * rad G := by rw [hce]; ring

lemma dia_eq_one_iff_top (h2 : 2 ≤ n) (hc : G.Connected) : dia G = 1 ↔ G = ⊤ := by
  constructor
  · intro hdia
    ext u v
    simp only [SimpleGraph.top_adj]
    constructor
    · exact G.ne_of_adj
    · intro huv
      have hpos : 0 < G.dist u v := hc.pos_dist_of_ne huv
      have hle : G.dist u v ≤ 1 :=
        (dist_le_ecc G u v).trans ((ecc_le_dia G u).trans hdia.le)
      have heq : G.dist u v = 1 := by omega
      exact SimpleGraph.dist_eq_one_iff_adj.mp heq
  · rintro rfl
    apply le_antisymm
    · refine Finset.sup_le fun u _ => Finset.sup_le fun v _ => ?_
      by_cases huv : u = v
      · simp [huv]
      · simp [SimpleGraph.dist_top_of_ne huv]
    · exact dia_pos ⊤ h2 hc

lemma degree_pos_of_connected [DecidableRel G.Adj] (h2 : 2 ≤ n) (hc : G.Connected) (v : Fin n) :
    1 ≤ G.degree v := by
  let w : Fin n := if v.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hvw : v ≠ w := by
    intro heq
    by_cases hv0 : v.val = 0
    · have : w.val = 1 := by simp [w, hv0]
      omega
    · have : w.val = 0 := by simp [w, hv0]
      omega
  have hpos : 0 < G.dist v w := hc.pos_dist_of_ne hvw
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist v w
  have hnp : ¬ p.Nil := fun hn => by
    rw [hn.length_eq_zero] at hp
    omega
  have hadj : G.Adj v p.snd := p.adj_snd hnp
  exact Finset.card_pos.mpr ⟨p.snd, (SimpleGraph.mem_neighborFinset G v p.snd).mpr hadj⟩

lemma degree_lt_of_connected (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) : G.degree v ≤ n - 1 := by
  have h := G.degree_lt_card_verts v
  rw [Fintype.card_fin] at h
  omega

/-- For any connected graph `G` on `n ≥ 1` vertices, `rk(L(G)) = n - 1`. -/
lemma rkLap_eq_sub_one [DecidableRel G.Adj] (hc : G.Connected) :
    rkLap G = n - 1 := by
  unfold rkLap
  have hcc : Fintype.card G.ConnectedComponent = 1 := by
    obtain ⟨v₀⟩ := hc.nonempty
    exact Fintype.card_eq_one_iff.mpr
      ⟨G.connectedComponentMk v₀, fun c =>
        Quot.inductionOn c fun w => SimpleGraph.ConnectedComponent.eq.mpr (hc w v₀)⟩
  have hker : Module.finrank ℝ (G.lapMatrix ℝ).mulVecLin.ker = 1 := by
    rw [← SimpleGraph.card_connectedComponent_eq_finrank_ker_mulVecLin_lapMatrix G, hcc]
  have hrn := (G.lapMatrix ℝ).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
    Matrix.finrank_range_mulVecLin, hker] at hrn
  omega

/-- Lower-triangular submatrix rank lemma: if `f : Fin (p + 1) → Fin n` satisfies
`G.Adj (f i) (f (i + 1))` for all `i < p` and `¬ G.Adj (f i) (f (j + 1))` whenever `i < j < p`,
then `p ≤ rkA G`. -/
lemma triangular_walk_le_rkA [DecidableRel G.Adj] {p : ℕ} (f : Fin (p + 1) → Fin n)
    (hadj : ∀ i : Fin p, G.Adj (f i.castSucc) (f i.succ))
    (hno : ∀ i j : Fin p, i < j → ¬ G.Adj (f i.castSucc) (f j.succ)) :
    p ≤ rkA G := by
  let B : Matrix (Fin p) (Fin p) ℝ :=
    (G.adjMatrix ℝ).submatrix (fun i => f i.castSucc) (fun j => f j.succ)
  have hlow : B.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    simp [B, SimpleGraph.adjMatrix_apply, hno i j hij]
  have hdiag : ∀ i : Fin p, B i i = 1 := by
    intro i
    simp [B, SimpleGraph.adjMatrix_apply, hadj i]
  have hdet : B.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular B hlow]
    simp [hdiag]
  have hrkB : B.rank = p := by
    rw [Matrix.rank_of_det_ne_zero (by rw [hdet]; norm_num), Fintype.card_fin]
  have hle : B.rank ≤ rkA G := Matrix.rank_submatrix_le (G.adjMatrix ℝ) _ _
  omega

/-- Geodesic rank lower bound: for any connected graph `G`, `dia(G) ≤ rk(A(G))`. -/
lemma dia_le_rkA [DecidableRel G.Adj] (hn : 0 < n) (hc : G.Connected) :
    dia G ≤ rkA G := by
  obtain ⟨u, v, huv⟩ := exists_dia_pair G hn
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist u v
  let D := dia G
  have hpD : p.length = D := hp.trans huv
  let f : Fin (D + 1) → Fin n := fun i => p.getVert i.val
  refine triangular_walk_le_rkA G f (fun i => ?_) (fun i j hij hadj => ?_)
  · exact p.adj_getVert_succ (by rw [hpD]; exact i.isLt)
  · have hj1_le : j.val + 1 ≤ p.length := by rw [hpD]; exact j.isLt
    have hdist_pre : ∀ {a b : Fin n} (q : G.Walk a b) (k : ℕ), G.dist a (q.getVert k) ≤ k := by
      intro a b q k
      induction k with
      | zero => simp
      | succ k ih =>
        by_cases hk : k < q.length
        · have hadjk : G.Adj (q.getVert k) (q.getVert (k + 1)) := q.adj_getVert_succ hk
          have hd1 : G.dist (q.getVert k) (q.getVert (k + 1)) = 1 :=
            SimpleGraph.dist_eq_one_iff_adj.mpr hadjk
          calc G.dist a (q.getVert (k + 1))
              ≤ G.dist a (q.getVert k) + G.dist (q.getVert k) (q.getVert (k + 1)) :=
                hc.dist_triangle
            _ ≤ k + 1 := by omega
        · have heq : q.getVert (k + 1) = q.getVert k := by
            have h1 : q.length ≤ k := by omega
            have h2 : q.length ≤ k + 1 := by omega
            rw [q.getVert_of_length_le h2, q.getVert_of_length_le h1]
          rw [heq]
          omega
    have h1 : G.dist u (f i.castSucc) ≤ i.val := hdist_pre p i.val
    have hrev : p.reverse.getVert (p.length - (j.val + 1)) = f j.succ := by
      simp only [f, Fin.val_succ]
      rw [SimpleGraph.Walk.getVert_reverse]
      congr 1
      omega
    have h2 : G.dist (f j.succ) v ≤ p.length - (j.val + 1) := by
      rw [SimpleGraph.dist_comm, ← hrev]
      exact hdist_pre p.reverse (p.length - (j.val + 1))
    have hd_ij : G.dist (f i.castSucc) (f j.succ) = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.mpr hadj
    have htri : G.dist u v ≤
        G.dist u (f i.castSucc) + G.dist (f i.castSucc) (f j.succ) +
          G.dist (f j.succ) v := by
      calc G.dist u v
          ≤ G.dist u (f j.succ) + G.dist (f j.succ) v := hc.dist_triangle
        _ ≤ (G.dist u (f i.castSucc) + G.dist (f i.castSucc) (f j.succ)) +
              G.dist (f j.succ) v := Nat.add_le_add_right hc.dist_triangle _
    have hij_lt : i.val < j.val := hij
    omega

/-- Every connected graph on `n ≥ 2` vertices has adjacency rank at least `2`. -/
lemma two_le_rkA [DecidableRel G.Adj] (h2 : 2 ≤ n) (hc : G.Connected) :
    2 ≤ rkA G := by
  have hd : 1 ≤ G.degree ⟨0, by omega⟩ := degree_pos_of_connected G h2 hc ⟨0, by omega⟩
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hd
  have hadj : G.Adj ⟨0, by omega⟩ u := (SimpleGraph.mem_neighborFinset G _ _).mp hu
  let f : Fin 2 → Fin n := ![⟨0, by omega⟩, u]
  let B : Matrix (Fin 2) (Fin 2) ℝ := (G.adjMatrix ℝ).submatrix f f
  have hB00 : B 0 0 = 0 := by simp [B, f]
  have hB01 : B 0 1 = 1 := by simp [B, f, hadj]
  have hB10 : B 1 0 = 1 := by simp [B, f, hadj.symm]
  have hB11 : B 1 1 = 0 := by simp [B, f]
  have hdet : B.det = -1 := by
    rw [Matrix.det_fin_two, hB00, hB01, hB10, hB11]
    ring
  have hrkB : B.rank = 2 := by
    rw [Matrix.rank_of_det_ne_zero (by rw [hdet]; norm_num), Fintype.card_fin]
  have hle : B.rank ≤ rkA G := Matrix.rank_submatrix_le (G.adjMatrix ℝ) f f
  omega

end MetricAndRank

end SpectralRandic
