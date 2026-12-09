import QuantumJohnson.Isotypic
import QuantumJohnson.TraceBound

open scoped Matrix BigOperators ComplexOrder

namespace QuantumJohnson

/-!
# §4. Multi-Orbit Commutant Optimization (Theorem 4 and Proposition 5)

Formalizes §4 of the paper (lines 90–126):
- For a point-`t`-transitive subgroup `K ≤ S_v` (`t ≤ k`), decompose `Block X k` into `K`-orbits
  `𝒪_j` of sizes `n_j`, with base block `B_j ∈ 𝒪_j`, stabilizer `L_j = Stab_K(B_j)`, and
  isotypic decomposition `V_{B_j} ≅ ⨁_σ ℂ^{a_{jσ}} ⊗ W_{jσ}` (which always exists by
  `exists_isotypicDecomp`).
- `cStar = min_{j, σ} n_j r_{jσ}`.
- **Theorem 4**:
  1. Every `K`-invariant nonzero positive element has strength `t` and `esize(χ) ≥ d c_*`
     (`theorem4_lower_bound`).
  2. The minimum `d c_*` is attained (`theorem4_attained`).
  3. After fixing the positive scale (`hReal χ = 1`), the set of `K`-invariant minimizers is in
     canonical bijection with `⨆_{(j,σ) : n_j r_{jσ} = c_*} ℂP^{a_{jσ} - 1}`
     (`theorem4_minimizer_equiv`), and every minimizer is supported on a single minimizing orbit
     with base matrix `c • Q ⊗ I_{r_{jσ}}` for a rank-one projection `Q` (`theorem4_minimizer_structure`).
- **Proposition 5** (`proposition5_point_k_transitive`):
  If `K` is point-`k`-transitive, it is transitive on all `k`-element blocks (one orbit of size
  `M`), the `K`-invariant minimum is `M d r_*`, and it attains the full-space lower bound `M d`
  iff `r_* = 1`.
-/

section MultiOrbitSetup

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {k : ℕ}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (D : QJData X k ι) (K : Subgroup (Equiv.Perm X))

/-- Index type of `K`-orbits on `Block X k`. -/
abbrev OrbitIdx (X : Type*) [Fintype X] [DecidableEq X] (k : ℕ)
    (K : Subgroup (Equiv.Perm X)) :=
  MulAction.orbitRel.Quotient K (Block X k)

noncomputable instance : Fintype (OrbitIdx X k K) := by
  classical
  exact Quotient.fintype (MulAction.orbitRel K (Block X k))

/-- Chosen base block `B_j ∈ 𝒪_j` for each `K`-orbit `j`. -/
noncomputable def orbitRep (j : OrbitIdx X k K) : Block X k :=
  Quotient.out j

lemma orbitRep_mk (j : OrbitIdx X k K) :
    Quotient.mk (MulAction.orbitRel K (Block X k)) (orbitRep K j) = j :=
  Quotient.out_eq j

/-- The finite set of blocks in orbit `j`. -/
noncomputable def orbitFinset (j : OrbitIdx X k K) : Finset (Block X k) := by
  classical
  exact Finset.univ.filter (fun B => Quotient.mk (MulAction.orbitRel K (Block X k)) B = j)

lemma mem_orbitFinset {j : OrbitIdx X k K} {B : Block X k} :
    B ∈ orbitFinset K j ↔ ∃ g : K, g.1 • orbitRep K j = B := by
  classical
  simp only [orbitFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    have hrel : (MulAction.orbitRel K (Block X k)).r B (orbitRep K j) :=
      Quotient.exact (h.trans (orbitRep_mk K j).symm)
    rcases hrel with ⟨g, hg⟩
    exact ⟨g, hg⟩
  · rintro ⟨g, rfl⟩
    conv_rhs => rw [← orbitRep_mk K j]
    exact Quotient.sound ⟨g, rfl⟩

lemma mem_orbitFinset_mk (B : Block X k) :
    B ∈ orbitFinset K (Quotient.mk (MulAction.orbitRel K (Block X k)) B) := by
  classical
  simp only [orbitFinset, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Orbit size `n_j = |𝒪_j|`. -/
noncomputable def orbitSize (j : OrbitIdx X k K) : ℕ :=
  (orbitFinset K j).card

lemma orbitSize_pos (j : OrbitIdx X k K) : 0 < orbitSize K j := by
  refine Finset.card_pos.mpr ⟨orbitRep K j, (mem_orbitFinset K).mpr ⟨1, one_smul _ _⟩⟩

/-- Set stabilizer `L_j = Stab_K(B_j)` of the base block `B_j`. -/
noncomputable def orbitStab (j : OrbitIdx X k K) : Subgroup K :=
  MulAction.stabilizer K (orbitRep K j)

/-- Restricted unitary fiber representation `ρ_j : L_j →* U(ι)` at the base block `B_j`. -/
noncomputable def localRep (j : OrbitIdx X k K) :
    orbitStab K j →* Matrix.unitaryGroup ι ℂ where
  toFun g := D.U g.1.1 (orbitRep K j)
  map_one' := D.U_one (orbitRep K j)
  map_mul' g₁ g₂ := by
    change D.U (g₁.1.1 * g₂.1.1) (orbitRep K j) = _
    rw [D.U_mul]
    have hg₂ : g₂.1.1 • orbitRep K j = orbitRep K j := g₂.2
    rw [hg₂]

/-- Total branch index `(j, σ)` across all `K`-orbits `j` and local irreducible types `σ`. -/
abbrev Branch (iso : ∀ j : OrbitIdx X k K, IsotypicDecomp (localRep D K j)) :=
  Σ j : OrbitIdx X k K, (iso j).Sigma

/-- Orbit-weighted irreducible dimension `n_j * r_{jσ}`. -/
noncomputable def branchWeight (iso : ∀ j : OrbitIdx X k K, IsotypicDecomp (localRep D K j))
    (p : Branch D K iso) : ℕ :=
  orbitSize K p.1 * (iso p.1).r p.2

lemma branchWeight_pos (iso : ∀ j : OrbitIdx X k K, IsotypicDecomp (localRep D K j))
    (p : Branch D K iso) : 0 < branchWeight D K iso p :=
  Nat.mul_pos (orbitSize_pos K p.1) ((iso p.1).hr p.2)

lemma nonempty_branch (iso : ∀ j : OrbitIdx X k K, IsotypicDecomp (localRep D K j)) :
    Nonempty (Branch D K iso) := by
  obtain ⟨B⟩ := D.nonempty_block
  let j : OrbitIdx X k K := Quotient.mk _ B
  have hi : Nonempty ι := Fintype.card_pos_iff.mp D.hd_pos
  obtain ⟨i⟩ := hi
  exact ⟨⟨j, ((iso j).idxEquiv.symm i).1⟩⟩

/-- The minimum orbit-weighted dimension `c_* = min_{j, σ} n_j r_{jσ}` (paper line 96). -/
noncomputable def cStar (iso : ∀ j : OrbitIdx X k K, IsotypicDecomp (localRep D K j)) : ℕ := by
  classical
  have hne : (Finset.univ : Finset (Branch D K iso)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (nonempty_branch D K iso)
  exact Finset.univ.inf' hne (branchWeight D K iso)

lemma cStar_le (iso : ∀ j : OrbitIdx X k K, IsotypicDecomp (localRep D K j))
    (p : Branch D K iso) : cStar D K iso ≤ branchWeight D K iso p := by
  classical
  exact Finset.inf'_le (branchWeight D K iso) (Finset.mem_univ p)

lemma exists_branch_eq_cStar (iso : ∀ j : OrbitIdx X k K, IsotypicDecomp (localRep D K j)) :
    ∃ p : Branch D K iso, branchWeight D K iso p = cStar D K iso := by
  classical
  have hne : (Finset.univ : Finset (Branch D K iso)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (nonempty_branch D K iso)
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_inf' hne (branchWeight D K iso)
  exact ⟨p, hp.symm⟩

lemma cStar_pos (iso : ∀ j : OrbitIdx X k K, IsotypicDecomp (localRep D K j)) :
    0 < cStar D K iso := by
  obtain ⟨p, hp⟩ := exists_branch_eq_cStar D K iso
  rw [← hp]
  exact branchWeight_pos D K iso p

end MultiOrbitSetup

section Theorem4

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {k : ℕ}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (D : QJData X k ι) (K : Subgroup (Equiv.Perm X))
variable (iso : ∀ j : OrbitIdx X k K, IsotypicDecomp (localRep D K j))

/-- For a `K`-invariant element `χ`, extract its unique multiplicity matrices
`M_{jσ} : Matrix (Fin (a_{jσ})) (Fin (a_{jσ})) ℂ` via Schur's lemma. -/
lemma invariant_exists_unique_multMatrices {χ : QJAlg X k ι}
    (hinv : ∀ g ∈ K, D.act g χ = χ) :
    ∃! M : ∀ p : Branch D K iso, Matrix (Fin ((iso p.1).a p.2)) (Fin ((iso p.1).a p.2)) ℂ,
      ∀ j : OrbitIdx X k K,
        χ (orbitRep K j) =
          (iso j).W.1 * blockDiagComm (iso j).idxEquiv (fun σ => M ⟨j, σ⟩) * star (iso j).W.1 := by
  have hcomm : ∀ j : OrbitIdx X k K, ∀ g : orbitStab K j,
      (localRep D K j g).1 * χ (orbitRep K j) * star (localRep D K j g).1 = χ (orbitRep K j) := by
    intro j g
    have hg : g.1.1⁻¹ • orbitRep K j = orbitRep K j :=
      inv_smul_eq_iff.mpr (show g.1.1 • orbitRep K j = orbitRep K j from g.2).symm
    have h := congrFun (hinv g.1.1 g.1.2) (orbitRep K j)
    dsimp [QJData.act] at h
    rwa [hg] at h
  have hex : ∀ j : OrbitIdx X k K,
      ∃ Mj : ∀ σ : (iso j).Sigma, Matrix (Fin ((iso j).a σ)) (Fin ((iso j).a σ)) ℂ,
        χ (orbitRep K j) = (iso j).W.1 * blockDiagComm (iso j).idxEquiv Mj * star (iso j).W.1 :=
    fun j => (commutant_iff_exists_blockDiagComm (iso j) (χ (orbitRep K j))).mp (hcomm j)
  refine ⟨fun ⟨j, σ⟩ => Classical.choose (hex j) σ, fun j => Classical.choose_spec (hex j), ?_⟩
  intro Y hY
  funext ⟨j, σ⟩
  have heq : (iso j).W.1 * blockDiagComm (iso j).idxEquiv (fun τ => Y ⟨j, τ⟩) * star (iso j).W.1 =
      (iso j).W.1 * blockDiagComm (iso j).idxEquiv (Classical.choose (hex j)) * star (iso j).W.1 :=
    (hY j).symm.trans (Classical.choose_spec (hex j))
  have hcancel : blockDiagComm (iso j).idxEquiv (fun τ => Y ⟨j, τ⟩) =
      blockDiagComm (iso j).idxEquiv (Classical.choose (hex j)) := by
    have h1 := congrArg (fun A => star (iso j).W.1 * A * (iso j).W.1) heq
    have hsimpl : ∀ A : Matrix ι ι ℂ,
        star (iso j).W.1 * ((iso j).W.1 * A * star (iso j).W.1) * (iso j).W.1 = A := fun A => by
      calc
        star (iso j).W.1 * ((iso j).W.1 * A * star (iso j).W.1) * (iso j).W.1
            = (star (iso j).W.1 * (iso j).W.1) * A * (star (iso j).W.1 * (iso j).W.1) := by
              simp only [Matrix.mul_assoc]
        _ = A := by rw [unitary_coe_star_mul, Matrix.one_mul, Matrix.mul_one]
    simpa only [hsimpl] using h1
  exact congrFun (blockDiagComm_injective (iso j).hr (iso j).idxEquiv hcancel) σ

/-- Transporting any family of multiplicity matrices `M_{jσ}` along `K` produces a `K`-invariant
element of `𝒜`. -/
noncomputable def transportMultMatrices
    (M : ∀ p : Branch D K iso, Matrix (Fin ((iso p.1).a p.2)) (Fin ((iso p.1).a p.2)) ℂ) :
    QJAlg X k ι := by
  classical
  exact fun B =>
    let j : OrbitIdx X k K := Quotient.mk (MulAction.orbitRel K (Block X k)) B
    have hB : B ∈ orbitFinset K j := mem_orbitFinset_mk K B
    let g : K := Classical.choose ((mem_orbitFinset K).mp hB)
    let M₀ : Matrix ι ι ℂ :=
      (iso j).W.1 * blockDiagComm (iso j).idxEquiv (fun σ => M ⟨j, σ⟩) * star (iso j).W.1
    (D.U g.1 (orbitRep K j)).1 * M₀ * star (D.U g.1 (orbitRep K j)).1

lemma transportMultMatrices_apply
    (M : ∀ p : Branch D K iso, Matrix (Fin ((iso p.1).a p.2)) (Fin ((iso p.1).a p.2)) ℂ)
    (j : OrbitIdx X k K) (g : K) :
    transportMultMatrices D K iso M (g.1 • orbitRep K j) =
      (D.U g.1 (orbitRep K j)).1 *
        ((iso j).W.1 * blockDiagComm (iso j).idxEquiv (fun σ => M ⟨j, σ⟩) * star (iso j).W.1) *
        star (D.U g.1 (orbitRep K j)).1 := by
  classical
  have hj : Quotient.mk (MulAction.orbitRel K (Block X k)) (g.1 • orbitRep K j) = j := by
    conv_rhs => rw [← orbitRep_mk K j]
    exact Quotient.sound ⟨g, rfl⟩
  let M₀ (j' : OrbitIdx X k K) : Matrix ι ι ℂ :=
    (iso j').W.1 * blockDiagComm (iso j').idxEquiv (fun σ => M ⟨j', σ⟩) * star (iso j').W.1
  have hcomm : ∀ (j' : OrbitIdx X k K) (h : orbitStab K j'),
      (D.U h.1.1 (orbitRep K j')).1 * M₀ j' * star (D.U h.1.1 (orbitRep K j')).1 = M₀ j' := fun j' h =>
    (commutant_iff_exists_blockDiagComm (iso j') (M₀ j')).mpr ⟨fun σ => M ⟨j', σ⟩, rfl⟩ h
  dsimp [transportMultMatrices]
  generalize_proofs hB
  set j' : OrbitIdx X k K := Quotient.mk (MulAction.orbitRel K (Block X k)) (g.1 • orbitRep K j)
  set g₁ : K := Classical.choose hB
  have hg₁ : g₁.1 • orbitRep K j' = g.1 • orbitRep K j := Classical.choose_spec hB
  have hsub : ∀ {j₁ j₂ : OrbitIdx X k K} (hjeq : j₁ = j₂) (g₁ g₂ : K),
      g₁.1 • orbitRep K j₁ = g₂.1 • orbitRep K j₂ →
      (D.U g₁.1 (orbitRep K j₁)).1 * M₀ j₁ * star (D.U g₁.1 (orbitRep K j₁)).1 =
      (D.U g₂.1 (orbitRep K j₂)).1 * M₀ j₂ * star (D.U g₂.1 (orbitRep K j₂)).1 := by
    intro j₁ j₂ hjeq g₁ g₂ hge
    subst hjeq
    let h_el : K := g₂⁻¹ * g₁
    have hh : h_el ∈ orbitStab K j₁ := by
      change (g₂.1⁻¹ * g₁.1) • orbitRep K j₁ = orbitRep K j₁
      rw [mul_smul, hge, inv_smul_smul]
    have hg₁_eq : g₁.1 = g₂.1 * h_el.1 := by change g₁.1 = g₂.1 * (g₂.1⁻¹ * g₁.1); group
    rw [hg₁_eq, D.U_mul, show h_el.1 • orbitRep K j₁ = orbitRep K j₁ from hh]
    simp only [Submonoid.coe_mul, star_mul, Matrix.mul_assoc]
    have hc := hcomm j₁ ⟨h_el, hh⟩
    calc
      (D.U g₂.1 (orbitRep K j₁)).1 * ((D.U h_el.1 (orbitRep K j₁)).1 *
          (M₀ j₁ * (star (D.U h_el.1 (orbitRep K j₁)).1 * star (D.U g₂.1 (orbitRep K j₁)).1)))
          = (D.U g₂.1 (orbitRep K j₁)).1 *
              ((D.U h_el.1 (orbitRep K j₁)).1 * M₀ j₁ * star (D.U h_el.1 (orbitRep K j₁)).1) *
              star (D.U g₂.1 (orbitRep K j₁)).1 := by simp only [Matrix.mul_assoc]
      _ = (D.U g₂.1 (orbitRep K j₁)).1 * M₀ j₁ * star (D.U g₂.1 (orbitRep K j₁)).1 := by rw [hc]
      _ = (D.U g₂.1 (orbitRep K j₁)).1 * (M₀ j₁ * star (D.U g₂.1 (orbitRep K j₁)).1) := by rw [Matrix.mul_assoc]
  exact hsub hj g₁ g hg₁

lemma transportMultMatrices_invariant
    (M : ∀ p : Branch D K iso, Matrix (Fin ((iso p.1).a p.2)) (Fin ((iso p.1).a p.2)) ℂ) :
    ∀ g ∈ K, D.act g (transportMultMatrices D K iso M) = transportMultMatrices D K iso M := by
  intro g hg
  funext B
  let j : OrbitIdx X k K := Quotient.mk (MulAction.orbitRel K (Block X k)) B
  have hB : B ∈ orbitFinset K j := mem_orbitFinset_mk K B
  obtain ⟨g₀, hg₀⟩ := (mem_orbitFinset K).mp hB
  rw [← hg₀]
  dsimp [QJData.act]
  have hinv_smul : g⁻¹ • (g₀.1 • orbitRep K j) = (⟨g, hg⟩⁻¹ * g₀ : K).1 • orbitRep K j := by
    change g⁻¹ • (g₀.1 • orbitRep K j) = (g⁻¹ * g₀.1) • orbitRep K j
    rw [mul_smul]
  rw [hinv_smul, transportMultMatrices_apply D K iso M j (⟨g, hg⟩⁻¹ * g₀),
    transportMultMatrices_apply D K iso M j g₀]
  have hU : D.U g ((⟨g, hg⟩⁻¹ * g₀ : K).1 • orbitRep K j) *
      D.U (⟨g, hg⟩⁻¹ * g₀ : K).1 (orbitRep K j) = D.U g₀.1 (orbitRep K j) := by
    rw [← D.U_mul]
    congr 1
    change g * (g⁻¹ * g₀.1) = g₀.1
    group
  calc
    (D.U g ((⟨g, hg⟩⁻¹ * g₀ : K).1 • orbitRep K j)).1 *
        ((D.U (⟨g, hg⟩⁻¹ * g₀ : K).1 (orbitRep K j)).1 *
          ((iso j).W.1 * blockDiagComm (iso j).idxEquiv (fun σ => M ⟨j, σ⟩) * star (iso j).W.1) *
          star (D.U (⟨g, hg⟩⁻¹ * g₀ : K).1 (orbitRep K j)).1) *
        star (D.U g ((⟨g, hg⟩⁻¹ * g₀ : K).1 • orbitRep K j)).1
        = (D.U g ((⟨g, hg⟩⁻¹ * g₀ : K).1 • orbitRep K j) *
            D.U (⟨g, hg⟩⁻¹ * g₀ : K).1 (orbitRep K j)).1 *
          ((iso j).W.1 * blockDiagComm (iso j).idxEquiv (fun σ => M ⟨j, σ⟩) * star (iso j).W.1) *
          star (D.U g ((⟨g, hg⟩⁻¹ * g₀ : K).1 • orbitRep K j) *
            D.U (⟨g, hg⟩⁻¹ * g₀ : K).1 (orbitRep K j)).1 := by
          simp only [Submonoid.coe_mul, star_mul, Matrix.mul_assoc]
    _ = _ := by rw [hU]

lemma invariant_eq_transportMultMatrices {χ : QJAlg X k ι}
    (hinv : ∀ g ∈ K, D.act g χ = χ)
    (M : ∀ p : Branch D K iso, Matrix (Fin ((iso p.1).a p.2)) (Fin ((iso p.1).a p.2)) ℂ)
    (hM : ∀ j : OrbitIdx X k K,
      χ (orbitRep K j) =
        (iso j).W.1 * blockDiagComm (iso j).idxEquiv (fun σ => M ⟨j, σ⟩) * star (iso j).W.1) :
    χ = transportMultMatrices D K iso M := by
  funext B
  let j : OrbitIdx X k K := Quotient.mk (MulAction.orbitRel K (Block X k)) B
  have hB : B ∈ orbitFinset K j := mem_orbitFinset_mk K B
  obtain ⟨g, hg⟩ := (mem_orbitFinset K).mp hB
  rw [← hg, transportMultMatrices_apply D K iso M j g, ← hM j]
  have h := congrFun (hinv g.1 g.2) (g.1 • orbitRep K j)
  dsimp [QJData.act] at h
  simpa using h.symm

/-- Trace and squared-trace decomposition of a `K`-invariant element in terms of its multiplicity
matrices `M_{jσ}` (paper §4, eqs. 9–10). -/
lemma invariant_trace_and_sq_formulas
    (M : ∀ p : Branch D K iso, Matrix (Fin ((iso p.1).a p.2)) (Fin ((iso p.1).a p.2)) ℂ) :
    let χ := transportMultMatrices D K iso M
    (D.IsPos χ ↔ ∀ p : Branch D K iso, (M p).PosSemidef) ∧
    (∑ B : Block X k, (χ B).trace.re =
      ∑ p : Branch D K iso, (branchWeight D K iso p : ℝ) * (M p).trace.re) ∧
    (∑ B : Block X k, (χ B * χ B).trace.re =
      ∑ p : Branch D K iso, (branchWeight D K iso p : ℝ) * (M p * M p).trace.re) := by
  classical
  intro χ
  have hpos_iff : D.IsPos χ ↔ ∀ p : Branch D K iso, (M p).PosSemidef := by
    constructor
    · intro hpos ⟨j, σ⟩
      have hB : (χ (orbitRep K j)).PosSemidef := hpos (orbitRep K j)
      have hrep : χ (orbitRep K j) =
          (iso j).W.1 * blockDiagComm (iso j).idxEquiv (fun τ => M ⟨j, τ⟩) * star (iso j).W.1 := by
        have := transportMultMatrices_apply D K iso M j 1
        simpa [D.U_one] using this
      rw [hrep] at hB
      have hconj := posSemidef_conj_unitary hB (star (iso j).W)
      have hsimpl : (star (iso j).W).1 *
          ((iso j).W.1 * blockDiagComm (iso j).idxEquiv (fun τ => M ⟨j, τ⟩) * star (iso j).W.1) *
          star (star (iso j).W).1 = blockDiagComm (iso j).idxEquiv (fun τ => M ⟨j, τ⟩) := by
        have hs : (star (iso j).W).1 = star (iso j).W.1 := rfl
        rw [hs, star_star]
        calc
          star (iso j).W.1 * ((iso j).W.1 * blockDiagComm (iso j).idxEquiv (fun τ => M ⟨j, τ⟩) *
              star (iso j).W.1) * (iso j).W.1
              = (star (iso j).W.1 * (iso j).W.1) *
                  blockDiagComm (iso j).idxEquiv (fun τ => M ⟨j, τ⟩) *
                  (star (iso j).W.1 * (iso j).W.1) := by simp only [Matrix.mul_assoc]
          _ = blockDiagComm (iso j).idxEquiv (fun τ => M ⟨j, τ⟩) := by
                rw [unitary_coe_star_mul, Matrix.one_mul, Matrix.mul_one]
      rw [hsimpl] at hconj
      exact (blockDiagComm_posSemidef_iff (iso j).hr (iso j).idxEquiv _).mp hconj σ
    · intro hM B
      let j : OrbitIdx X k K := Quotient.mk (MulAction.orbitRel K (Block X k)) B
      have hB : B ∈ orbitFinset K j := mem_orbitFinset_mk K B
      obtain ⟨g, hg⟩ := (mem_orbitFinset K).mp hB
      dsimp only [χ]
      rw [← hg, transportMultMatrices_apply D K iso M j g]
      refine posSemidef_conj_unitary (posSemidef_conj_unitary ?_ (iso j).W) _
      exact (blockDiagComm_posSemidef_iff (iso j).hr (iso j).idxEquiv _).mpr fun σ => hM ⟨j, σ⟩
  have hsum_orbits : ∀ f : Block X k → ℝ,
      (∀ j : OrbitIdx X k K, ∀ B ∈ orbitFinset K j, f B = f (orbitRep K j)) →
      ∑ B : Block X k, f B = ∑ j : OrbitIdx X k K, (orbitSize K j : ℝ) * f (orbitRep K j) := by
    intro f hf
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun B : Block X k => Quotient.mk (MulAction.orbitRel K (Block X k)) B)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc
      ∑ B ∈ orbitFinset K j, f B = ∑ _B ∈ orbitFinset K j, f (orbitRep K j) :=
        Finset.sum_congr rfl fun B hB => hf j B hB
      _ = (orbitSize K j : ℝ) * f (orbitRep K j) := by simp [orbitSize]
  have htr_orb : ∀ j : OrbitIdx X k K, ∀ B ∈ orbitFinset K j,
      (χ B).trace.re = ∑ σ : (iso j).Sigma, ((iso j).r σ : ℝ) * (M ⟨j, σ⟩).trace.re := by
    intro j B hB
    obtain ⟨g, rfl⟩ := (mem_orbitFinset K).mp hB
    dsimp only [χ]
    rw [transportMultMatrices_apply D K iso M j g, trace_conj_unitary, trace_conj_unitary,
      blockDiagComm_trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun σ _ => by simp
  have htr_sq_orb : ∀ j : OrbitIdx X k K, ∀ B ∈ orbitFinset K j,
      (χ B * χ B).trace.re =
        ∑ σ : (iso j).Sigma, ((iso j).r σ : ℝ) * (M ⟨j, σ⟩ * M ⟨j, σ⟩).trace.re := by
    intro j B hB
    obtain ⟨g, rfl⟩ := (mem_orbitFinset K).mp hB
    dsimp only [χ]
    rw [transportMultMatrices_apply D K iso M j g, unitary_conj_mul, unitary_conj_mul,
      blockDiagComm_mul, trace_conj_unitary, trace_conj_unitary, blockDiagComm_trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun σ _ => by simp
  refine ⟨hpos_iff, ?_, ?_⟩
  · rw [hsum_orbits (fun B => (χ B).trace.re) (fun j B hB => by
        dsimp only
        rw [htr_orb j B hB, htr_orb j (orbitRep K j) ((mem_orbitFinset K).mpr ⟨1, one_smul _ _⟩)])]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [htr_orb j (orbitRep K j) ((mem_orbitFinset K).mpr ⟨1, one_smul _ _⟩), Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => by
      simp only [branchWeight, Nat.cast_mul]; ring
  · rw [hsum_orbits (fun B => (χ B * χ B).trace.re) (fun j B hB => by
        dsimp only
        rw [htr_sq_orb j B hB, htr_sq_orb j (orbitRep K j) ((mem_orbitFinset K).mpr ⟨1, one_smul _ _⟩)])]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [htr_sq_orb j (orbitRep K j) ((mem_orbitFinset K).mpr ⟨1, one_smul _ _⟩), Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => by
      simp only [branchWeight, Nat.cast_mul]; ring

/-- **Theorem 4 (part 1 — strength & lower bound, paper lines 98–118)**:
If `K` is point-`t`-transitive (`t ≤ k`), every `K`-invariant nonzero positive element `χ` has
strength `t` and satisfies `esize(χ) ≥ d c_*`. -/
theorem theorem4_lower_bound {t : ℕ} (ht : t ≤ k) (hK : IsPointTransitive X K t)
    {χ : QJAlg X k ι} (hinv : ∀ g ∈ K, D.act g χ = χ) (hpos : D.IsPosNonzero χ) :
    D.HasStrength t χ ∧ (Fintype.card ι : ℝ) * (cStar D K iso : ℝ) ≤ D.esize χ := by
  letI : DecidableEq (Branch D K iso) := Classical.decEq _
  have hstr : D.HasStrength t χ := D.hasStrength_of_pointTransitive ht hK hpos hinv
  refine ⟨hstr, ?_⟩
  obtain ⟨M, hM, _⟩ := invariant_exists_unique_multMatrices D K iso hinv
  have hχ_eq : χ = transportMultMatrices D K iso M :=
    invariant_eq_transportMultMatrices D K iso hinv M hM
  obtain ⟨hpos_iff, htr, htr_sq⟩ := invariant_trace_and_sq_formulas D K iso M
  rw [← hχ_eq] at hpos_iff htr htr_sq
  have hMpos : ∀ p : Branch D K iso, (M p).PosSemidef := hpos_iff.mp hpos.1
  let u : Branch D K iso → ℝ := fun p => (branchWeight D K iso p : ℝ) * (M p).trace.re
  have hu_nonneg : ∀ p, 0 ≤ u p := fun p =>
    mul_nonneg (Nat.cast_nonneg _) (posSemidef_trace_re_nonneg (hMpos p))
  set S : ℝ := ∑ p : Branch D K iso, u p
  have hPpos : 0 < ∑ B : Block X k, (χ B * χ B).trace.re := sum_trace_sq_re_pos D hpos
  have hcpos : (0 : ℝ) < (cStar D K iso : ℝ) := Nat.cast_pos.mpr (cStar_pos D K iso)
  have hbound : ∑ B : Block X k, (χ B * χ B).trace.re ≤ S ^ 2 / (cStar D K iso : ℝ) := by
    rw [htr_sq]
    calc
      ∑ p : Branch D K iso, (branchWeight D K iso p : ℝ) * (M p * M p).trace.re
          ≤ ∑ p : Branch D K iso, (u p) ^ 2 / (branchWeight D K iso p : ℝ) := by
            refine Finset.sum_le_sum fun p _ => ?_
            have hwpos : (0 : ℝ) < branchWeight D K iso p :=
              Nat.cast_pos.mpr (branchWeight_pos D K iso p)
            have h1 := posSemidef_trace_sq_re_le_sq_trace_re (hMpos p)
            rw [le_div_iff₀ hwpos]
            dsimp [u]
            nlinarith [sq_nonneg (branchWeight D K iso p : ℝ)]
      _ ≤ ∑ p : Branch D K iso, (u p) ^ 2 / (cStar D K iso : ℝ) := by
            refine Finset.sum_le_sum fun p _ => ?_
            have hle : (cStar D K iso : ℝ) ≤ (branchWeight D K iso p : ℝ) := by
              exact_mod_cast cStar_le D K iso p
            exact div_le_div_of_nonneg_left (sq_nonneg _) hcpos hle
      _ = (∑ p : Branch D K iso, (u p) ^ 2) / (cStar D K iso : ℝ) := by rw [← Finset.sum_div]
      _ ≤ S ^ 2 / (cStar D K iso : ℝ) :=
            div_le_div_of_nonneg_right (sum_sq_le_sq_sum_of_nonneg hu_nonneg) (le_of_lt hcpos)
  rw [D.esize_eq_dim_mul, htr, le_div_iff₀ hPpos]
  have hd_nonneg : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hcne : (cStar D K iso : ℝ) ≠ 0 := ne_of_gt hcpos
  have h1 : (Fintype.card ι : ℝ) * (cStar D K iso : ℝ) * ∑ B : Block X k, (χ B * χ B).trace.re ≤
      (Fintype.card ι : ℝ) * (cStar D K iso : ℝ) * (S ^ 2 / (cStar D K iso : ℝ)) :=
    mul_le_mul_of_nonneg_left hbound (mul_nonneg hd_nonneg (le_of_lt hcpos))
  have h2 : (Fintype.card ι : ℝ) * (cStar D K iso : ℝ) * (S ^ 2 / (cStar D K iso : ℝ)) =
      (Fintype.card ι : ℝ) * S ^ 2 := by
    field_simp [hcne]; ring
  linarith

/-- Single-branch multiplicity family placing `scale • Q` at branch `p₀` and `0` elsewhere. -/
noncomputable def singleBranchFamily (p₀ : Branch D K iso)
    (Q : Matrix (Fin ((iso p₀.1).a p₀.2)) (Fin ((iso p₀.1).a p₀.2)) ℂ) :
    ∀ p : Branch D K iso, Matrix (Fin ((iso p.1).a p.2)) (Fin ((iso p.1).a p.2)) ℂ := by
  classical
  exact fun p => if h : p = p₀ then h ▸ Q else 0

lemma singleBranchFamily_self (p₀ : Branch D K iso)
    (Q : Matrix (Fin ((iso p₀.1).a p₀.2)) (Fin ((iso p₀.1).a p₀.2)) ℂ) :
    singleBranchFamily D K iso p₀ Q p₀ = Q := by
  unfold singleBranchFamily
  rw [dif_pos rfl]

lemma singleBranchFamily_ne (p₀ : Branch D K iso)
    (Q : Matrix (Fin ((iso p₀.1).a p₀.2)) (Fin ((iso p₀.1).a p₀.2)) ℂ)
    {p : Branch D K iso} (hp : p ≠ p₀) :
    singleBranchFamily D K iso p₀ Q p = 0 := by
  unfold singleBranchFamily
  rw [dif_neg hp]

/-- Construct a normalized `K`-invariant minimizer from a minimizing branch `p₀` and a rank-one
projection `Q : ProjRankOne (a p₀)` (paper §4, lines 101–104). -/
noncomputable def mkMinimizer
    (p₀ : { p : Branch D K iso // branchWeight D K iso p = cStar D K iso })
    (Q : ProjRankOne ((iso p₀.1.1).a p₀.1.2)) : QJAlg X k ι :=
  let scale : ℝ := ((Fintype.card ι : ℝ) * (cStar D K iso : ℝ))⁻¹
  transportMultMatrices D K iso (singleBranchFamily D K iso p₀.1 ((scale : ℂ) • Q.1))

lemma mkMinimizer_props
    (p₀ : { p : Branch D K iso // branchWeight D K iso p = cStar D K iso })
    (Q : ProjRankOne ((iso p₀.1.1).a p₀.1.2)) :
    let χ := mkMinimizer D K iso p₀ Q
    (∀ g ∈ K, D.act g χ = χ) ∧
    D.IsPosNonzero χ ∧
    D.hReal χ = 1 ∧
    D.esize χ = (Fintype.card ι : ℝ) * (cStar D K iso : ℝ) ∧
    (∀ B : Block X k, B ∉ orbitFinset K p₀.1.1 → χ B = 0) := by
  classical
  intro χ
  let scale : ℝ := ((Fintype.card ι : ℝ) * (cStar D K iso : ℝ))⁻¹
  have hdpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr D.hd_pos
  have hcpos : (0 : ℝ) < cStar D K iso := Nat.cast_pos.mpr (cStar_pos D K iso)
  have hscale_pos : 0 < scale := inv_pos.mpr (mul_pos hdpos hcpos)
  let M := singleBranchFamily D K iso p₀.1 ((scale : ℂ) • Q.1)
  have hinv := transportMultMatrices_invariant D K iso M
  obtain ⟨hpos_iff, htr, htr_sq⟩ := invariant_trace_and_sq_formulas D K iso M
  have hQ_pos : ((scale : ℂ) • Q.1).PosSemidef := by
    refine ⟨?_, fun v => ?_⟩
    · change ((scale : ℂ) • Q.1)ᴴ = (scale : ℂ) • Q.1
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Q.2.1.1.eq]
    · rw [Matrix.smul_mulVec_assoc, dotProduct_smul, smul_eq_mul]
      exact mul_nonneg (by exact_mod_cast le_of_lt hscale_pos) (Q.2.1.2 v)
  have hMpos : ∀ p : Branch D K iso, (M p).PosSemidef := by
    intro p
    dsimp [M, singleBranchFamily]
    split_ifs with h
    · subst h; exact hQ_pos
    · exact Matrix.PosSemidef.zero
  have htr_Q : ((scale : ℂ) • Q.1).trace.re = scale := by
    rw [Matrix.trace_smul, Q.2.2.2, smul_eq_mul, mul_one, Complex.ofReal_re]
  have hQ_ne : Q.1 ≠ 0 := by
    intro h0; have := Q.2.2.2; simp [h0] at this
  have htr_Q_sq : (((scale : ℂ) • Q.1) * ((scale : ℂ) • Q.1)).trace.re = scale ^ 2 := by
    have h1 := (posSemidef_trace_sq_re_eq_sq_trace_re_iff Q.2.1 hQ_ne).mpr Q.2.2.1
    rw [Q.2.2.2, Complex.one_re, one_pow] at h1
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
    have hQ2_re : (Q.1 * Q.1).trace = ((Q.1 * Q.1).trace.re : ℂ) := posSemidef_trace_sq_eq_ofReal_re Q.2.1
    rw [hQ2_re, h1, Complex.ofReal_one, mul_one, ← Complex.ofReal_mul, Complex.ofReal_re, sq]
  have htr_val : ∑ B : Block X k, (χ B).trace.re = (Fintype.card ι : ℝ)⁻¹ := by
    change ∑ B : Block X k, (transportMultMatrices D K iso M B).trace.re = (Fintype.card ι : ℝ)⁻¹
    rw [htr, Finset.sum_eq_single p₀.1]
    · have hMp : M p₀.1 = (scale : ℂ) • Q.1 := singleBranchFamily_self D K iso p₀.1 _
      rw [hMp, htr_Q, p₀.2]
      dsimp [scale]
      have hd0 : (Fintype.card ι : ℝ) ≠ 0 := ne_of_gt hdpos
      have hc0 : (cStar D K iso : ℝ) ≠ 0 := ne_of_gt hcpos
      field_simp [hd0, hc0]; ring
    · intro p _ hp
      rw [show M p = 0 from singleBranchFamily_ne D K iso p₀.1 _ hp]
      simp
    · intro hc; exact absurd (Finset.mem_univ p₀.1) hc
  have htr_sq_val : ∑ B : Block X k, (χ B * χ B).trace.re =
      ((Fintype.card ι : ℝ) ^ 2 * (cStar D K iso : ℝ))⁻¹ := by
    change ∑ B : Block X k, (transportMultMatrices D K iso M B * transportMultMatrices D K iso M B).trace.re = _
    rw [htr_sq, Finset.sum_eq_single p₀.1]
    · have hMp : M p₀.1 = (scale : ℂ) • Q.1 := singleBranchFamily_self D K iso p₀.1 _
      rw [hMp, htr_Q_sq, p₀.2]
      dsimp [scale]
      have hd0 : (Fintype.card ι : ℝ) ≠ 0 := ne_of_gt hdpos
      have hc0 : (cStar D K iso : ℝ) ≠ 0 := ne_of_gt hcpos
      field_simp [hd0, hc0]; ring
    · intro p _ hp
      rw [show M p = 0 from singleBranchFamily_ne D K iso p₀.1 _ hp]
      simp
    · intro hc; exact absurd (Finset.mem_univ p₀.1) hc
  have hhReal : D.hReal χ = 1 := by
    unfold QJData.hReal
    rw [htr_val, mul_inv_cancel₀ (ne_of_gt hdpos)]
  have hχ_ne : χ ≠ 0 := by
    intro h0; simp [h0, QJData.hReal] at hhReal
  have hesize : D.esize χ = (Fintype.card ι : ℝ) * (cStar D K iso : ℝ) := by
    rw [D.esize_eq_dim_mul, htr_val, htr_sq_val]
    have hd0 : (Fintype.card ι : ℝ) ≠ 0 := ne_of_gt hdpos
    have hc0 : (cStar D K iso : ℝ) ≠ 0 := ne_of_gt hcpos
    field_simp [hd0, hc0]; ring
  have hoff_zero : ∀ B : Block X k, B ∉ orbitFinset K p₀.1.1 → χ B = 0 := by
    intro B hB
    let j : OrbitIdx X k K := Quotient.mk (MulAction.orbitRel K (Block X k)) B
    have hBj : B ∈ orbitFinset K j := mem_orbitFinset_mk K B
    have hne : j ≠ p₀.1.1 := fun heq => hB (heq ▸ hBj)
    obtain ⟨g, hg⟩ := (mem_orbitFinset K).mp hBj
    rw [← hg]
    change transportMultMatrices D K iso M (g.1 • orbitRep K j) = 0
    rw [transportMultMatrices_apply D K iso M j g]
    have hzero : blockDiagComm (iso j).idxEquiv (fun σ => M ⟨j, σ⟩) = 0 := by
      ext a b
      obtain ⟨⟨σ, p, u⟩, rfl⟩ := (iso j).idxEquiv.surjective a
      obtain ⟨⟨τ, q, v⟩, rfl⟩ := (iso j).idxEquiv.surjective b
      rw [blockDiagComm_apply_equiv]
      split_ifs with h1 h2
      · have hne' : (⟨j, σ⟩ : Branch D K iso) ≠ p₀.1 := fun h => hne (congrArg Sigma.fst h)
        rw [show M ⟨j, σ⟩ = 0 from singleBranchFamily_ne D K iso p₀.1 _ hne']
        rfl
      · rfl
      · rfl
    rw [hzero]; simp
  exact ⟨hinv, ⟨hpos_iff.mpr hMpos, hχ_ne⟩, hhReal, hesize, hoff_zero⟩

/-- **Theorem 4 (part 2 — attainment, paper line 99)**:
The minimum `d c_*` is attained by a `K`-invariant nonzero positive element (which has strength `t`). -/
theorem theorem4_attained {t : ℕ} (ht : t ≤ k) (hK : IsPointTransitive X K t) :
    ∃ χ : QJAlg X k ι,
      (∀ g ∈ K, D.act g χ = χ) ∧ D.IsPosNonzero χ ∧ D.HasStrength t χ ∧
      D.esize χ = (Fintype.card ι : ℝ) * (cStar D K iso : ℝ) := by
  obtain ⟨p₀, hp₀⟩ := exists_branch_eq_cStar D K iso
  have ha0 : 0 < (iso p₀.1).a p₀.2 := (iso p₀.1).ha p₀.2
  let i₀ : Fin ((iso p₀.1).a p₀.2) := ⟨0, ha0⟩
  let e₀ : Fin ((iso p₀.1).a p₀.2) → ℂ := Pi.single i₀ 1
  have he₀_ne : e₀ ≠ 0 := by
    intro h0; exact one_ne_zero (α := ℂ) (by simpa [e₀] using congrFun h0 i₀)
  let Q : ProjRankOne ((iso p₀.1).a p₀.2) :=
    ⟨outerProj e₀, outerProj_posSemidef e₀, rank_outerProj_of_ne_zero he₀_ne, by
      rw [trace_outerProj, Finset.sum_eq_single i₀]
      · simp [e₀]
      · intro j _ hj; simp [e₀, Pi.single_eq_of_ne hj]
      · intro hc; exact absurd (Finset.mem_univ i₀) hc⟩
  have hprops := mkMinimizer_props D K iso ⟨p₀, hp₀⟩ Q
  refine ⟨mkMinimizer D K iso ⟨p₀, hp₀⟩ Q, hprops.1, hprops.2.1,
    D.hasStrength_of_pointTransitive ht hK hprops.2.1 hprops.1, hprops.2.2.2.1⟩

/-- **Theorem 4 (part 3 — minimizer structure, paper line 104)**:
Every `K`-invariant nonzero positive element attaining `esize(χ) = d c_*` is supported on a
single minimizing orbit `𝒪_j`, zero on all other orbits, and its base matrix at `B_j` is
`W_j (c • Q ⊗ I_{r_{jσ}}) W_j^*` for a unique minimizing branch `(j, σ)`, positive scalar `c > 0`,
and rank-one projection `Q : ProjRankOne (a_{jσ})`. -/
theorem theorem4_minimizer_structure {χ : QJAlg X k ι}
    (hinv : ∀ g ∈ K, D.act g χ = χ) (hpos : D.IsPosNonzero χ)
    (hmin : D.esize χ = (Fintype.card ι : ℝ) * (cStar D K iso : ℝ)) :
    ∃ (p₀ : { p : Branch D K iso // branchWeight D K iso p = cStar D K iso })
      (Q : ProjRankOne ((iso p₀.1.1).a p₀.1.2)),
      χ = ((D.hReal χ : ℝ) : ℂ) • mkMinimizer D K iso p₀ Q := by
  classical
  obtain ⟨M, hM, _⟩ := invariant_exists_unique_multMatrices D K iso hinv
  have hχ_eq : χ = transportMultMatrices D K iso M :=
    invariant_eq_transportMultMatrices D K iso hinv M hM
  obtain ⟨hpos_iff, htr, htr_sq⟩ := invariant_trace_and_sq_formulas D K iso M
  rw [← hχ_eq] at hpos_iff htr htr_sq
  have hMpos : ∀ p : Branch D K iso, (M p).PosSemidef := hpos_iff.mp hpos.1
  let u : Branch D K iso → ℝ := fun p => (branchWeight D K iso p : ℝ) * (M p).trace.re
  have hu_nonneg : ∀ p, 0 ≤ u p := fun p =>
    mul_nonneg (Nat.cast_nonneg _) (posSemidef_trace_re_nonneg (hMpos p))
  set S : ℝ := ∑ p : Branch D K iso, u p
  have hSpos : 0 < S := by rw [← htr]; exact sum_trace_re_pos D hpos
  have hPpos : 0 < ∑ B : Block X k, (χ B * χ B).trace.re := sum_trace_sq_re_pos D hpos
  have hdpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr D.hd_pos
  have hcpos : (0 : ℝ) < cStar D K iso := Nat.cast_pos.mpr (cStar_pos D K iso)
  have hcne : (cStar D K iso : ℝ) ≠ 0 := ne_of_gt hcpos
  rw [D.esize_eq_dim_mul, htr, div_eq_iff (ne_of_gt hPpos)] at hmin
  have hP_eq : ∑ B : Block X k, (χ B * χ B).trace.re = S ^ 2 / (cStar D K iso : ℝ) := by
    apply mul_left_cancel₀ (mul_ne_zero (ne_of_gt hdpos) hcne)
    have h1 : (Fintype.card ι : ℝ) * (cStar D K iso : ℝ) * (S ^ 2 / (cStar D K iso : ℝ)) =
        (Fintype.card ι : ℝ) * S ^ 2 := by field_simp [hcne]; ring
    linarith
  have h1 : ∑ p : Branch D K iso, (branchWeight D K iso p : ℝ) * (M p * M p).trace.re ≤
      ∑ p : Branch D K iso, (u p) ^ 2 / (branchWeight D K iso p : ℝ) := by
    refine Finset.sum_le_sum fun p _ => ?_
    have hwpos : (0 : ℝ) < branchWeight D K iso p := Nat.cast_pos.mpr (branchWeight_pos D K iso p)
    have hp := posSemidef_trace_sq_re_le_sq_trace_re (hMpos p)
    rw [le_div_iff₀ hwpos]; dsimp [u]; nlinarith [sq_nonneg (branchWeight D K iso p : ℝ)]
  have h2 : ∑ p : Branch D K iso, (u p) ^ 2 / (branchWeight D K iso p : ℝ) ≤
      ∑ p : Branch D K iso, (u p) ^ 2 / (cStar D K iso : ℝ) := by
    refine Finset.sum_le_sum fun p _ =>
      div_le_div_of_nonneg_left (sq_nonneg _) hcpos (by exact_mod_cast cStar_le D K iso p)
  have h3 : (∑ p : Branch D K iso, (u p) ^ 2) / (cStar D K iso : ℝ) ≤ S ^ 2 / (cStar D K iso : ℝ) :=
    div_le_div_of_nonneg_right (sum_sq_le_sq_sum_of_nonneg hu_nonneg) (le_of_lt hcpos)
  rw [htr_sq] at hP_eq
  rw [← Finset.sum_div] at h2
  have heq1 : ∑ p : Branch D K iso, (branchWeight D K iso p : ℝ) * (M p * M p).trace.re =
      ∑ p : Branch D K iso, (u p) ^ 2 / (branchWeight D K iso p : ℝ) := by linarith
  have heq2 : ∑ p : Branch D K iso, (u p) ^ 2 / (branchWeight D K iso p : ℝ) =
      ∑ p : Branch D K iso, (u p) ^ 2 / (cStar D K iso : ℝ) := by rw [← Finset.sum_div]; linarith
  have heq3 : ∑ p : Branch D K iso, (u p) ^ 2 = S ^ 2 := by
    have : (∑ p : Branch D K iso, (u p) ^ 2) / (cStar D K iso : ℝ) = S ^ 2 / (cStar D K iso : ℝ) := by
      linarith
    exact div_left_inj' hcne |>.mp this
  have huniq_u := (sum_sq_eq_sq_sum_iff_subsingleton_support hu_nonneg).mp heq3
  have hex_p₀ : ∃ p₀ : Branch D K iso, u p₀ ≠ 0 := by
    by_contra hall; push_neg at hall
    have : S = 0 := Finset.sum_eq_zero fun p _ => hall p
    linarith
  obtain ⟨p₀, hp₀_ne⟩ := hex_p₀
  have hu_zero : ∀ p : Branch D K iso, p ≠ p₀ → u p = 0 := fun p hp => by
    by_contra hne; exact hp (huniq_u p p₀ hne hp₀_ne)
  have hM_zero : ∀ p : Branch D K iso, p ≠ p₀ → M p = 0 := fun p hp => by
    have hu0 := hu_zero p hp
    dsimp [u] at hu0
    have htr0 : (M p).trace.re = 0 :=
      (mul_eq_zero.mp hu0).resolve_left (Nat.cast_ne_zero.mpr (ne_of_gt (branchWeight_pos D K iso p)))
    exact (posSemidef_eq_zero_iff_trace_re_eq_zero (hMpos p)).mpr htr0
  have hw_eq : branchWeight D K iso p₀ = cStar D K iso := by
    have hterm := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
      (f := fun p => (u p) ^ 2 / (branchWeight D K iso p : ℝ))
      (g := fun p => (u p) ^ 2 / (cStar D K iso : ℝ))
      (fun p _ => div_le_div_of_nonneg_left (sq_nonneg _) hcpos (by exact_mod_cast cStar_le D K iso p))).mp
      heq2 p₀ (Finset.mem_univ p₀)
    have hu2_ne : (u p₀) ^ 2 ≠ 0 := pow_ne_zero 2 hp₀_ne
    have hinv_eq : ((branchWeight D K iso p₀ : ℝ))⁻¹ = ((cStar D K iso : ℝ))⁻¹ :=
      mul_left_cancel₀ hu2_ne (by simpa [div_eq_mul_inv] using hterm)
    have hR : (branchWeight D K iso p₀ : ℝ) = (cStar D K iso : ℝ) := inv_injective hinv_eq
    exact_mod_cast hR
  have hM₀_ne : M p₀ ≠ 0 := by
    intro h0; apply hp₀_ne; simp [u, h0]
  have hM₀_rank : (M p₀).rank = 1 := by
    have hterm := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
      (f := fun p => (branchWeight D K iso p : ℝ) * (M p * M p).trace.re)
      (g := fun p => (u p) ^ 2 / (branchWeight D K iso p : ℝ))
      (fun p _ => by
        dsimp only
        have hwpos : (0 : ℝ) < branchWeight D K iso p := Nat.cast_pos.mpr (branchWeight_pos D K iso p)
        have hp := posSemidef_trace_sq_re_le_sq_trace_re (hMpos p)
        rw [le_div_iff₀ hwpos]; dsimp [u]; nlinarith [sq_nonneg (branchWeight D K iso p : ℝ)])).mp
      heq1 p₀ (Finset.mem_univ p₀)
    have hwpos : (0 : ℝ) < branchWeight D K iso p₀ := Nat.cast_pos.mpr (branchWeight_pos D K iso p₀)
    have htr_sq_eq : (M p₀ * M p₀).trace.re = ((M p₀).trace.re) ^ 2 := by
      have h1' : (branchWeight D K iso p₀ : ℝ) ^ 2 * (M p₀ * M p₀).trace.re = (u p₀) ^ 2 := by
        rw [eq_div_iff (ne_of_gt hwpos)] at hterm; linarith
      dsimp [u] at h1'
      have h2' : (branchWeight D K iso p₀ : ℝ) ^ 2 * (M p₀ * M p₀).trace.re =
          (branchWeight D K iso p₀ : ℝ) ^ 2 * ((M p₀).trace.re) ^ 2 := by linarith
      exact mul_left_cancel₀ (pow_ne_zero 2 (ne_of_gt hwpos)) h2'
    exact (posSemidef_trace_sq_re_eq_sq_trace_re_iff (hMpos p₀) hM₀_ne).mp htr_sq_eq
  have hS_eq : S = (cStar D K iso : ℝ) * (M p₀).trace.re := by
    dsimp [S]
    rw [Finset.sum_eq_single p₀]
    · simp [u, hw_eq]
    · intro p _ hp; exact hu_zero p hp
    · intro hc; exact absurd (Finset.mem_univ p₀) hc
  have htr_M₀_pos : 0 < (M p₀).trace.re := (posSemidef_trace_re_pos_iff (hMpos p₀)).mpr hM₀_ne
  let tr₀ : ℝ := (M p₀).trace.re
  let Qmat : Matrix (Fin ((iso p₀.1).a p₀.2)) (Fin ((iso p₀.1).a p₀.2)) ℂ :=
    ((tr₀ : ℂ)⁻¹) • M p₀
  have hQ_pos : Qmat.PosSemidef := by
    refine ⟨?_, fun v => ?_⟩
    · change (((tr₀ : ℂ)⁻¹) • M p₀)ᴴ = ((tr₀ : ℂ)⁻¹) • M p₀
      rw [Matrix.conjTranspose_smul, star_inv₀, Complex.star_def, Complex.conj_ofReal, (hMpos p₀).1.eq]
    · rw [Matrix.smul_mulVec_assoc, dotProduct_smul, smul_eq_mul]
      exact mul_nonneg (by exact_mod_cast inv_nonneg.mpr (le_of_lt htr_M₀_pos)) ((hMpos p₀).2 v)
  have hQ_rank : Qmat.rank = 1 := by
    have htr_inv_ne : (tr₀ : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt htr_M₀_pos))
    have hQ_ne : Qmat ≠ 0 := by
      intro h0; exact hM₀_ne ((smul_eq_zero.mp h0).resolve_left htr_inv_ne)
    rw [← posSemidef_trace_sq_re_eq_sq_trace_re_iff hQ_pos hQ_ne]
    have h1' := (posSemidef_trace_sq_re_eq_sq_trace_re_iff (hMpos p₀) hM₀_ne).mpr hM₀_rank
    have hQtr : Qmat.trace = 1 := by
      dsimp [Qmat]
      rw [Matrix.trace_smul, posSemidef_trace_eq_ofReal_re (hMpos p₀), smul_eq_mul]
      exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt htr_M₀_pos))
    have hQ2tr : (Qmat * Qmat).trace.re = 1 := by
      dsimp [Qmat]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
        posSemidef_trace_sq_eq_ofReal_re (hMpos p₀), h1', smul_eq_mul]
      have hne : (tr₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt htr_M₀_pos)
      have hval : (tr₀ : ℂ)⁻¹ * (tr₀ : ℂ)⁻¹ * ((tr₀ ^ 2 : ℝ) : ℂ) = 1 := by
        push_cast; field_simp [hne]; ring
      rw [hval, Complex.one_re]
    rw [hQ2tr, hQtr, Complex.one_re, one_pow]
  have hQ_tr : Qmat.trace = 1 := by
    dsimp [Qmat]
    rw [Matrix.trace_smul, posSemidef_trace_eq_ofReal_re (hMpos p₀), smul_eq_mul]
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt htr_M₀_pos))
  let Q : ProjRankOne ((iso p₀.1).a p₀.2) := ⟨Qmat, hQ_pos, hQ_rank, hQ_tr⟩
  refine ⟨⟨p₀, hw_eq⟩, Q, ?_⟩
  have hhReal : D.hReal χ = (Fintype.card ι : ℝ) * (cStar D K iso : ℝ) * tr₀ := by
    unfold QJData.hReal
    rw [htr, hS_eq]
    ring
  have hM_eq_smul : ∀ p : Branch D K iso,
      M p = (D.hReal χ : ℂ) •
        singleBranchFamily D K iso p₀ (((((Fintype.card ι : ℝ) * (cStar D K iso : ℝ))⁻¹ : ℝ) : ℂ) • Q.1) p := by
    intro p
    by_cases hp : p = p₀
    · subst hp
      rw [singleBranchFamily_self]
      change M p = (D.hReal χ : ℂ) •
        (((((Fintype.card ι : ℝ) * (cStar D K iso : ℝ))⁻¹ : ℝ) : ℂ) • ((tr₀ : ℂ)⁻¹ • M p))
      rw [smul_smul, smul_smul]
      have hcoef : (D.hReal χ : ℂ) *
          ((((Fintype.card ι : ℝ) * (cStar D K iso : ℝ))⁻¹ : ℝ) : ℂ) * (tr₀ : ℂ)⁻¹ = 1 := by
        rw [hhReal]
        push_cast
        have hdC : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt D.hd_pos)
        have hcC : (cStar D K iso : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (cStar_pos D K iso))
        have htC : (tr₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt htr_M₀_pos)
        field_simp [hdC, hcC, htC]
      rw [hcoef, one_smul]
    · rw [singleBranchFamily_ne D K iso p₀ _ hp, smul_zero, hM_zero p hp]
  funext B
  let j : OrbitIdx X k K := Quotient.mk (MulAction.orbitRel K (Block X k)) B
  have hB : B ∈ orbitFinset K j := mem_orbitFinset_mk K B
  obtain ⟨g, hg⟩ := (mem_orbitFinset K).mp hB
  rw [← hg]
  conv_lhs => rw [hχ_eq]
  change transportMultMatrices D K iso M (g.1 • orbitRep K j) =
    (D.hReal χ : ℂ) • (mkMinimizer D K iso ⟨p₀, hw_eq⟩ Q (g.1 • orbitRep K j))
  unfold mkMinimizer
  rw [transportMultMatrices_apply D K iso M j g, transportMultMatrices_apply D K iso _ j g]
  have hbd : blockDiagComm (iso j).idxEquiv (fun σ => M ⟨j, σ⟩) =
      (D.hReal χ : ℂ) • blockDiagComm (iso j).idxEquiv
        (fun σ => singleBranchFamily D K iso p₀
          (((((Fintype.card ι : ℝ) * (cStar D K iso : ℝ))⁻¹ : ℝ) : ℂ) • Q.1) ⟨j, σ⟩) := by
    ext a b
    obtain ⟨⟨σ, p, u⟩, rfl⟩ := (iso j).idxEquiv.surjective a
    obtain ⟨⟨τ, q, v⟩, rfl⟩ := (iso j).idxEquiv.surjective b
    simp only [Matrix.smul_apply, smul_eq_mul, blockDiagComm_apply_equiv]
    split_ifs with h1 h2
    · rw [hM_eq_smul ⟨j, σ⟩]; rfl
    · simp
    · simp
  rw [hbd]
  simp only [Matrix.mul_smul, Matrix.smul_mul]

/-- **Theorem 4 (part 4 — exact `⨆_{(j,σ): n_j r_{jσ} = c_*} ℂP^{a_{jσ}-1}` parameterization,
paper eq. 8)**:
Up to positive scaling (canonically fixed by `hReal χ = 1`), the set of `K`-invariant minimizing
elements is in bijection with `Σ (p : { p // n_j r_{jσ} = c_* }), ℂP^{a_{jσ}-1}`. -/
noncomputable def theorem4_minimizer_equiv :
    { χ : QJAlg X k ι //
      (∀ g ∈ K, D.act g χ = χ) ∧ D.IsPosNonzero χ ∧
      D.esize χ = (Fintype.card ι : ℝ) * (cStar D K iso : ℝ) ∧ D.hReal χ = 1 } ≃
    (Σ p : { p : Branch D K iso // branchWeight D K iso p = cStar D K iso },
      Projectivization ℂ (Fin ((iso p.1.1).a p.1.2) → ℂ)) := by
  classical
  let eProj :
      { χ : QJAlg X k ι //
        (∀ g ∈ K, D.act g χ = χ) ∧ D.IsPosNonzero χ ∧
        D.esize χ = (Fintype.card ι : ℝ) * (cStar D K iso : ℝ) ∧ D.hReal χ = 1 } ≃
      (Σ p : { p : Branch D K iso // branchWeight D K iso p = cStar D K iso },
        ProjRankOne ((iso p.1.1).a p.1.2)) :=
    { toFun := fun ⟨χ, hinv, hpos, hmin, _⟩ =>
        let h := theorem4_minimizer_structure D K iso hinv hpos hmin
        ⟨Classical.choose h, Classical.choose (Classical.choose_spec h)⟩
      invFun := fun ⟨p, Q⟩ =>
        let h := mkMinimizer_props D K iso p Q
        ⟨mkMinimizer D K iso p Q, h.1, h.2.1, h.2.2.2.1, h.2.2.1⟩
      left_inv := fun ⟨χ, hinv, hpos, hmin, hh1⟩ => by
        apply Subtype.ext
        dsimp
        set h := theorem4_minimizer_structure D K iso hinv hpos hmin
        have hspec := Classical.choose_spec (Classical.choose_spec h)
        have h1 : (D.hReal χ : ℂ) = 1 := by rw [hh1, Complex.ofReal_one]
        have h2 : (D.hReal χ : ℂ) • mkMinimizer D K iso (Classical.choose h)
            (Classical.choose (Classical.choose_spec h)) =
            mkMinimizer D K iso (Classical.choose h)
            (Classical.choose (Classical.choose_spec h)) := by
          have := congrArg (· • mkMinimizer D K iso (Classical.choose h)
            (Classical.choose (Classical.choose_spec h))) h1
          simpa using this
        exact (hspec.trans h2).symm
      right_inv := fun ⟨p, Q⟩ => by
        dsimp
        set h := theorem4_minimizer_structure D K iso
          (mkMinimizer_props D K iso p Q).1 (mkMinimizer_props D K iso p Q).2.1
          (mkMinimizer_props D K iso p Q).2.2.2.1
        set p' := Classical.choose h
        set Q' := Classical.choose (Classical.choose_spec h)
        have hspec0 : mkMinimizer D K iso p Q =
            (D.hReal (mkMinimizer D K iso p Q) : ℂ) • mkMinimizer D K iso p' Q' :=
          Classical.choose_spec (Classical.choose_spec h)
        have h1 : (D.hReal (mkMinimizer D K iso p Q) : ℂ) = 1 := by
          rw [(mkMinimizer_props D K iso p Q).2.2.1, Complex.ofReal_one]
        have hspec : mkMinimizer D K iso p Q = mkMinimizer D K iso p' Q' := by
          have h2 : (D.hReal (mkMinimizer D K iso p Q) : ℂ) • mkMinimizer D K iso p' Q' =
              (1 : ℂ) • mkMinimizer D K iso p' Q' :=
            congrArg (· • mkMinimizer D K iso p' Q') h1
          rw [one_smul] at h2
          exact hspec0.trans h2
        let scale : ℝ := ((Fintype.card ι : ℝ) * (cStar D K iso : ℝ))⁻¹
        have hscale_ne : (scale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr <| ne_of_gt <|
          inv_pos.mpr (mul_pos (Nat.cast_pos.mpr D.hd_pos) (Nat.cast_pos.mpr (cStar_pos D K iso)))
        have hM_eq : singleBranchFamily D K iso p.1 ((scale : ℂ) • Q.1) =
            singleBranchFamily D K iso p'.1 ((scale : ℂ) • Q'.1) := by
          obtain ⟨_, _, huniq⟩ := invariant_exists_unique_multMatrices D K iso
            (mkMinimizer_props D K iso p Q).1
          have h1' := huniq (singleBranchFamily D K iso p.1 ((scale : ℂ) • Q.1)) (fun j => by
            have := transportMultMatrices_apply D K iso
              (singleBranchFamily D K iso p.1 ((scale : ℂ) • Q.1)) j 1
            simpa [mkMinimizer, scale, D.U_one] using this)
          have h2' := huniq (singleBranchFamily D K iso p'.1 ((scale : ℂ) • Q'.1)) (fun j => by
            have hj_eq : mkMinimizer D K iso p Q (orbitRep K j) =
                mkMinimizer D K iso p' Q' (orbitRep K j) := congrFun hspec (orbitRep K j)
            rw [hj_eq]
            have := transportMultMatrices_apply D K iso
              (singleBranchFamily D K iso p'.1 ((scale : ℂ) • Q'.1)) j 1
            simpa [mkMinimizer, scale, D.U_one] using this)
          exact h1'.trans h2'.symm
        have hp_eq : p' = p := Subtype.ext <| Classical.byContradiction fun hne => by
          have hval := congrFun hM_eq p.1
          have hne' : p.1 ≠ p'.1 := fun heq => hne heq.symm
          rw [singleBranchFamily_self, singleBranchFamily_ne D K iso p'.1 _ hne'] at hval
          have hQ0 : Q.1 = 0 := (smul_eq_zero.mp hval).resolve_left hscale_ne
          have := Q.2.2.2; simp [hQ0] at this
        have hQ_eq : ∀ {p₁ p₂ : { p : Branch D K iso // branchWeight D K iso p = cStar D K iso }}
            (hp : p₁ = p₂)
            (Q₁ : ProjRankOne ((iso p₁.1.1).a p₁.1.2))
            (Q₂ : ProjRankOne ((iso p₂.1.1).a p₂.1.2)),
            singleBranchFamily D K iso p₂.1 ((scale : ℂ) • Q₂.1) =
              singleBranchFamily D K iso p₁.1 ((scale : ℂ) • Q₁.1) →
            (⟨p₁, Q₁⟩ : Σ p : { p : Branch D K iso // branchWeight D K iso p = cStar D K iso },
              ProjRankOne ((iso p.1.1).a p.1.2)) = ⟨p₂, Q₂⟩ := by
          intro p₁ p₂ hp Q₁ Q₂ hfam
          subst hp
          congr 1
          apply Subtype.ext
          have hval := congrFun hfam p₁.1
          rw [singleBranchFamily_self, singleBranchFamily_self] at hval
          exact (smul_right_injective _ hscale_ne hval).symm
        exact hQ_eq hp_eq Q' Q hM_eq }
  exact eProj.trans (Equiv.sigmaCongrRight fun p =>
    projRankOneEquivProjectivization ((iso p.1.1).a p.1.2))

end Theorem4

/-! ### Proposition 5: Point-`k`-Transitive Case -/

section Proposition5

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {k : ℕ}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (D : QJData X k ι) (K : Subgroup (Equiv.Perm X))

/-- If `K` is point-`k`-transitive, `K` acts transitively on `Block X k` (one orbit of size `M`). -/
lemma point_k_transitive_single_orbit (hK : IsPointTransitive X K k) :
    Subsingleton (OrbitIdx X k K) ∧
    ∀ j : OrbitIdx X k K, orbitSize K j = (Fintype.card X).choose k := by
  have htrans : ∀ B₁ B₂ : Block X k, ∃ g : K, g.1 • B₁ = B₂ := by
    intro B₁ B₂
    let e₁ : Fin k ≃ B₁.1 := (Finset.equivFinOfCardEq B₁.2).symm
    let e₂ : Fin k ≃ B₂.1 := (Finset.equivFinOfCardEq B₂.2).symm
    let f₁ : Fin k ↪ X := ⟨fun i => (e₁ i).1, fun _ _ h => e₁.injective (Subtype.ext h)⟩
    let f₂ : Fin k ↪ X := ⟨fun i => (e₂ i).1, fun _ _ h => e₂.injective (Subtype.ext h)⟩
    obtain ⟨g, hg, hgf⟩ := hK f₁ f₂
    refine ⟨⟨g, hg⟩, ?_⟩
    apply Subtype.ext; ext y
    simp only [perm_smul_block_val, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h1 := hgf (e₁.symm ⟨x, hx⟩)
      simp only [f₁, f₂, Function.Embedding.coeFn_mk, Equiv.apply_symm_apply] at h1
      rw [h1]
      exact (e₂ (e₁.symm ⟨x, hx⟩)).2
    · intro hy
      refine ⟨(e₁ (e₂.symm ⟨y, hy⟩)).1, (e₁ (e₂.symm ⟨y, hy⟩)).2, ?_⟩
      have h1 := hgf (e₂.symm ⟨y, hy⟩)
      simpa [f₁, f₂] using h1
  have hsub : Subsingleton (OrbitIdx X k K) := ⟨fun j₁ j₂ => by
    obtain ⟨g, hg⟩ := htrans (orbitRep K j₁) (orbitRep K j₂)
    rw [← orbitRep_mk K j₁, ← orbitRep_mk K j₂]
    exact Quotient.sound ⟨g⁻¹, inv_smul_eq_iff.mpr hg.symm⟩⟩
  refine ⟨hsub, fun j => ?_⟩
  have hall : orbitFinset K j = Finset.univ := by
    ext B
    simp only [mem_orbitFinset, Finset.mem_univ, iff_true]
    exact htrans (orbitRep K j) B
  rw [orbitSize, hall, Finset.card_univ, card_block]

/-- **Proposition 5 (paper line 121)**:
If `K` is point-`k`-transitive, `K` has a single block orbit of size `M = \binom{v}{k}`,
the `K`-invariant minimum is `M d r_*` where `r_* = min_σ r_σ`, and it attains the full-space
lower bound `M d` (Theorem 3 at `t = k`) iff `r_* = 1`. -/
theorem proposition5_point_k_transitive (hK : IsPointTransitive X K k)
    (iso : ∀ j : OrbitIdx X k K, IsotypicDecomp (localRep D K j)) :
    let M : ℕ := (Fintype.card X).choose k
    haveI : Nonempty (Block X k) := D.nonempty_block
    let j₀ : OrbitIdx X k K := Quotient.mk _ (Classical.arbitrary (Block X k))
    haveI : Nonempty (iso j₀).Sigma := by
      obtain ⟨i⟩ := Fintype.card_pos_iff.mp D.hd_pos
      exact ⟨((iso j₀).idxEquiv.symm i).1⟩
    let rStar : ℕ := Finset.univ.inf' Finset.univ_nonempty (iso j₀).r
    cStar D K iso = M * rStar ∧
    (∀ χ : QJAlg X k ι, (∀ g ∈ K, D.act g χ = χ) → D.IsPosNonzero χ →
      (M : ℝ) * (Fintype.card ι : ℝ) * (rStar : ℝ) ≤ D.esize χ) ∧
    (∃ χ : QJAlg X k ι, (∀ g ∈ K, D.act g χ = χ) ∧ D.IsPosNonzero χ ∧ D.HasStrength k χ ∧
      D.esize χ = (M : ℝ) * (Fintype.card ι : ℝ) * (rStar : ℝ)) ∧
    ((M : ℝ) * (Fintype.card ι : ℝ) * (rStar : ℝ) = (M : ℝ) * (Fintype.card ι : ℝ) ↔ rStar = 1) := by
  classical
  intro M j₀ rStar
  haveI : Nonempty (iso j₀).Sigma := by
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp D.hd_pos
    exact ⟨((iso j₀).idxEquiv.symm i).1⟩
  obtain ⟨hsub, hsize⟩ := point_k_transitive_single_orbit K hK
  have hc_eq : cStar D K iso = M * rStar := by
    apply le_antisymm
    · obtain ⟨σ, _, hσ⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := (iso j₀).Sigma)) (iso j₀).r
      have hle := cStar_le D K iso ⟨j₀, σ⟩
      rw [branchWeight, hsize j₀, ← hσ] at hle
      exact hle
    · obtain ⟨⟨j, σ⟩, hmin⟩ := exists_branch_eq_cStar D K iso
      have hj : j = j₀ := Subsingleton.elim j j₀
      subst hj
      rw [← hmin, branchWeight, hsize j₀]
      exact Nat.mul_le_mul_left M (Finset.inf'_le (iso j₀).r (Finset.mem_univ σ))
  refine ⟨hc_eq, ?_, ?_, ?_⟩
  · intro χ hinv hpos
    have h := (theorem4_lower_bound D K iso le_rfl hK hinv hpos).2
    rw [hc_eq, Nat.cast_mul] at h
    linarith
  · obtain ⟨χ, hinv, hpos, hstr, heq⟩ := theorem4_attained D K iso le_rfl hK
    refine ⟨χ, hinv, hpos, hstr, ?_⟩
    rw [heq, hc_eq, Nat.cast_mul]
    ring
  · have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.choose_pos (by have := D.hk_le; omega))
    have hdpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr D.hd_pos
    have hMdne : (M : ℝ) * (Fintype.card ι : ℝ) ≠ 0 := mul_ne_zero (ne_of_gt hMpos) (ne_of_gt hdpos)
    constructor
    · intro h
      have h1 : (rStar : ℝ) = 1 := mul_left_cancel₀ hMdne (by simpa using h)
      exact_mod_cast h1
    · intro h; rw [h, Nat.cast_one, mul_one]

end Proposition5

end QuantumJohnson
