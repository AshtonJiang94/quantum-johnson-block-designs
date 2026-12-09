import QuantumJohnson.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.LinearAlgebra.Projectivization.Basic

open scoped Matrix BigOperators ComplexOrder

namespace QuantumJohnson

/-!
# Unitary Isotypic Decomposition, Schur Commutant, and Complex Projective Space

Provides the representation-theoretic foundation for §4 (Theorem 4):
- `ProjRankOne a` and canonical bijection `projRankOneEquivProjectivization : ProjRankOne a ≃ ℂP^{a-1}`
  (`Projectivization ℂ (Fin a → ℂ)`).
- `IsIrredUnitary`, `AreIsoUnitary`, `blockDiagRep`, `blockDiagComm`.
- `IsotypicDecomp ρ`: unitary decomposition `V ≅ ⨁_σ ℂ^{a_σ} ⊗ W_σ` into pairwise non-isomorphic
  irreducibles `W_σ` of dimensions `r_σ > 0` with multiplicities `a_σ > 0`.
- `exists_isotypicDecomp`: constructive proof (via orthogonal complements + Schur's lemma) that
  every finite-dimensional unitary representation admits an isotypic decomposition.
- `commutant_iff_exists_blockDiagComm`: Schur's lemma describing the commutant as
  `⨁_σ X_σ ⊗ I_{r_σ}` with unique multiplicity matrices `X_σ`.
-/

/-! ### Rank-One Orthogonal Projections and `ℂP^{a-1}` -/

section ComplexProjective

/-- Rank-one positive semidefinite trace-one matrices (orthogonal projections) on `ℂ^a`. -/
def ProjRankOne (a : ℕ) :=
  { Q : Matrix (Fin a) (Fin a) ℂ // Q.PosSemidef ∧ Q.rank = 1 ∧ Q.trace = 1 }

lemma projRankOne_exists_unit_vec {a : ℕ} (Q : ProjRankOne a) :
    ∃ v : Fin a → ℂ, (∑ i, ‖v i‖ ^ 2 = 1) ∧ Q.1 = outerProj v := by
  obtain ⟨c, v, hcpos, hvnorm, hQ⟩ := posSemidef_rank_one_exists_unit_vec Q.2.1 Q.2.2.1
  have htr : Q.1.trace = (c : ℂ) := by
    rw [hQ, Matrix.trace_smul, trace_outerProj, smul_eq_mul]
    have hsum : (∑ i : Fin a, ((‖v i‖ ^ 2 : ℝ) : ℂ)) = 1 := by
      rw [← Complex.ofReal_sum, hvnorm, Complex.ofReal_one]
    rw [hsum, mul_one]
  have hc1 : c = 1 := by
    have h1 : (c : ℂ) = 1 := htr.symm.trans Q.2.2.2
    exact_mod_cast h1
  rw [hc1, Complex.ofReal_one, one_smul] at hQ
  exact ⟨v, hvnorm, hQ⟩

lemma norm_sq_sum_pos_of_ne_zero {a : ℕ} {v : Fin a → ℂ} (hv : v ≠ 0) :
    0 < ∑ i : Fin a, ‖v i‖ ^ 2 := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun i _ => sq_nonneg _)
    ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hi₀)⟩

/-- Helper: map a point in `ℂP^{a-1}` to its rank-one orthogonal projection `u u^*`. -/
noncomputable def projOfPoint {a : ℕ} (p : Projectivization ℂ (Fin a → ℂ)) : ProjRankOne a :=
  let v : Fin a → ℂ := p.rep
  let n : ℝ := Real.sqrt (∑ i : Fin a, ‖v i‖ ^ 2)
  have hn_pos : 0 < n := Real.sqrt_pos.mpr (norm_sq_sum_pos_of_ne_zero p.rep_nonzero)
  let u : Fin a → ℂ := ((n : ℂ)⁻¹) • v
  have hu_norm : ∑ i : Fin a, ‖u i‖ ^ 2 = 1 := by
    have hterm : ∀ i : Fin a, ‖u i‖ ^ 2 = (n ^ 2)⁻¹ * ‖v i‖ ^ 2 := fun i => by
      simp only [u, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hn_pos), mul_pow, inv_pow]
    simp_rw [hterm, ← Finset.mul_sum]
    have hnsq : n ^ 2 = ∑ i : Fin a, ‖v i‖ ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [← hnsq, inv_mul_cancel₀ (pow_ne_zero 2 (ne_of_gt hn_pos))]
  have hu_ne : u ≠ 0 := fun h0 => by
    have h := hu_norm
    simp [h0] at h
  ⟨outerProj u, outerProj_posSemidef u, rank_outerProj_of_ne_zero hu_ne, by
    rw [trace_outerProj, ← Complex.ofReal_sum, hu_norm, Complex.ofReal_one]⟩

/-- Helper: map a rank-one orthogonal projection to its 1-dimensional range in `ℂP^{a-1}`. -/
noncomputable def pointOfProj {a : ℕ} (Q : ProjRankOne a) : Projectivization ℂ (Fin a → ℂ) :=
  let h := projRankOne_exists_unit_vec Q
  let v := Classical.choose h
  have hv : v ≠ 0 := fun h0 => by
    have hn := (Classical.choose_spec h).1
    change ∑ i, ‖v i‖ ^ 2 = 1 at hn
    simp [h0] at hn
  Projectivization.mk ℂ v hv

/-- Canonical bijection between rank-one orthogonal projections on `ℂ^a` and complex projective
space `ℂP^{a-1} = Projectivization ℂ (Fin a → ℂ)` (paper §4, eq. 8). -/
noncomputable def projRankOneEquivProjectivization (a : ℕ) :
    ProjRankOne a ≃ Projectivization ℂ (Fin a → ℂ) where
  toFun := pointOfProj
  invFun := projOfPoint
  left_inv Q := by
    let h := projRankOne_exists_unit_vec Q
    let v := Classical.choose h
    have hv_norm : ∑ i : Fin a, ‖v i‖ ^ 2 = 1 := (Classical.choose_spec h).1
    have hQv : Q.1 = outerProj v := (Classical.choose_spec h).2
    have hv_ne : v ≠ 0 := fun h0 => by simp [h0] at hv_norm
    let p := pointOfProj Q
    have hp_eq : p = Projectivization.mk ℂ v hv_ne := rfl
    have hmk : Projectivization.mk ℂ p.rep p.rep_nonzero = Projectivization.mk ℂ v hv_ne :=
      (Projectivization.mk_rep p).trans hp_eq
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ p.rep v p.rep_nonzero hv_ne).mp hmk
    have hc' : (c : ℂ) • v = p.rep := by simpa [Units.smul_def] using hc
    let n : ℝ := Real.sqrt (∑ i : Fin a, ‖p.rep i‖ ^ 2)
    have hn_eq : n = ‖(c : ℂ)‖ := by
      have hsum : ∑ i : Fin a, ‖p.rep i‖ ^ 2 = ‖(c : ℂ)‖ ^ 2 := by
        rw [← hc']
        simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum, hv_norm, mul_one]
      rw [show n = Real.sqrt (∑ i : Fin a, ‖p.rep i‖ ^ 2) from rfl, hsum,
        Real.sqrt_sq (norm_nonneg _)]
    apply Subtype.ext
    change outerProj (((n : ℂ)⁻¹) • p.rep) = Q.1
    rw [hQv, ← hc', smul_smul, outerProj_smul]
    have hnorm1 : ‖(n : ℂ)⁻¹ * (c : ℂ)‖ = 1 := by
      rw [norm_mul, norm_inv, Complex.norm_real, hn_eq, Real.norm_of_nonneg (norm_nonneg _)]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr c.ne_zero)
    rw [hnorm1]
    simp
  right_inv p := by
    let Q := projOfPoint p
    let n : ℝ := Real.sqrt (∑ i : Fin a, ‖p.rep i‖ ^ 2)
    have hn_pos : 0 < n := Real.sqrt_pos.mpr (norm_sq_sum_pos_of_ne_zero p.rep_nonzero)
    let u : Fin a → ℂ := ((n : ℂ)⁻¹) • p.rep
    have hu_ne : u ≠ 0 := by
      intro h0
      have hn0 : (n : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hn_pos))
      exact p.rep_nonzero ((smul_eq_zero.mp h0).resolve_left hn0)
    have hQu : Q.1 = outerProj u := rfl
    let h := projRankOne_exists_unit_vec Q
    let v := Classical.choose h
    have hv_norm : ∑ i : Fin a, ‖v i‖ ^ 2 = 1 := (Classical.choose_spec h).1
    have hv_ne : v ≠ 0 := fun h0 => by simp [h0] at hv_norm
    have huv : outerProj u = outerProj v := hQu.symm.trans (Classical.choose_spec h).2
    obtain ⟨θ, hθ, hv_eq⟩ := (outerProj_eq_outerProj_iff (v := u) hu_ne).mp huv
    have hθ_ne : θ ≠ 0 := fun h0 => by simp [h0] at hθ
    let c : ℂˣ := Units.mk0 (θ * (n : ℂ)⁻¹)
      (mul_ne_zero hθ_ne (inv_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hn_pos))))
    have hcomb : (c : ℂ) • p.rep = v := by
      rw [hv_eq]
      simp [c, u, smul_smul]
    change Projectivization.mk ℂ v hv_ne = p
    rw [← Projectivization.mk_rep p, Projectivization.mk_eq_mk_iff]
    exact ⟨c, hcomb⟩

end ComplexProjective

/-! ### Unitary Representations, Block-Diagonal Matrices, and Isotypic Decomposition -/

section IsotypicDecomp

/-- Irreducibility of a finite-dimensional unitary matrix representation `ρ : L →* U(ι)`. -/
def IsIrredUnitary {L ι : Type*} [Group L] [Fintype ι] [DecidableEq ι]
    (ρ : L →* Matrix.unitaryGroup ι ℂ) : Prop :=
  0 < Fintype.card ι ∧
  ∀ W : Submodule ℂ (ι → ℂ), (∀ g : L, ∀ v ∈ W, (ρ g).1 *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤

/-- Equivalence (intertwining isomorphism) of two finite-dimensional unitary representations. -/
def AreIsoUnitary {L ι₁ ι₂ : Type*} [Group L] [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    (ρ₁ : L →* Matrix.unitaryGroup ι₁ ℂ) (ρ₂ : L →* Matrix.unitaryGroup ι₂ ℂ) : Prop :=
  ∃ T : (ι₁ → ℂ) ≃ₗ[ℂ] (ι₂ → ℂ), ∀ g : L, ∀ v : ι₁ → ℂ, T ((ρ₁ g).1 *ᵥ v) = (ρ₂ g).1 *ᵥ (T v)

lemma areIsoUnitary_refl {L ι : Type*} [Group L] [Fintype ι] [DecidableEq ι]
    (ρ : L →* Matrix.unitaryGroup ι ℂ) : AreIsoUnitary ρ ρ :=
  ⟨LinearEquiv.refl ℂ _, fun _ _ => rfl⟩

lemma areIsoUnitary_symm {L ι₁ ι₂ : Type*} [Group L] [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    {ρ₁ : L →* Matrix.unitaryGroup ι₁ ℂ} {ρ₂ : L →* Matrix.unitaryGroup ι₂ ℂ}
    (h : AreIsoUnitary ρ₁ ρ₂) : AreIsoUnitary ρ₂ ρ₁ := by
  rcases h with ⟨T, hT⟩
  refine ⟨T.symm, fun g v => ?_⟩
  apply T.injective
  rw [T.apply_symm_apply, hT, T.apply_symm_apply]

lemma areIsoUnitary_trans {L ι₁ ι₂ ι₃ : Type*} [Group L]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃]
    {ρ₁ : L →* Matrix.unitaryGroup ι₁ ℂ} {ρ₂ : L →* Matrix.unitaryGroup ι₂ ℂ}
    {ρ₃ : L →* Matrix.unitaryGroup ι₃ ℂ}
    (h₁₂ : AreIsoUnitary ρ₁ ρ₂) (h₂₃ : AreIsoUnitary ρ₂ ρ₃) : AreIsoUnitary ρ₁ ρ₃ := by
  rcases h₁₂ with ⟨T₁, hT₁⟩
  rcases h₂₃ with ⟨T₂, hT₂⟩
  exact ⟨T₁.trans T₂, fun g v => by simp [hT₁, hT₂]⟩

/-- Schur's lemma for distinct irreducible representations: any intertwiner between non-isomorphic
irreducible unitary representations is zero. -/
lemma schur_intertwiner_eq_zero {L ι₁ ι₂ : Type*} [Group L]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {ρ₁ : L →* Matrix.unitaryGroup ι₁ ℂ} {ρ₂ : L →* Matrix.unitaryGroup ι₂ ℂ}
    (h₁ : IsIrredUnitary ρ₁) (h₂ : IsIrredUnitary ρ₂) (hnon : ¬ AreIsoUnitary ρ₁ ρ₂)
    {A : Matrix ι₂ ι₁ ℂ} (hcomm : ∀ g : L, (ρ₂ g).1 * A = A * (ρ₁ g).1) :
    A = 0 := by
  let T : (ι₁ → ℂ) →ₗ[ℂ] (ι₂ → ℂ) := Matrix.toLin' A
  have hT : ∀ g : L, ∀ v : ι₁ → ℂ, T ((ρ₁ g).1 *ᵥ v) = (ρ₂ g).1 *ᵥ (T v) := fun g v => by
    simp only [T, Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← hcomm g]
  have hker_inv : ∀ g : L, ∀ v ∈ LinearMap.ker T, (ρ₁ g).1 *ᵥ v ∈ LinearMap.ker T := by
    intro g v hv
    rw [LinearMap.mem_ker] at hv ⊢
    rw [hT, hv, Matrix.mulVec_zero]
  have hran_inv : ∀ g : L, ∀ w ∈ LinearMap.range T, (ρ₂ g).1 *ᵥ w ∈ LinearMap.range T := by
    intro g w hw
    rcases LinearMap.mem_range.mp hw with ⟨v, rfl⟩
    exact LinearMap.mem_range.mpr ⟨(ρ₁ g).1 *ᵥ v, hT g v⟩
  rcases h₁.2 (LinearMap.ker T) hker_inv with hker_bot | hker_top
  · rcases h₂.2 (LinearMap.range T) hran_inv with hran_bot | hran_top
    · apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro v
      have hv : T v ∈ LinearMap.range T := LinearMap.mem_range_self T v
      rw [hran_bot, Submodule.mem_bot] at hv
      simpa [T] using hv
    · exfalso
      apply hnon
      have hbij : Function.Bijective T :=
        ⟨LinearMap.ker_eq_bot.mp hker_bot, LinearMap.range_eq_top.mp hran_top⟩
      exact ⟨LinearEquiv.ofBijective T hbij, hT⟩
  · apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    have hv : v ∈ LinearMap.ker T := hker_top ▸ Submodule.mem_top
    rw [LinearMap.mem_ker] at hv
    simpa [T] using hv

/-- Raw block-diagonal representation entry on `Σ σ, Fin (a σ) × Fin (r σ)`. -/
def blockDiagRepRaw {L Sigma : Type*} [Group L] [DecidableEq Sigma]
    {a r : Sigma → ℕ}
    (rep : ∀ σ : Sigma, L →* Matrix.unitaryGroup (Fin (r σ)) ℂ) (g : L) :
    (Σ σ : Sigma, Fin (a σ) × Fin (r σ)) → (Σ σ : Sigma, Fin (a σ) × Fin (r σ)) → ℂ
  | ⟨σ, p, u⟩, ⟨τ, q, v⟩ =>
    if h : σ = τ then
      if p = h ▸ q then (rep σ g).1 u (h ▸ v) else 0
    else 0

/-- Raw block-diagonal commutant entry on `Σ σ, Fin (a σ) × Fin (r σ)`. -/
def blockDiagCommRaw {Sigma : Type*} [DecidableEq Sigma]
    {a r : Sigma → ℕ}
    (X : ∀ σ : Sigma, Matrix (Fin (a σ)) (Fin (a σ)) ℂ) :
    (Σ σ : Sigma, Fin (a σ) × Fin (r σ)) → (Σ σ : Sigma, Fin (a σ) × Fin (r σ)) → ℂ
  | ⟨σ, p, u⟩, ⟨τ, q, v⟩ =>
    if h : σ = τ then
      if u = h ▸ v then X σ p (h ▸ q) else 0
    else 0

/-- Block-diagonal representation matrix `⨁_σ (I_{a_σ} ⊗ ρ_σ(g))` transported to `ι` along `e`. -/
def blockDiagRep {L ι Sigma : Type*} [Group L] [DecidableEq Sigma]
    {a r : Sigma → ℕ}
    (e : (Σ σ : Sigma, Fin (a σ) × Fin (r σ)) ≃ ι)
    (rep : ∀ σ : Sigma, L →* Matrix.unitaryGroup (Fin (r σ)) ℂ) (g : L) :
    Matrix ι ι ℂ :=
  Matrix.of fun i j => blockDiagRepRaw rep g (e.symm i) (e.symm j)

/-- Block-diagonal commutant matrix `⨁_σ (X_σ ⊗ I_{r_σ})` transported to `ι` along `e`. -/
def blockDiagComm {ι Sigma : Type*} [DecidableEq Sigma]
    {a r : Sigma → ℕ}
    (e : (Σ σ : Sigma, Fin (a σ) × Fin (r σ)) ≃ ι)
    (X : ∀ σ : Sigma, Matrix (Fin (a σ)) (Fin (a σ)) ℂ) :
    Matrix ι ι ℂ :=
  Matrix.of fun i j => blockDiagCommRaw X (e.symm i) (e.symm j)

@[simp]
lemma blockDiagRep_apply_equiv {L ι Sigma : Type*} [Group L] [DecidableEq Sigma]
    {a r : Sigma → ℕ}
    (e : (Σ σ : Sigma, Fin (a σ) × Fin (r σ)) ≃ ι)
    (rep : ∀ σ : Sigma, L →* Matrix.unitaryGroup (Fin (r σ)) ℂ) (g : L)
    (σ τ : Sigma) (p : Fin (a σ)) (u : Fin (r σ)) (q : Fin (a τ)) (v : Fin (r τ)) :
    blockDiagRep e rep g (e ⟨σ, p, u⟩) (e ⟨τ, q, v⟩) =
      if h : σ = τ then (if p = h ▸ q then (rep σ g).1 u (h ▸ v) else 0) else 0 := by
  dsimp [blockDiagRep]
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

@[simp]
lemma blockDiagComm_apply_equiv {ι Sigma : Type*} [DecidableEq Sigma]
    {a r : Sigma → ℕ}
    (e : (Σ σ : Sigma, Fin (a σ) × Fin (r σ)) ≃ ι)
    (X : ∀ σ : Sigma, Matrix (Fin (a σ)) (Fin (a σ)) ℂ)
    (σ τ : Sigma) (p : Fin (a σ)) (u : Fin (r σ)) (q : Fin (a τ)) (v : Fin (r τ)) :
    blockDiagComm e X (e ⟨σ, p, u⟩) (e ⟨τ, q, v⟩) =
      if h : σ = τ then (if u = h ▸ v then X σ p (h ▸ q) else 0) else 0 := by
  dsimp [blockDiagComm]
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

lemma blockDiagComm_mul {ι Sigma : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype Sigma] [DecidableEq Sigma]
    {a r : Sigma → ℕ}
    (e : (Σ σ : Sigma, Fin (a σ) × Fin (r σ)) ≃ ι)
    (X Y : ∀ σ : Sigma, Matrix (Fin (a σ)) (Fin (a σ)) ℂ) :
    blockDiagComm e X * blockDiagComm e Y = blockDiagComm e (fun σ => X σ * Y σ) := by
  ext i j
  obtain ⟨⟨σ, p, u⟩, rfl⟩ := e.surjective i
  obtain ⟨⟨τ, q, v⟩, rfl⟩ := e.surjective j
  rw [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_sigma]
  rw [blockDiagComm_apply_equiv]
  by_cases hστ : σ = τ
  · subst hστ
    simp only [↓reduceDIte]
    rw [Finset.sum_eq_single σ]
    · rw [Fintype.sum_prod_type]
      by_cases huv : u = v
      · subst huv
        simp only [↓reduceIte, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_eq_single u]
        · simp
        · intro w _ hwu; simp [Ne.symm hwu]
        · intro h; exact absurd (Finset.mem_univ u) h
      · rw [if_neg huv]
        refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun w _ => ?_
        rw [blockDiagComm_apply_equiv, blockDiagComm_apply_equiv]
        simp only [↓reduceDIte]
        by_cases huw : u = w
        · subst huw; simp [huv]
        · simp [huw]
    · intro ρ _ hρ
      rw [Fintype.sum_prod_type]
      exact Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun w _ => by
        rw [blockDiagComm_apply_equiv, dif_neg (Ne.symm hρ), zero_mul]
    · intro h; exact absurd (Finset.mem_univ σ) h
  · rw [dif_neg hστ]
    refine Finset.sum_eq_zero fun ρ _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun w _ => ?_
    rw [blockDiagComm_apply_equiv, blockDiagComm_apply_equiv]
    by_cases hσρ : σ = ρ
    · subst hσρ; simp [hστ]
    · simp [hσρ]

lemma blockDiagComm_trace {ι Sigma : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype Sigma] [DecidableEq Sigma]
    {a r : Sigma → ℕ}
    (e : (Σ σ : Sigma, Fin (a σ) × Fin (r σ)) ≃ ι)
    (X : ∀ σ : Sigma, Matrix (Fin (a σ)) (Fin (a σ)) ℂ) :
    (blockDiagComm e X).trace = ∑ σ : Sigma, (r σ : ℂ) * (X σ).trace := by
  rw [Matrix.trace, ← e.sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Matrix.diag, blockDiagComm_apply_equiv, ↓reduceDIte, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Matrix.trace]

lemma blockDiagComm_posSemidef_iff {ι Sigma : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype Sigma] [DecidableEq Sigma]
    {a r : Sigma → ℕ} (hr : ∀ σ, 0 < r σ)
    (e : (Σ σ : Sigma, Fin (a σ) × Fin (r σ)) ≃ ι)
    (X : ∀ σ : Sigma, Matrix (Fin (a σ)) (Fin (a σ)) ℂ) :
    (blockDiagComm e X).PosSemidef ↔ ∀ σ : Sigma, (X σ).PosSemidef := by
  constructor
  · intro hpos σ
    have u₀ : Fin (r σ) := ⟨0, hr σ⟩
    refine ⟨?_, fun v => ?_⟩
    · ext p q
      have hH := congrFun (congrFun hpos.1.eq (e ⟨σ, p, u₀⟩)) (e ⟨σ, q, u₀⟩)
      simpa [Matrix.conjTranspose_apply] using hH
    · let zRaw : (Σ τ : Sigma, Fin (a τ) × Fin (r τ)) → ℂ
        | ⟨τ, p, w⟩ => if h : τ = σ then (if h ▸ w = u₀ then v (h ▸ p) else 0) else 0
      let z : ι → ℂ := fun i => zRaw (e.symm i)
      have hz_apply : ∀ τ p w, z (e ⟨τ, p, w⟩) =
          if h : τ = σ then (if h ▸ w = u₀ then v (h ▸ p) else 0) else 0 := fun τ p w => by
        dsimp [z]; rw [Equiv.symm_apply_apply]
      have hz := hpos.2 z
      have heq : dotProduct (star z) (blockDiagComm e X *ᵥ z) =
          dotProduct (star v) (X σ *ᵥ v) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
        rw [← e.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single σ]
        · rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_eq_single u₀]
          · rw [hz_apply]
            simp only [↓reduceDIte, ↓reduceIte]
            congr 1
            rw [← e.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single σ]
            · rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun q _ => ?_
              rw [Finset.sum_eq_single u₀]
              · simp [hz_apply]
              · intro w _ hwu; simp [Ne.symm hwu]
              · intro hc; exact absurd (Finset.mem_univ u₀) hc
            · intro τ _ hτσ
              rw [Fintype.sum_prod_type]
              exact Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun w _ => by
                rw [blockDiagComm_apply_equiv, dif_neg (Ne.symm hτσ), zero_mul]
            · intro hc; exact absurd (Finset.mem_univ σ) hc
          · intro w _ hwu; simp [hz_apply, hwu]
          · intro hc; exact absurd (Finset.mem_univ u₀) hc
        · intro τ _ hτσ
          rw [Fintype.sum_prod_type]
          exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun w _ => by
            simp [hz_apply, hτσ]
        · intro hc; exact absurd (Finset.mem_univ σ) hc
      rwa [← heq]
  · intro hX
    refine ⟨?_, fun z => ?_⟩
    · ext i j
      obtain ⟨⟨σ, p, u⟩, rfl⟩ := e.surjective i
      obtain ⟨⟨τ, q, v⟩, rfl⟩ := e.surjective j
      simp only [Matrix.conjTranspose_apply, blockDiagComm_apply_equiv]
      by_cases hστ : σ = τ
      · subst hστ
        simp only [↓reduceDIte]
        by_cases huv : u = v
        · subst huv
          simp only [↓reduceIte]
          have := congrFun (congrFun (hX σ).1.eq p) q
          simpa [Matrix.conjTranspose_apply] using this
        · simp [huv, Ne.symm huv]
      · simp [hστ, Ne.symm hστ]
    · have hdecomp : dotProduct (star z) (blockDiagComm e X *ᵥ z) =
          ∑ σ : Sigma, ∑ u : Fin (r σ),
            dotProduct (star (fun p => z (e ⟨σ, p, u⟩)))
              (X σ *ᵥ (fun p => z (e ⟨σ, p, u⟩))) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
        rw [← e.sum_comp, Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun p _ => ?_
        congr 1
        rw [← e.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single σ]
        · rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_eq_single u]
          · simp
          · intro w _ hwu; simp [Ne.symm hwu]
          · intro hc; exact absurd (Finset.mem_univ u) hc
        · intro τ _ hτσ
          rw [Fintype.sum_prod_type]
          exact Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun w _ => by
            rw [blockDiagComm_apply_equiv, dif_neg (Ne.symm hτσ), zero_mul]
        · intro hc; exact absurd (Finset.mem_univ σ) hc
      rw [hdecomp]
      exact Finset.sum_nonneg fun σ _ => Finset.sum_nonneg fun u _ => (hX σ).2 _

lemma blockDiagComm_comm_blockDiagRep {L ι Sigma : Type*} [Group L]
    [Fintype ι] [DecidableEq ι] [Fintype Sigma] [DecidableEq Sigma]
    {a r : Sigma → ℕ}
    (e : (Σ σ : Sigma, Fin (a σ) × Fin (r σ)) ≃ ι)
    (rep : ∀ σ : Sigma, L →* Matrix.unitaryGroup (Fin (r σ)) ℂ)
    (X : ∀ σ : Sigma, Matrix (Fin (a σ)) (Fin (a σ)) ℂ) (g : L) :
    blockDiagRep e rep g * blockDiagComm e X = blockDiagComm e X * blockDiagRep e rep g := by
  ext i j
  obtain ⟨⟨σ, p, u⟩, rfl⟩ := e.surjective i
  obtain ⟨⟨τ, q, v⟩, rfl⟩ := e.surjective j
  simp only [Matrix.mul_apply]
  rw [← e.sum_comp, ← e.sum_comp, Fintype.sum_sigma, Fintype.sum_sigma]
  by_cases hστ : σ = τ
  · subst hστ
    rw [Finset.sum_eq_single σ, Finset.sum_eq_single σ]
    · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single p]
      · rw [Finset.sum_eq_single v]
        · rw [blockDiagRep_apply_equiv, blockDiagComm_apply_equiv]
          simp only [↓reduceDIte, ↓reduceIte]
          symm
          rw [Finset.sum_eq_single q]
          · rw [Finset.sum_eq_single u]
            · simp [mul_comm]
            · intro w _ hwu; simp [Ne.symm hwu]
            · intro hc; exact absurd (Finset.mem_univ u) hc
          · intro s _ hsq
            exact Finset.sum_eq_zero fun w _ => by simp [hsq]
          · intro hc; exact absurd (Finset.mem_univ q) hc
        · intro w _ hwv; simp [hwv]
        · intro hc; exact absurd (Finset.mem_univ v) hc
      · intro s _ hsp
        exact Finset.sum_eq_zero fun w _ => by simp [Ne.symm hsp]
      · intro hc; exact absurd (Finset.mem_univ p) hc
    · intro ρ _ hρ
      rw [Fintype.sum_prod_type]
      exact Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun w _ => by
        rw [blockDiagComm_apply_equiv, dif_neg (Ne.symm hρ), zero_mul]
    · intro hc; exact absurd (Finset.mem_univ σ) hc
    · intro ρ _ hρ
      rw [Fintype.sum_prod_type]
      exact Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun w _ => by
        rw [blockDiagRep_apply_equiv, dif_neg (Ne.symm hρ), zero_mul]
    · intro hc; exact absurd (Finset.mem_univ σ) hc
  · have hL : ∀ ρ : Sigma, ∑ x : Fin (a ρ) × Fin (r ρ),
        blockDiagRep e rep g (e ⟨σ, p, u⟩) (e ⟨ρ, x⟩) *
        blockDiagComm e X (e ⟨ρ, x⟩) (e ⟨τ, q, v⟩) = 0 := fun ρ => by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun w _ => by
        rw [blockDiagRep_apply_equiv, blockDiagComm_apply_equiv]
        by_cases hσρ : σ = ρ
        · subst hσρ; simp [hστ]
        · simp [hσρ]
    have hR : ∀ ρ : Sigma, ∑ x : Fin (a ρ) × Fin (r ρ),
        blockDiagComm e X (e ⟨σ, p, u⟩) (e ⟨ρ, x⟩) *
        blockDiagRep e rep g (e ⟨ρ, x⟩) (e ⟨τ, q, v⟩) = 0 := fun ρ => by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun w _ => by
        rw [blockDiagComm_apply_equiv, blockDiagRep_apply_equiv]
        by_cases hσρ : σ = ρ
        · subst hσρ; simp [hστ]
        · simp [hσρ]
    rw [Finset.sum_eq_zero fun ρ _ => hL ρ, Finset.sum_eq_zero fun ρ _ => hR ρ]

/-- An isotypic decomposition `V ≅ ⨁_σ ℂ^{a_σ} ⊗ W_σ` of a finite-dimensional unitary
representation `ρ : L →* U(ι)` (paper §4, eq. 7). -/
structure IsotypicDecomp {L ι : Type*} [Group L] [Fintype ι] [DecidableEq ι]
    (ρ : L →* Matrix.unitaryGroup ι ℂ) where
  Sigma : Type
  [fintypeSigma : Fintype Sigma]
  [decEqSigma : DecidableEq Sigma]
  a : Sigma → ℕ
  ha : ∀ σ, 0 < a σ
  r : Sigma → ℕ
  hr : ∀ σ, 0 < r σ
  rep : ∀ σ : Sigma, L →* Matrix.unitaryGroup (Fin (r σ)) ℂ
  irred : ∀ σ, IsIrredUnitary (rep σ)
  nonIso : ∀ σ₁ σ₂, σ₁ ≠ σ₂ → ¬ AreIsoUnitary (rep σ₁) (rep σ₂)
  idxEquiv : (Σ σ : Sigma, Fin (a σ) × Fin (r σ)) ≃ ι
  W : Matrix.unitaryGroup ι ℂ
  decomp : ∀ g : L, star W.1 * (ρ g).1 * W.1 = blockDiagRep idxEquiv rep g

attribute [instance] IsotypicDecomp.fintypeSigma IsotypicDecomp.decEqSigma

/-- Injectivity of `blockDiagComm`: multiplicity matrices `X` are uniquely determined. -/
lemma blockDiagComm_injective {ι Sigma : Type*} [DecidableEq Sigma]
    {a r : Sigma → ℕ} (hr : ∀ σ, 0 < r σ)
    (e : (Σ σ : Sigma, Fin (a σ) × Fin (r σ)) ≃ ι)
    {X Y : ∀ σ : Sigma, Matrix (Fin (a σ)) (Fin (a σ)) ℂ}
    (h : blockDiagComm e X = blockDiagComm e Y) : X = Y := by
  funext σ p q
  have u₀ : Fin (r σ) := ⟨0, hr σ⟩
  have hij := congrFun (congrFun h (e ⟨σ, p, u₀⟩)) (e ⟨σ, q, u₀⟩)
  simpa using hij

/-- **Schur's lemma for the commutant** (paper §4, line 107):
A matrix `M` commutes with `ρ(L)` iff `M = W (⨁_σ X_σ ⊗ I_{r_σ}) W^*` for unique
multiplicity matrices `X_σ : Matrix (Fin (a_σ)) (Fin (a_σ)) ℂ`. -/
theorem commutant_iff_exists_blockDiagComm {L ι : Type*} [Group L]
    [Fintype ι] [DecidableEq ι] {ρ : L →* Matrix.unitaryGroup ι ℂ}
    (iso : IsotypicDecomp ρ) (M : Matrix ι ι ℂ) :
    (∀ g : L, (ρ g).1 * M * star (ρ g).1 = M) ↔
      ∃ X : ∀ σ : iso.Sigma, Matrix (Fin (iso.a σ)) (Fin (iso.a σ)) ℂ,
        M = iso.W.1 * blockDiagComm iso.idxEquiv X * star iso.W.1 := by
  have hWmul : ∀ A B : Matrix ι ι ℂ,
      (iso.W.1 * A * star iso.W.1) * (iso.W.1 * B * star iso.W.1) =
        iso.W.1 * (A * B) * star iso.W.1 := unitary_conj_mul iso.W
  have hρ_eq : ∀ g : L, (ρ g).1 = iso.W.1 * blockDiagRep iso.idxEquiv iso.rep g * star iso.W.1 := by
    intro g
    rw [← iso.decomp g]
    calc
      (ρ g).1 = 1 * (ρ g).1 * 1 := by simp
      _ = (iso.W.1 * star iso.W.1) * (ρ g).1 * (iso.W.1 * star iso.W.1) := by
          rw [unitary_coe_mul_star]
      _ = iso.W.1 * (star iso.W.1 * (ρ g).1 * iso.W.1) * star iso.W.1 := by
          simp only [Matrix.mul_assoc]
  constructor
  · intro hcomm
    let N : Matrix ι ι ℂ := star iso.W.1 * M * iso.W.1
    have hMN : M = iso.W.1 * N * star iso.W.1 := by
      dsimp [N]
      calc
        M = (iso.W.1 * star iso.W.1) * M * (iso.W.1 * star iso.W.1) := by
            rw [unitary_coe_mul_star, Matrix.one_mul, Matrix.mul_one]
        _ = iso.W.1 * (star iso.W.1 * M * iso.W.1) * star iso.W.1 := by
            simp only [Matrix.mul_assoc]
    have hNcomm : ∀ g : L, blockDiagRep iso.idxEquiv iso.rep g * N =
        N * blockDiagRep iso.idxEquiv iso.rep g := by
      intro g
      have h1 : (ρ g).1 * M = M * (ρ g).1 := by
        calc
          (ρ g).1 * M = (ρ g).1 * M * (star (ρ g).1 * (ρ g).1) := by
              rw [unitary_coe_star_mul, Matrix.mul_one]
          _ = ((ρ g).1 * M * star (ρ g).1) * (ρ g).1 := by simp only [Matrix.mul_assoc]
          _ = M * (ρ g).1 := by rw [hcomm g]
      rw [← iso.decomp g]
      dsimp [N]
      calc
        star iso.W.1 * (ρ g).1 * iso.W.1 * (star iso.W.1 * M * iso.W.1)
            = star iso.W.1 * (ρ g).1 * (iso.W.1 * star iso.W.1) * M * iso.W.1 := by
              simp only [Matrix.mul_assoc]
        _ = star iso.W.1 * ((ρ g).1 * M) * iso.W.1 := by
              rw [unitary_coe_mul_star, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = star iso.W.1 * (M * (ρ g).1) * iso.W.1 := by rw [h1]
        _ = star iso.W.1 * M * (iso.W.1 * star iso.W.1) * (ρ g).1 * iso.W.1 := by
              rw [unitary_coe_mul_star, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = star iso.W.1 * M * iso.W.1 * (star iso.W.1 * (ρ g).1 * iso.W.1) := by
              simp only [Matrix.mul_assoc]
    let Nblock (σ τ : iso.Sigma) (p : Fin (iso.a σ)) (q : Fin (iso.a τ)) :
        Matrix (Fin (iso.r σ)) (Fin (iso.r τ)) ℂ :=
      Matrix.of fun u v => N (iso.idxEquiv ⟨σ, p, u⟩) (iso.idxEquiv ⟨τ, q, v⟩)
    have hblock_comm : ∀ (σ τ : iso.Sigma) (p : Fin (iso.a σ)) (q : Fin (iso.a τ)) (g : L),
        (iso.rep σ g).1 * Nblock σ τ p q = Nblock σ τ p q * (iso.rep τ g).1 := by
      intro σ τ p q g
      ext u v
      have h := congrFun (congrFun (hNcomm g) (iso.idxEquiv ⟨σ, p, u⟩)) (iso.idxEquiv ⟨τ, q, v⟩)
      simp only [Matrix.mul_apply] at h ⊢
      rw [← iso.idxEquiv.sum_comp, ← iso.idxEquiv.sum_comp, Fintype.sum_sigma, Fintype.sum_sigma] at h
      have hL : ∑ x : iso.Sigma, ∑ y : Fin (iso.a x) × Fin (iso.r x),
          blockDiagRep iso.idxEquiv iso.rep g (iso.idxEquiv ⟨σ, p, u⟩) (iso.idxEquiv ⟨x, y⟩) *
          N (iso.idxEquiv ⟨x, y⟩) (iso.idxEquiv ⟨τ, q, v⟩) =
          ∑ w : Fin (iso.r σ), (iso.rep σ g).1 u w * Nblock σ τ p q w v := by
        rw [Finset.sum_eq_single σ]
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single p]
          · refine Finset.sum_congr rfl fun w _ => by simp [Nblock]
          · intro s _ hsp; exact Finset.sum_eq_zero fun w _ => by simp [Ne.symm hsp]
          · intro hc; exact absurd (Finset.mem_univ p) hc
        · intro x _ hx
          rw [Fintype.sum_prod_type]
          exact Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun w _ => by
            rw [blockDiagRep_apply_equiv, dif_neg (Ne.symm hx), zero_mul]
        · intro hc; exact absurd (Finset.mem_univ σ) hc
      have hR : ∑ x : iso.Sigma, ∑ y : Fin (iso.a x) × Fin (iso.r x),
          N (iso.idxEquiv ⟨σ, p, u⟩) (iso.idxEquiv ⟨x, y⟩) *
          blockDiagRep iso.idxEquiv iso.rep g (iso.idxEquiv ⟨x, y⟩) (iso.idxEquiv ⟨τ, q, v⟩) =
          ∑ w : Fin (iso.r τ), Nblock σ τ p q u w * (iso.rep τ g).1 w v := by
        rw [Finset.sum_eq_single τ]
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single q]
          · refine Finset.sum_congr rfl fun w _ => by simp [Nblock]
          · intro s _ hsq; exact Finset.sum_eq_zero fun w _ => by simp [hsq]
          · intro hc; exact absurd (Finset.mem_univ q) hc
        · intro x _ hx
          rw [Fintype.sum_prod_type]
          exact Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun w _ => by
            rw [blockDiagRep_apply_equiv, dif_neg hx, mul_zero]
        · intro hc; exact absurd (Finset.mem_univ τ) hc
      rw [hL, hR] at h
      exact h
    have hdiag_scalar : ∀ (σ : iso.Sigma) (p q : Fin (iso.a σ)),
        ∃ c : ℂ, Nblock σ σ p q = c • (1 : Matrix (Fin (iso.r σ)) (Fin (iso.r σ)) ℂ) := by
      intro σ p q
      apply schur_scalar_of_irreducible (iso.rep σ) (by rw [Fintype.card_fin]; exact iso.hr σ)
        (iso.irred σ).2
      intro g
      rw [hblock_comm σ σ p q g, Matrix.mul_assoc, unitary_coe_mul_star, Matrix.mul_one]
    let X : ∀ σ : iso.Sigma, Matrix (Fin (iso.a σ)) (Fin (iso.a σ)) ℂ :=
      fun σ => Matrix.of fun p q => Classical.choose (hdiag_scalar σ p q)
    refine ⟨X, ?_⟩
    rw [hMN]
    congr 2
    ext i j
    obtain ⟨⟨σ, p, u⟩, rfl⟩ := iso.idxEquiv.surjective i
    obtain ⟨⟨τ, q, v⟩, rfl⟩ := iso.idxEquiv.surjective j
    rw [blockDiagComm_apply_equiv]
    by_cases hστ : σ = τ
    · subst hστ
      simp only [↓reduceDIte]
      have hsc := Classical.choose_spec (hdiag_scalar σ p q)
      have huv := congrFun (congrFun hsc u) v
      simpa [Nblock, X, Matrix.one_apply] using huv
    · rw [dif_neg hστ]
      have h0 : Nblock σ τ p q = 0 :=
        schur_intertwiner_eq_zero (iso.irred τ) (iso.irred σ) (iso.nonIso τ σ (Ne.symm hστ))
          (hblock_comm σ τ p q)
      exact congrFun (congrFun h0 u) v
  · rintro ⟨X, rfl⟩ g
    calc
      (ρ g).1 * (iso.W.1 * blockDiagComm iso.idxEquiv X * star iso.W.1) * star (ρ g).1
          = (iso.W.1 * blockDiagRep iso.idxEquiv iso.rep g * star iso.W.1) *
              (iso.W.1 * blockDiagComm iso.idxEquiv X * star iso.W.1) * star (ρ g).1 := by
            rw [← hρ_eq g]
      _ = (iso.W.1 * (blockDiagRep iso.idxEquiv iso.rep g * blockDiagComm iso.idxEquiv X) *
              star iso.W.1) * star (ρ g).1 := by rw [hWmul]
      _ = (iso.W.1 * (blockDiagComm iso.idxEquiv X * blockDiagRep iso.idxEquiv iso.rep g) *
              star iso.W.1) * star (ρ g).1 := by rw [blockDiagComm_comm_blockDiagRep]
      _ = (iso.W.1 * blockDiagComm iso.idxEquiv X * star iso.W.1) *
              ((iso.W.1 * blockDiagRep iso.idxEquiv iso.rep g * star iso.W.1) * star (ρ g).1) := by
            rw [← hWmul, Matrix.mul_assoc]
      _ = iso.W.1 * blockDiagComm iso.idxEquiv X * star iso.W.1 := by
            rw [← hρ_eq g, unitary_coe_mul_star, Matrix.mul_one]

/-! ### Constructive Existence of Isotypic Decompositions -/

section Existence

variable {L ι : Type*} [Group L] [Fintype ι] [DecidableEq ι]

/-- Unitary `L`-action on `EuclideanSpace ℂ ι` induced by `ρ : L →* Matrix.unitaryGroup ι ℂ`. -/
noncomputable def repIso (ρ : L →* Matrix.unitaryGroup ι ℂ) (g : L) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι where
  toFun v := (WithLp.equiv 2 (ι → ℂ)).symm ((ρ g).1 *ᵥ WithLp.equiv 2 (ι → ℂ) v)
  invFun v := (WithLp.equiv 2 (ι → ℂ)).symm (star (ρ g).1 *ᵥ WithLp.equiv 2 (ι → ℂ) v)
  left_inv v := by
    ext i
    have h : (star (ρ g).1 *ᵥ ((ρ g).1 *ᵥ WithLp.equiv 2 (ι → ℂ) v)) i = v i := by
      rw [Matrix.mulVec_mulVec, unitary_coe_star_mul, Matrix.one_mulVec]; rfl
    exact h
  right_inv v := by
    ext i
    have h : ((ρ g).1 *ᵥ (star (ρ g).1 *ᵥ WithLp.equiv 2 (ι → ℂ) v)) i = v i := by
      rw [Matrix.mulVec_mulVec, unitary_coe_mul_star, Matrix.one_mulVec]; rfl
    exact h
  map_add' u v := by
    ext i
    change ((ρ g).1 *ᵥ (WithLp.equiv 2 _ u + WithLp.equiv 2 _ v)) i = _
    rw [Matrix.mulVec_add]; rfl
  map_smul' c v := by
    ext i
    change ((ρ g).1 *ᵥ (c • WithLp.equiv 2 _ v)) i = _
    rw [Matrix.mulVec_smul]; rfl
  norm_map' v := by
    let w : EuclideanSpace ℂ ι := (WithLp.equiv 2 (ι → ℂ)).symm ((ρ g).1 *ᵥ WithLp.equiv 2 _ v)
    change ‖w‖ = ‖v‖
    have hinner : ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
      have h1 : ∀ z : EuclideanSpace ℂ ι, ((‖z‖ ^ 2 : ℝ) : ℂ) =
          dotProduct (star (WithLp.equiv 2 _ z)) (WithLp.equiv 2 _ z) := fun z => by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Complex.ofReal_sum]
        simp only [dotProduct, Pi.star_apply]
        refine Finset.sum_congr rfl fun i _ => (complex_star_mul_self _).symm
      apply Complex.ofReal_injective
      rw [h1 w, h1 v]
      change dotProduct (star ((ρ g).1 *ᵥ WithLp.equiv 2 _ v)) ((ρ g).1 *ᵥ WithLp.equiv 2 _ v) = _
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        show (ρ g).1ᴴ = star (ρ g).1 from rfl, unitary_coe_star_mul, Matrix.vecMul_one]
    nlinarith [norm_nonneg v, norm_nonneg w]

/-- Orthogonal complement of a `ρ`-invariant submodule is `ρ`-invariant. -/
lemma repIso_orthogonal_invariant (ρ : L →* Matrix.unitaryGroup ι ℂ)
    {S : Submodule ℂ (EuclideanSpace ℂ ι)}
    (hS : ∀ g : L, ∀ v ∈ S, repIso ρ g v ∈ S)
    (g : L) {w : EuclideanSpace ℂ ι} (hw : w ∈ Sᗮ) :
    repIso ρ g w ∈ Sᗮ := by
  rw [Submodule.mem_orthogonal] at hw ⊢
  intro u hu
  have hu' : repIso ρ g⁻¹ u ∈ S := hS g⁻¹ u hu
  have h1 : inner ℂ (repIso ρ g⁻¹ u) w = 0 := hw (repIso ρ g⁻¹ u) hu'
  have h2 := (repIso ρ g).inner_map_map (repIso ρ g⁻¹ u) w
  have hgg : repIso ρ g (repIso ρ g⁻¹ u) = u := by
    ext i
    change ((ρ g).1 *ᵥ ((ρ g⁻¹).1 *ᵥ WithLp.equiv 2 _ u)) i = u i
    rw [Matrix.mulVec_mulVec, ← Submonoid.coe_mul, ← map_mul, mul_inv_cancel, map_one]
    simp
  rw [hgg] at h2
  exact h2.trans h1

/-- Orthogonal decomposition of any `ρ`-invariant submodule into pairwise orthogonal irreducible
`ρ`-invariant submodules (Maschke via unitarity). -/
lemma exists_orth_irred_decomp (ρ : L →* Matrix.unitaryGroup ι ℂ) :
    ∀ (n : ℕ) (S : Submodule ℂ (EuclideanSpace ℂ ι)),
      Module.finrank ℂ S = n →
      (∀ g : L, ∀ v ∈ S, repIso ρ g v ∈ S) →
      ∃ (m : ℕ) (U : Fin m → Submodule ℂ (EuclideanSpace ℂ ι)),
        (∀ i, U i ≤ S) ∧
        (∀ i, 0 < Module.finrank ℂ (U i)) ∧
        (∀ i, ∀ g : L, ∀ v ∈ U i, repIso ρ g v ∈ U i) ∧
        (∀ i, ∀ W : Submodule ℂ (EuclideanSpace ℂ ι), W ≤ U i →
          (∀ g : L, ∀ v ∈ W, repIso ρ g v ∈ W) → W = ⊥ ∨ W = U i) ∧
        (∀ i j, i ≠ j → ∀ u ∈ U i, ∀ v ∈ U j, inner ℂ u v = 0) ∧
        (⨆ i, U i = S) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hdim hSinv
    by_cases hn0 : n = 0
    · subst hn0
      have hSbot : S = ⊥ := Submodule.finrank_eq_zero.mp hdim
      refine ⟨0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
        fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
      simp [hSbot]
    · by_cases hirred : ∀ W : Submodule ℂ (EuclideanSpace ℂ ι), W ≤ S →
          (∀ g : L, ∀ v ∈ W, repIso ρ g v ∈ W) → W = ⊥ ∨ W = S
      · refine ⟨1, fun _ => S, fun _ => le_rfl, fun _ => by rw [hdim]; omega, fun _ => hSinv,
          fun _ => hirred, fun i j hij => absurd (Subsingleton.elim i j) hij, by simp⟩
      · push_neg at hirred
        obtain ⟨S₁, hS₁le, hS₁inv, hS₁ne_bot, hS₁ne_S⟩ := hirred
        let S₂ : Submodule ℂ (EuclideanSpace ℂ ι) := S ⊓ S₁ᗮ
        have hS₂inv : ∀ g : L, ∀ v ∈ S₂, repIso ρ g v ∈ S₂ := fun g v hv =>
          ⟨hSinv g v hv.1, repIso_orthogonal_invariant ρ hS₁inv g hv.2⟩
        have hsup : S₁ ⊔ S₂ = S := by
          apply le_antisymm (sup_le hS₁le inf_le_left)
          intro x hx
          have hproj : x = (Submodule.orthogonalProjection S₁ x : EuclideanSpace ℂ ι) +
              (x - (Submodule.orthogonalProjection S₁ x : EuclideanSpace ℂ ι)) := by abel
          rw [hproj]
          refine Submodule.add_mem_sup (Submodule.orthogonalProjection S₁ x).2 ?_
          refine ⟨S.sub_mem hx (hS₁le (Submodule.orthogonalProjection S₁ x).2), ?_⟩
          exact Submodule.sub_orthogonalProjection_mem_orthogonal x
        have hinf : S₁ ⊓ S₂ = ⊥ := by
          rw [eq_bot_iff]
          intro x hx
          have hmem : x ∈ S₁ ⊓ S₁ᗮ := ⟨hx.1, hx.2.2⟩
          rw [Submodule.inf_orthogonal_eq_bot] at hmem
          exact hmem
        have hdim_add : Module.finrank ℂ S₁ + Module.finrank ℂ S₂ = n := by
          have h := Submodule.finrank_sup_add_finrank_inf_eq S₁ S₂
          rw [hsup, hinf, finrank_bot, add_zero, hdim] at h
          exact h.symm
        have hdim1_pos : 0 < Module.finrank ℂ S₁ :=
          Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hS₁ne_bot)
        have hdim1_lt : Module.finrank ℂ S₁ < n := by
          have hle : Module.finrank ℂ S₁ ≤ n := by
            rw [← hdim]; exact Submodule.finrank_mono hS₁le
          refine lt_of_le_of_ne hle fun heq => ?_
          exact hS₁ne_S (Submodule.eq_of_le_of_finrank_eq hS₁le (heq.trans hdim.symm))
        have hdim2_lt : Module.finrank ℂ S₂ < n := by omega
        obtain ⟨m₁, U₁, hU₁le, hU₁dim, hU₁inv, hU₁irred, hU₁orth, hU₁sup⟩ :=
          ih (Module.finrank ℂ S₁) hdim1_lt S₁ rfl hS₁inv
        obtain ⟨m₂, U₂, hU₂le, hU₂dim, hU₂inv, hU₂irred, hU₂orth, hU₂sup⟩ :=
          ih (Module.finrank ℂ S₂) hdim2_lt S₂ rfl hS₂inv
        let U : Fin (m₁ + m₂) → Submodule ℂ (EuclideanSpace ℂ ι) := Fin.append U₁ U₂
        have hU_left : ∀ i₁ : Fin m₁, U (Fin.castAdd m₂ i₁) = U₁ i₁ := fun i₁ => by
          simp [U, Fin.append_left]
        have hU_right : ∀ i₂ : Fin m₂, U (Fin.natAdd m₁ i₂) = U₂ i₂ := fun i₂ => by
          simp [U, Fin.append_right]
        refine ⟨m₁ + m₂, U, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro i
          refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
          · rw [hU_left]; exact (hU₁le i₁).trans hS₁le
          · rw [hU_right]; exact (hU₂le i₂).trans inf_le_left
        · intro i
          refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
          · rw [hU_left]; exact hU₁dim i₁
          · rw [hU_right]; exact hU₂dim i₂
        · intro i
          refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
          · rw [hU_left]; exact hU₁inv i₁
          · rw [hU_right]; exact hU₂inv i₂
        · intro i
          refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
          · rw [hU_left]; exact hU₁irred i₁
          · rw [hU_right]; exact hU₂irred i₂
        · intro i j
          refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
          · refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
            · intro hij u hu v hv
              rw [hU_left] at hu hv
              exact hU₁orth i₁ j₁ (fun h => hij (by rw [h])) u hu v hv
            · intro _ u hu v hv
              rw [hU_left] at hu; rw [hU_right] at hv
              exact (Submodule.mem_orthogonal S₁ v).mp (hU₂le j₂ hv).2 u (hU₁le i₁ hu)
          · refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
            · intro _ u hu v hv
              rw [hU_right] at hu; rw [hU_left] at hv
              rw [← inner_conj_symm, (Submodule.mem_orthogonal S₁ u).mp (hU₂le i₂ hu).2 v (hU₁le j₁ hv), map_zero]
            · intro hij u hu v hv
              rw [hU_right] at hu hv
              exact hU₂orth i₂ j₂ (fun h => hij (by rw [h])) u hu v hv
        · rw [← hsup, ← hU₁sup, ← hU₂sup]
          apply le_antisymm
          · refine iSup_le fun i => ?_
            refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
            · rw [hU_left]; exact (le_iSup U₁ i₁).trans le_sup_left
            · rw [hU_right]; exact (le_iSup U₂ i₂).trans le_sup_right
          · refine sup_le (iSup_le fun i₁ => ?_) (iSup_le fun i₂ => ?_)
            · exact le_iSup_of_le (Fin.castAdd m₂ i₁) (by rw [hU_left])
            · exact le_iSup_of_le (Fin.natAdd m₁ i₂) (by rw [hU_right])

/-- Any linear `L`-intertwiner between two irreducible unitary representations can be rescaled
to a unitary `L`-intertwiner (via Schur's lemma on `T^* T`). -/
lemma exists_unitary_intertwiner_of_iso {r₁ r₂ : ℕ}
    {ρ₁ : L →* Matrix.unitaryGroup (Fin r₁) ℂ} {ρ₂ : L →* Matrix.unitaryGroup (Fin r₂) ℂ}
    (h₁ : IsIrredUnitary ρ₁) (hiso : AreIsoUnitary ρ₁ ρ₂) :
    ∃ (heq : r₁ = r₂) (V : Matrix.unitaryGroup (Fin r₁) ℂ),
      ∀ g : L, V.1 * (ρ₁ g).1 = (heq ▸ (ρ₂ g)).1 * V.1 := by
  rcases hiso with ⟨T, hT⟩
  have heq : r₁ = r₂ := by
    have h := T.finrank_eq
    simpa [Module.finrank_pi] using h
  subst heq
  let A : Matrix (Fin r₁) (Fin r₁) ℂ := LinearMap.toMatrix' T.toLinearMap
  have hAcomm : ∀ g : L, A * (ρ₁ g).1 = (ρ₂ g).1 * A := fun g => by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    have h := hT g v
    simpa [A, Matrix.toLin'_apply, Matrix.mulVec_mulVec] using h
  have hAtA_comm : ∀ g : L, (ρ₁ g).1 * (Aᴴ * A) * star (ρ₁ g).1 = Aᴴ * A := by
    intro g
    have hstar : Aᴴ * (ρ₂ g).1 = (ρ₁ g).1 * Aᴴ := by
      have hinv := hAcomm g⁻¹
      have hconj := congrArg Matrix.conjTranspose hinv
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul] at hconj
      have h1 : (ρ₁ g⁻¹).1ᴴ = (ρ₁ g).1 := by
        change star (ρ₁ g⁻¹).1 = (ρ₁ g).1
        rw [map_inv]; exact star_eq_iff_star_eq.mp (by simp)
      have h2 : (ρ₂ g⁻¹).1ᴴ = (ρ₂ g).1 := by
        change star (ρ₂ g⁻¹).1 = (ρ₂ g).1
        rw [map_inv]; exact star_eq_iff_star_eq.mp (by simp)
      rw [h1, h2] at hconj
      exact hconj.symm
    calc
      (ρ₁ g).1 * (Aᴴ * A) * star (ρ₁ g).1
          = (Aᴴ * (ρ₂ g).1) * A * star (ρ₁ g).1 := by rw [← Matrix.mul_assoc, hstar]
      _ = Aᴴ * ((ρ₂ g).1 * A) * star (ρ₁ g).1 := by simp only [Matrix.mul_assoc]
      _ = Aᴴ * (A * (ρ₁ g).1) * star (ρ₁ g).1 := by rw [hAcomm g]
      _ = (Aᴴ * A) * ((ρ₁ g).1 * star (ρ₁ g).1) := by simp only [Matrix.mul_assoc]
      _ = Aᴴ * A := by rw [unitary_coe_mul_star, Matrix.mul_one]
  obtain ⟨c, hc⟩ := schur_scalar_of_irreducible ρ₁ h₁.1 h₁.2 hAtA_comm
  have hpos : (Aᴴ * A).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  have hc_im : c.im = 0 := by
    have htr := posSemidef_trace_im_eq_zero hpos
    rw [hc, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul] at htr
    simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, mul_zero, zero_add] at htr
    exact (mul_eq_zero.mp htr).resolve_right (Nat.cast_ne_zero.mpr (ne_of_gt h₁.1))
  have hc_real : c = (c.re : ℂ) := Complex.ext rfl (by simp [hc_im])
  have hA_ne : A ≠ 0 := by
    intro h0
    have hT0 : ∀ v : Fin r₁ → ℂ, T v = 0 := fun v => by
      have h1 : Matrix.toLin' A v = 0 := by simp [h0]
      simpa [A] using h1
    have hi₀ : Fin r₁ := ⟨0, by simpa using h₁.1⟩
    have hv : (Pi.single hi₀ (1 : ℂ) : Fin r₁ → ℂ) ≠ 0 := by
      intro h; exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h hi₀)
    exact hv (T.injective ((hT0 _).trans (map_zero T).symm))
  have hc_pos : 0 < c.re := by
    have htr : 0 < (Aᴴ * A).trace.re := by
      rw [posSemidef_trace_re_pos_iff hpos]
      intro h0
      apply hA_ne
      ext i j
      have hdiag := congrFun (congrFun h0 j) j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply] at hdiag
      have hre := congrArg Complex.re hdiag
      rw [Complex.re_sum, Complex.zero_re] at hre
      have hterm : ∀ k, (star (A k j) * A k j).re = ‖A k j‖ ^ 2 := fun k => by
        rw [complex_star_mul_self, Complex.ofReal_re]
      simp_rw [hterm] at hre
      have hnorm0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg ‖A k j‖).mp hre i
        (Finset.mem_univ i)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
    rw [hc, hc_real, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul] at htr
    have htr' : 0 < c.re * (Fintype.card (Fin r₁) : ℝ) := by exact_mod_cast htr
    exact pos_of_mul_pos_left htr' (Nat.cast_nonneg _)
  let s : ℝ := Real.sqrt c.re
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hc_pos
  let Vm : Matrix (Fin r₁) (Fin r₁) ℂ := ((s : ℂ)⁻¹) • A
  have hV_unit : star Vm * Vm = 1 := by
    have hstarV : star Vm = ((s : ℂ)⁻¹) • Aᴴ := by
      change ((((s : ℂ)⁻¹) • A)ᴴ) = _
      rw [Matrix.conjTranspose_smul]
      simp [s]
    rw [hstarV, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc, hc_real, smul_smul]
    have hprod : (s : ℂ)⁻¹ * (s : ℂ)⁻¹ * (c.re : ℂ) = 1 := by
      have hss : s * s = c.re := Real.mul_self_sqrt (le_of_lt hc_pos)
      have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)
      have hssC : (s : ℂ) * (s : ℂ) = (c.re : ℂ) := by exact_mod_cast hss
      rw [← hssC]
      field_simp [hsC]
    rw [hprod, one_smul]
  refine ⟨rfl, ⟨Vm, Matrix.mem_unitaryGroup_iff.mpr (Matrix.mul_eq_one_comm.mp hV_unit)⟩, fun g => ?_⟩
  change (((s : ℂ)⁻¹) • A) * (ρ₁ g).1 = (ρ₂ g).1 * (((s : ℂ)⁻¹) • A)
  rw [Matrix.smul_mul, Matrix.mul_smul, hAcomm g]

/-- Helper: extract the unitary matrix representation on an invariant submodule `U` in an
orthonormal basis `b`. -/
noncomputable def submoduleRep (ρ : L →* Matrix.unitaryGroup ι ℂ)
    (U : Submodule ℂ (EuclideanSpace ℂ ι)) (hUinv : ∀ g : L, ∀ v ∈ U, repIso ρ g v ∈ U)
    {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ U) :
    L →* Matrix.unitaryGroup (Fin n) ℂ := by
  let actU (g : L) : U ≃ₗᵢ[ℂ] U :=
    { toFun := fun v => ⟨repIso ρ g v.1, hUinv g v.1 v.2⟩
      invFun := fun v => ⟨repIso ρ g⁻¹ v.1, hUinv g⁻¹ v.1 v.2⟩
      left_inv := fun v => by
        apply Subtype.ext; ext x
        change ((ρ g⁻¹).1 *ᵥ ((ρ g).1 *ᵥ WithLp.equiv 2 _ v.1)) x = v.1 x
        rw [Matrix.mulVec_mulVec, ← Submonoid.coe_mul, ← map_mul, inv_mul_cancel, map_one]; simp
      right_inv := fun v => by
        apply Subtype.ext; ext x
        change ((ρ g).1 *ᵥ ((ρ g⁻¹).1 *ᵥ WithLp.equiv 2 _ v.1)) x = v.1 x
        rw [Matrix.mulVec_mulVec, ← Submonoid.coe_mul, ← map_mul, mul_inv_cancel, map_one]; simp
      map_add' := fun _ _ => Subtype.ext (map_add (repIso ρ g) _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul (repIso ρ g) _ _)
      norm_map' := fun v => (repIso ρ g).norm_map v.1 }
  let e := EuclideanSpace.basisFun (Fin n) ℂ
  let matOf (T : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) :
      Matrix.unitaryGroup (Fin n) ℂ := by
    let M := LinearMap.toMatrix e.toBasis e.toBasis T.toLinearMap
    refine ⟨M, Matrix.mem_unitaryGroup_iff.mpr (Matrix.mul_eq_one_comm.mp ?_)⟩
    ext j₁ j₂
    simp only [Matrix.mul_apply, Matrix.one_apply]
    have hM : ∀ a b', M a b' = (T (e b')) a := fun a b' => by simp [M, LinearMap.toMatrix_apply, e]
    have h1 := T.inner_map_map (e j₁) (e j₂)
    rw [orthonormal_iff_ite.mp e.orthonormal j₁ j₂] at h1
    rw [← h1, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Pi.star_apply]
    refine Finset.sum_congr rfl fun k _ => by
      have hs : (star M) j₁ k = star (M k j₁) := rfl
      rw [hs, hM, hM, mul_comm]; rfl
  refine
    { toFun := fun g => matOf ((b.repr.symm.trans (actU g)).trans b.repr)
      map_one' := by
        apply Subtype.ext; ext x y
        dsimp only [matOf]
        rw [LinearMap.toMatrix_apply]
        have hact1 : actU 1 (b.repr.symm (e y)) = b.repr.symm (e y) := by
          apply Subtype.ext; ext z; simp [actU, repIso]
        have hrepr : (e.toBasis.repr (((b.repr.symm.trans (actU 1)).trans b.repr).toLinearMap (e.toBasis y))) x =
            (b.repr (actU 1 (b.repr.symm (e y)))) x := by simp [e]
        rw [hrepr, hact1, LinearIsometryEquiv.apply_symm_apply]
        simp [e, Matrix.one_apply, eq_comm]
      map_mul' := fun g₁ g₂ => by
        apply Subtype.ext
        have hcomp : ((b.repr.symm.trans (actU (g₁ * g₂))).trans b.repr).toLinearMap =
            ((b.repr.symm.trans (actU g₁)).trans b.repr).toLinearMap.comp
              ((b.repr.symm.trans (actU g₂)).trans b.repr).toLinearMap := by
          apply LinearMap.ext; intro v
          change b.repr (actU (g₁ * g₂) (b.repr.symm v)) =
            b.repr (actU g₁ (b.repr.symm (b.repr (actU g₂ (b.repr.symm v)))))
          rw [LinearIsometryEquiv.symm_apply_apply]
          congr 1; apply Subtype.ext; ext x
          change ((ρ (g₁ * g₂)).1 *ᵥ _) x = ((ρ g₁).1 *ᵥ ((ρ g₂).1 *ᵥ _)) x
          rw [map_mul, Submonoid.coe_mul, Matrix.mulVec_mulVec]
        change LinearMap.toMatrix e.toBasis e.toBasis _ =
          LinearMap.toMatrix e.toBasis e.toBasis _ * LinearMap.toMatrix e.toBasis e.toBasis _
        rw [hcomp]
        exact LinearMap.toMatrix_comp _ _ _ _ _ }

lemma submoduleRep_mulVec (ρ : L →* Matrix.unitaryGroup ι ℂ)
    (U : Submodule ℂ (EuclideanSpace ℂ ι)) (hUinv : ∀ g : L, ∀ v ∈ U, repIso ρ g v ∈ U)
    {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ U) (g : L) (v : U) :
    (submoduleRep ρ U hUinv b g).1 *ᵥ WithLp.equiv 2 _ (b.repr v) =
      WithLp.equiv 2 _ (b.repr ⟨repIso ρ g v.1, hUinv g v.1 v.2⟩) := by
  let e := EuclideanSpace.basisFun (Fin n) ℂ
  have h := LinearMap.toMatrix_mulVec_repr e.toBasis e.toBasis
    (((b.repr.symm.trans
      { toFun := fun v : U => ⟨repIso ρ g v.1, hUinv g v.1 v.2⟩
        invFun := fun v : U => ⟨repIso ρ g⁻¹ v.1, hUinv g⁻¹ v.1 v.2⟩
        left_inv := fun v => by
          apply Subtype.ext; ext x
          change ((ρ g⁻¹).1 *ᵥ ((ρ g).1 *ᵥ WithLp.equiv 2 _ v.1)) x = v.1 x
          rw [Matrix.mulVec_mulVec, ← Submonoid.coe_mul, ← map_mul, inv_mul_cancel, map_one]; simp
        right_inv := fun v => by
          apply Subtype.ext; ext x
          change ((ρ g).1 *ᵥ ((ρ g⁻¹).1 *ᵥ WithLp.equiv 2 _ v.1)) x = v.1 x
          rw [Matrix.mulVec_mulVec, ← Submonoid.coe_mul, ← map_mul, mul_inv_cancel, map_one]; simp
        map_add' := fun _ _ => Subtype.ext (map_add (repIso ρ g) _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul (repIso ρ g) _ _)
        norm_map' := fun v => (repIso ρ g).norm_map v.1 }).trans b.repr).toLinearMap) (b.repr v)
  simpa [submoduleRep, e] using h

lemma submoduleRep_isIrred (ρ : L →* Matrix.unitaryGroup ι ℂ)
    (U : Submodule ℂ (EuclideanSpace ℂ ι)) (hUdim : 0 < Module.finrank ℂ U)
    (hUinv : ∀ g : L, ∀ v ∈ U, repIso ρ g v ∈ U)
    (hUirred : ∀ W : Submodule ℂ (EuclideanSpace ℂ ι), W ≤ U →
      (∀ g : L, ∀ v ∈ W, repIso ρ g v ∈ W) → W = ⊥ ∨ W = U)
    {n : ℕ} (hn : n = Module.finrank ℂ U) (b : OrthonormalBasis (Fin n) ℂ U) :
    IsIrredUnitary (submoduleRep ρ U hUinv b) := by
  refine ⟨by rw [Fintype.card_fin, hn]; exact hUdim, fun W hW => ?_⟩
  let eB : (Fin n → ℂ) ≃ₗ[ℂ] U :=
    (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm.trans b.repr.symm.toLinearEquiv
  let W' : Submodule ℂ (EuclideanSpace ℂ ι) := (W.map eB.toLinearMap).map U.subtype
  have hW'le : W' ≤ U := fun x hx => by
    rcases Submodule.mem_map.mp hx with ⟨y, _, rfl⟩; exact y.2
  have hW'inv : ∀ g : L, ∀ v ∈ W', repIso ρ g v ∈ W' := by
    intro g v hv
    rcases Submodule.mem_map.mp hv with ⟨y, hy, rfl⟩
    rcases Submodule.mem_map.mp hy with ⟨u, huW, rfl⟩
    refine Submodule.mem_map.mpr
      ⟨⟨repIso ρ g (eB u).1, hUinv g (eB u).1 (eB u).2⟩,
       Submodule.mem_map.mpr ⟨(submoduleRep ρ U hUinv b g).1 *ᵥ u, hW g u huW, ?_⟩, rfl⟩
    have hu_eq : WithLp.equiv 2 _ (b.repr (eB u)) = u := by ext k; simp [eB]
    have hm := submoduleRep_mulVec ρ U hUinv b g (eB u)
    rw [hu_eq] at hm
    apply b.repr.injective
    ext k
    have hk1 : (b.repr (eB ((submoduleRep ρ U hUinv b g).1 *ᵥ u))) k =
        ((submoduleRep ρ U hUinv b g).1 *ᵥ u) k := by simp [eB]
    change (b.repr (eB ((submoduleRep ρ U hUinv b g).1 *ᵥ u))) k = _
    rw [hk1]
    exact congrFun hm k
  rcases hUirred W' hW'le hW'inv with hbot | htop
  · left
    rw [Submodule.eq_bot_iff]
    intro u huW
    have hmem : (eB u : EuclideanSpace ℂ ι) ∈ W' :=
      Submodule.mem_map_of_mem (Submodule.mem_map_of_mem huW)
    rw [hbot, Submodule.mem_bot] at hmem
    have heB0 : eB u = 0 := Subtype.ext hmem
    exact eB.injective (heB0.trans (map_zero eB).symm)
  · right
    rw [Submodule.eq_top_iff']
    intro u
    have hmem : (eB u : EuclideanSpace ℂ ι) ∈ W' := by rw [htop]; exact (eB u).2
    rcases Submodule.mem_map.mp hmem with ⟨y, hy, hyEq⟩
    rcases Submodule.mem_map.mp hy with ⟨u', hu'W, rfl⟩
    have hu'u : u' = u := eB.injective (Subtype.ext hyEq)
    rw [← hu'u]
    exact hu'W

private lemma orthonormalBasis_repr_symm_inner {ι : Type*} [Fintype ι] {n : ℕ}
    (U : Submodule ℂ (EuclideanSpace ℂ ι)) (b : OrthonormalBasis (Fin n) ℂ U)
    (c₁ c₂ : EuclideanSpace ℂ (Fin n)) :
    inner ℂ ((b.repr.symm c₁ : U) : EuclideanSpace ℂ ι)
      ((b.repr.symm c₂ : U) : EuclideanSpace ℂ ι) =
      ∑ k : Fin n, star (c₁ k) * c₂ k := by
  have h1 : (b.repr.symm c₁ : U) = ∑ k : Fin n, c₁ k • b k := by
    rw [← b.sum_repr (b.repr.symm c₁)]
    simp [LinearIsometryEquiv.apply_symm_apply]
  have h2 : (b.repr.symm c₂ : U) = ∑ j : Fin n, c₂ j • b j := by
    rw [← b.sum_repr (b.repr.symm c₂)]
    simp [LinearIsometryEquiv.apply_symm_apply]
  rw [h1, h2, AddSubmonoidClass.coe_finset_sum, AddSubmonoidClass.coe_finset_sum, sum_inner]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_sum, Finset.sum_eq_single k]
  · simp only [SetLike.val_smul, inner_smul_left, inner_smul_right]
    have horth : inner ℂ ((b k : U) : EuclideanSpace ℂ ι) ((b k : U) : EuclideanSpace ℂ ι) = 1 := by
      have := orthonormal_iff_ite.mp b.orthonormal k k
      rw [if_pos rfl] at this
      exact this
    rw [horth, mul_one, mul_comm]; rfl
  · intro j _ hjk
    simp only [SetLike.val_smul, inner_smul_left, inner_smul_right]
    have horth : inner ℂ ((b k : U) : EuclideanSpace ℂ ι) ((b j : U) : EuclideanSpace ℂ ι) = 0 := by
      have := orthonormal_iff_ite.mp b.orthonormal k j
      rw [if_neg (Ne.symm hjk)] at this
      exact this
    rw [horth, mul_zero, mul_zero]
  · intro hc; exact absurd (Finset.mem_univ k) hc

set_option maxHeartbeats 400000 in
/-- **Existence of isotypic decomposition**: Every finite-dimensional unitary representation
`ρ : L →* U(ι)` admits an isotypic decomposition `V ≅ ⨁_σ ℂ^{a_σ} ⊗ W_σ`. -/
theorem exists_isotypicDecomp (ρ : L →* Matrix.unitaryGroup ι ℂ) :
    Nonempty (IsotypicDecomp ρ) := by
  obtain ⟨m, U, _, hUdim, hUinv, hUirred, hUorth, hUsup⟩ :=
    exists_orth_irred_decomp ρ (Module.finrank ℂ (⊤ : Submodule ℂ (EuclideanSpace ℂ ι))) ⊤ rfl
      (fun _ _ _ => Submodule.mem_top)
  let d : Fin m → ℕ := fun i => Module.finrank ℂ (U i)
  let b : ∀ i : Fin m, OrthonormalBasis (Fin (d i)) ℂ (U i) := fun i =>
    (stdOrthonormalBasis ℂ (U i)).reindex
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_fin]))
  let ρi : ∀ i : Fin m, L →* Matrix.unitaryGroup (Fin (d i)) ℂ :=
    fun i => submoduleRep ρ (U i) (hUinv i) (b i)
  have hρi_irred : ∀ i : Fin m, IsIrredUnitary (ρi i) :=
    fun i => submoduleRep_isIrred ρ (U i) (hUdim i) (hUinv i) (hUirred i) rfl (b i)
  let setoid : Setoid (Fin m) :=
    { r := fun i j => AreIsoUnitary (ρi i) (ρi j)
      iseqv := ⟨fun i => areIsoUnitary_refl (ρi i),
        fun h => areIsoUnitary_symm h,
        fun h₁ h₂ => areIsoUnitary_trans h₁ h₂⟩ }
  let Sigma := Quotient setoid
  letI : DecidableRel setoid.r := Classical.decRel _
  letI : DecidableEq Sigma := Classical.decEq Sigma
  letI : Fintype Sigma := Quotient.fintype setoid
  let repIdx : Sigma → Fin m := fun σ => Quotient.out σ
  let r : Sigma → ℕ := fun σ => d (repIdx σ)
  let rep : ∀ σ : Sigma, L →* Matrix.unitaryGroup (Fin (r σ)) ℂ := fun σ => ρi (repIdx σ)
  let fiber (σ : Sigma) := { i : Fin m // Quotient.mk setoid i = σ }
  letI : ∀ σ : Sigma, Fintype (fiber σ) := fun σ => Subtype.fintype _
  let a : Sigma → ℕ := fun σ => Fintype.card (fiber σ)
  have ha : ∀ σ, 0 < a σ := fun σ =>
    Fintype.card_pos_iff.mpr ⟨⟨repIdx σ, Quotient.out_eq σ⟩⟩
  have hr : ∀ σ, 0 < r σ := fun σ => hUdim (repIdx σ)
  have hnonIso : ∀ σ₁ σ₂ : Sigma, σ₁ ≠ σ₂ → ¬ AreIsoUnitary (rep σ₁) (rep σ₂) := by
    intro σ₁ σ₂ hne hiso
    apply hne
    have hq : Quotient.mk setoid (repIdx σ₁) = Quotient.mk setoid (repIdx σ₂) :=
      Quotient.sound hiso
    rwa [Quotient.out_eq, Quotient.out_eq] at hq
  let fibEquiv (σ : Sigma) : Fin (a σ) ≃ fiber σ := (Fintype.equivFin (fiber σ)).symm
  have hunit_inter : ∀ (σ : Sigma) (p : Fin (a σ)),
      ∃ (heq : r σ = d (fibEquiv σ p).1) (V : Matrix.unitaryGroup (Fin (r σ)) ℂ),
        ∀ g : L, V.1 * (rep σ g).1 = (heq ▸ (ρi (fibEquiv σ p).1 g)).1 * V.1 := by
    intro σ p
    have hiso : AreIsoUnitary (rep σ) (ρi (fibEquiv σ p).1) :=
      Quotient.exact ((Quotient.out_eq σ).trans (fibEquiv σ p).2.symm)
    exact exists_unitary_intertwiner_of_iso (hρi_irred (repIdx σ)) hiso
  let vBasis : (Σ σ : Sigma, Fin (a σ) × Fin (r σ)) → EuclideanSpace ℂ ι := fun ⟨σ, p, u⟩ =>
    let i := (fibEquiv σ p).1
    let heq := Classical.choose (hunit_inter σ p)
    let V := Classical.choose (Classical.choose_spec (hunit_inter σ p))
    let col : EuclideanSpace ℂ (Fin (d i)) :=
      (WithLp.equiv 2 _).symm (fun k => V.1 (heq ▸ k) u)
    ((b i).repr.symm col : EuclideanSpace ℂ ι)
  have hvBasis_orth : Orthonormal ℂ vBasis := by
    rw [orthonormal_iff_ite]
    rintro ⟨σ₁, p₁, u₁⟩ ⟨σ₂, p₂, u₂⟩
    by_cases hi : (fibEquiv σ₁ p₁).1 = (fibEquiv σ₂ p₂).1
    · have hσ : σ₁ = σ₂ := (fibEquiv σ₁ p₁).2.symm.trans (by rw [hi]; exact (fibEquiv σ₂ p₂).2)
      subst hσ
      have hp : p₁ = p₂ := (fibEquiv σ₁).injective (Subtype.ext hi)
      subst hp
      let i₁ := (fibEquiv σ₁ p₁).1
      let heq := Classical.choose (hunit_inter σ₁ p₁)
      let V := Classical.choose (Classical.choose_spec (hunit_inter σ₁ p₁))
      let c₁ : EuclideanSpace ℂ (Fin (d i₁)) := (WithLp.equiv 2 _).symm (fun k => V.1 (heq ▸ k) u₁)
      let c₂ : EuclideanSpace ℂ (Fin (d i₁)) := (WithLp.equiv 2 _).symm (fun k => V.1 (heq ▸ k) u₂)
      have hv1 : vBasis ⟨σ₁, p₁, u₁⟩ = ((b i₁).repr.symm c₁ : EuclideanSpace ℂ ι) := rfl
      have hv2 : vBasis ⟨σ₁, p₁, u₂⟩ = ((b i₁).repr.symm c₂ : EuclideanSpace ℂ ι) := rfl
      rw [hv1, hv2, orthonormalBasis_repr_symm_inner (U i₁) (b i₁) c₁ c₂]
      have hinner_V : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (M : Matrix.unitaryGroup (Fin n₁) ℂ) (x y : Fin n₁),
          ∑ k : Fin n₂, M.1 (h ▸ k) y * star (M.1 (h ▸ k) x) = if x = y then 1 else 0 := by
        rintro n _ rfl M x y
        have hunit := congrFun (congrFun (unitary_coe_star_mul M) x) y
        simp only [Matrix.mul_apply, Matrix.one_apply] at hunit
        rw [← hunit]
        refine Finset.sum_congr rfl fun k _ => by
          have hs : (star M.1) x k = star (M.1 k x) := rfl
          rw [hs, mul_comm]
      have hgoal : (if (⟨σ₁, p₁, u₁⟩ : Σ σ, Fin (a σ) × Fin (r σ)) = ⟨σ₁, p₁, u₂⟩ then (1 : ℂ) else 0) =
          if u₁ = u₂ then 1 else 0 := by
        by_cases hu : u₁ = u₂ <;> simp [hu]
      rw [hgoal, ← hinner_V heq V u₁ u₂]
      refine Finset.sum_congr rfl fun k _ => by
        change star (V.1 (heq ▸ k) u₁) * V.1 (heq ▸ k) u₂ = _
        rw [mul_comm]
    · have hne_pair : (⟨σ₁, p₁, u₁⟩ : Σ σ, Fin (a σ) × Fin (r σ)) ≠ ⟨σ₂, p₂, u₂⟩ := by
        intro heq; cases heq; exact hi rfl
      rw [if_neg hne_pair]
      exact hUorth (fibEquiv σ₁ p₁).1 (fibEquiv σ₂ p₂).1 hi _ ((b _).repr.symm _).2 _ ((b _).repr.symm _).2
  have hvBasis_span : Submodule.span ℂ (Set.range vBasis) = ⊤ := by
    apply le_antisymm le_top
    rw [← hUsup]
    refine iSup_le fun i => ?_
    let σ : Sigma := Quotient.mk setoid i
    let p : Fin (a σ) := (fibEquiv σ).symm ⟨i, rfl⟩
    have hi_eq : (fibEquiv σ p).1 = i := by simp [p]
    intro x hx
    let heq := Classical.choose (hunit_inter σ p)
    let V := Classical.choose (Classical.choose_spec (hunit_inter σ p))
    have hheq : r σ = d i := by simpa [hi_eq] using heq
    let coeffs : Fin (r σ) → ℂ := star V.1 *ᵥ (fun k : Fin (r σ) => (b i).repr ⟨x, hx⟩ (hheq ▸ k))
    have hx_eq : x = ∑ u : Fin (r σ), coeffs u • vBasis ⟨σ, p, u⟩ := by
      have hv_mem : ∀ u : Fin (r σ), vBasis ⟨σ, p, u⟩ ∈ U i := fun u => by
        have hmem_fib : vBasis ⟨σ, p, u⟩ ∈ U (fibEquiv σ p).1 := ((b (fibEquiv σ p).1).repr.symm _).2
        rwa [hi_eq] at hmem_fib
      have hmem_sum : (∑ u : Fin (r σ), coeffs u • vBasis ⟨σ, p, u⟩) ∈ U i :=
        (U i).sum_mem fun u _ => (U i).smul_mem _ (hv_mem u)
      have hcoord : (b i).repr ⟨x, hx⟩ =
          (b i).repr ⟨∑ u : Fin (r σ), coeffs u • vBasis ⟨σ, p, u⟩, hmem_sum⟩ := by
        ext k
        have hsum_repr : (b i).repr ⟨∑ u : Fin (r σ), coeffs u • vBasis ⟨σ, p, u⟩, hmem_sum⟩ =
            ∑ u : Fin (r σ), coeffs u • (b i).repr ⟨vBasis ⟨σ, p, u⟩, hv_mem u⟩ := by
          simp_rw [← map_smul]
          rw [← map_sum]
          congr 1; apply Subtype.ext; simp
        rw [hsum_repr]
        have hsum_eval : ∀ (s : Finset (Fin (r σ))) (f : Fin (r σ) → EuclideanSpace ℂ (Fin (d i))),
            (∑ u ∈ s, f u) k = ∑ u ∈ s, f u k := by
          intro s f
          induction s using Finset.induction_on with
          | empty => simp
          | insert u s hu ih =>
            rw [Finset.sum_insert hu, Finset.sum_insert hu]
            change f u k + (∑ y ∈ s, f y) k = f u k + ∑ y ∈ s, f y k
            rw [ih]
        rw [hsum_eval]
        have hterm : ∀ u : Fin (r σ),
            (coeffs u • (b i).repr ⟨vBasis ⟨σ, p, u⟩, hv_mem u⟩) k =
            V.1 (hheq.symm ▸ k) u * coeffs u := by
          intro u
          change coeffs u * ((b i).repr ⟨vBasis ⟨σ, p, u⟩, hv_mem u⟩) k = _
          rw [mul_comm]; congr 1
          dsimp [vBasis]
          have hsub : ∀ {i' : Fin m} (hii : i' = i) (heq' : r σ = d i')
              (V' : Matrix.unitaryGroup (Fin (r σ)) ℂ) (k' : Fin (d i)),
              (b i).repr ⟨((b i').repr.symm ((WithLp.equiv 2 _).symm (fun j => V'.1 (heq' ▸ j) u)) : EuclideanSpace ℂ ι),
                by subst hii; exact ((b i').repr.symm _).2⟩ k' = V'.1 ((hii ▸ heq').symm ▸ k') u := by
            intro i' hii heq' V' k'
            subst hii
            rw [Subtype.eta, LinearIsometryEquiv.apply_symm_apply]
            rfl
          exact hsub hi_eq heq V k
        simp_rw [hterm]
        have hVmul : ∑ u : Fin (r σ), V.1 (hheq.symm ▸ k) u * coeffs u =
            ((V.1 * star V.1) *ᵥ (fun j : Fin (r σ) => (b i).repr ⟨x, hx⟩ (hheq ▸ j))) (hheq.symm ▸ k) := by
          rw [← Matrix.mulVec_mulVec]; rfl
        rw [hVmul, unitary_coe_mul_star, Matrix.one_mulVec]
        have hcast : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (f : Fin n₂ → ℂ) (k' : Fin n₂),
            f (h ▸ (h.symm ▸ k')) = f k' := by rintro _ _ rfl _ _; rfl
        exact (hcast hheq (fun j => (b i).repr ⟨x, hx⟩ j) k).symm
      exact congrArg Subtype.val ((b i).repr.injective hcoord)
    rw [hx_eq]
    exact Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨σ, p, u⟩, rfl⟩)
  let ob : OrthonormalBasis (Σ σ : Sigma, Fin (a σ) × Fin (r σ)) ℂ (EuclideanSpace ℂ ι) :=
    OrthonormalBasis.mkOfOrthogonalEqBot hvBasis_orth (by
      rw [hvBasis_span, Submodule.top_orthogonal_eq_bot])
  have hcard_eq : Fintype.card (Σ σ : Sigma, Fin (a σ) × Fin (r σ)) = Fintype.card ι := by
    have h1 := Module.finrank_eq_card_basis ob.toBasis
    rw [finrank_euclideanSpace] at h1
    exact h1.symm
  let idxEquiv : (Σ σ : Sigma, Fin (a σ) × Fin (r σ)) ≃ ι := Fintype.equivOfCardEq hcard_eq
  let obI : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι) := ob.reindex idxEquiv
  let Wmat : Matrix ι ι ℂ := Matrix.of fun x y => (obI y) x
  have hWmat_apply : ∀ x y : ι, Wmat x y = (obI y) x := fun _ _ => rfl
  have hW_unit : Wmat ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    apply Matrix.mul_eq_one_comm.mp
    ext j₁ j₂
    simp only [Matrix.mul_apply, Matrix.one_apply]
    have h1 := orthonormal_iff_ite.mp obI.orthonormal j₁ j₂
    rw [← h1, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Pi.star_apply]
    refine Finset.sum_congr rfl fun k _ => by
      have hs : (star Wmat) j₁ k = star (Wmat k j₁) := rfl
      rw [hs, hWmat_apply, hWmat_apply, mul_comm]; rfl
  let W : Matrix.unitaryGroup ι ℂ := ⟨Wmat, hW_unit⟩
  have hdecomp : ∀ g : L, star W.1 * (ρ g).1 * W.1 = blockDiagRep idxEquiv rep g := by
    intro g
    have hmul : (ρ g).1 * W.1 = W.1 * blockDiagRep idxEquiv rep g := by
      ext x j
      obtain ⟨⟨σ, p, u⟩, rfl⟩ := idxEquiv.surjective j
      change ∑ k : ι, (ρ g).1 x k * Wmat k (idxEquiv ⟨σ, p, u⟩) =
        ∑ k : ι, Wmat x k * blockDiagRep idxEquiv rep g k (idxEquiv ⟨σ, p, u⟩)
      simp_rw [hWmat_apply]
      have hLHS : ∑ k : ι, (ρ g).1 x k * (obI (idxEquiv ⟨σ, p, u⟩)) k =
          (repIso ρ g (vBasis ⟨σ, p, u⟩)) x := by
        have hob : obI (idxEquiv ⟨σ, p, u⟩) = vBasis ⟨σ, p, u⟩ := by simp [obI, ob]
        rw [hob]; rfl
      have hRHS : ∑ k : ι, (obI k) x * blockDiagRep idxEquiv rep g k (idxEquiv ⟨σ, p, u⟩) =
          ∑ w : Fin (r σ), (vBasis ⟨σ, p, w⟩) x * (rep σ g).1 w u := by
        rw [← idxEquiv.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single σ]
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single p]
          · refine Finset.sum_congr rfl fun w _ => by
              have hob : obI (idxEquiv ⟨σ, p, w⟩) = vBasis ⟨σ, p, w⟩ := by simp [obI, ob]
              simp [hob]
          · intro s _ hsp; exact Finset.sum_eq_zero fun w _ => by simp [hsp]
          · intro hc; exact absurd (Finset.mem_univ p) hc
        · intro τ _ hτσ
          rw [Fintype.sum_prod_type]
          exact Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun w _ => by
            rw [blockDiagRep_apply_equiv, dif_neg hτσ, mul_zero]
        · intro hc; exact absurd (Finset.mem_univ σ) hc
      rw [hLHS, hRHS]
      let i := (fibEquiv σ p).1
      let heq := Classical.choose (hunit_inter σ p)
      let V := Classical.choose (Classical.choose_spec (hunit_inter σ p))
      have hVcomm : V.1 * (rep σ g).1 = (heq ▸ (ρi i g)).1 * V.1 :=
        Classical.choose_spec (Classical.choose_spec (hunit_inter σ p)) g
      let v_u : U i := (b i).repr.symm ((WithLp.equiv 2 _).symm (fun k => V.1 (heq ▸ k) u))
      have hact_eq : (⟨repIso ρ g v_u.1, hUinv i g v_u.1 v_u.2⟩ : U i) =
          ∑ w : Fin (r σ), (rep σ g).1 w u •
            (b i).repr.symm ((WithLp.equiv 2 _).symm (fun k => V.1 (heq ▸ k) w)) := by
        apply (b i).repr.injective
        have hLHS' : WithLp.equiv 2 _ ((b i).repr ⟨repIso ρ g v_u.1, hUinv i g v_u.1 v_u.2⟩) =
            (ρi i g).1 *ᵥ (fun k => V.1 (heq ▸ k) u) := by
          rw [← submoduleRep_mulVec ρ (U i) (hUinv i) (b i) g v_u]
          change (ρi i g).1 *ᵥ _ = (ρi i g).1 *ᵥ _
          ext k; simp [v_u]
        ext k
        have hsum_eval : ∀ (s : Finset (Fin (r σ))) (f : Fin (r σ) → EuclideanSpace ℂ (Fin (d i))),
            (∑ w ∈ s, f w) k = ∑ w ∈ s, f w k := by
          intro s f
          induction s using Finset.induction_on with
          | empty => simp
          | insert w s hw ih =>
            rw [Finset.sum_insert hw, Finset.sum_insert hw]
            change f w k + (∑ y ∈ s, f y) k = f w k + ∑ y ∈ s, f y k
            rw [ih]
        rw [map_sum, hsum_eval]
        change (WithLp.equiv 2 _ ((b i).repr ⟨repIso ρ g v_u.1, hUinv i g v_u.1 v_u.2⟩)) k = _
        rw [hLHS']
        have hterm : ∀ w : Fin (r σ),
            ((b i).repr ((rep σ g).1 w u •
              (b i).repr.symm ((WithLp.equiv 2 _).symm (fun j => V.1 (heq ▸ j) w)))) k =
            V.1 (heq ▸ k) w * (rep σ g).1 w u := fun w => by
          rw [map_smul, LinearIsometryEquiv.apply_symm_apply]
          change (rep σ g).1 w u * V.1 (heq ▸ k) w = _
          ring
        simp_rw [hterm]
        have hVcol := congrFun (congrFun hVcomm (heq ▸ k)) u
        simp only [Matrix.mul_apply] at hVcol
        rw [hVcol]
        have hcast_mv : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (M : Matrix.unitaryGroup (Fin n₂) ℂ)
            (N : Matrix.unitaryGroup (Fin n₁) ℂ) (k' : Fin n₂) (u' : Fin n₁),
            (M.1 *ᵥ (fun j : Fin n₂ => N.1 (h ▸ j) u')) k' =
            ∑ j : Fin n₁, (h ▸ M).1 (h ▸ k') j * N.1 j u' := by
          rintro n _ rfl M N k' u'; rfl
        exact hcast_mv heq (ρi i g) V k u
      have hval := congrFun (congrArg (fun z : U i => (z.1 : EuclideanSpace ℂ ι)) hact_eq) x
      dsimp only at hval
      have hsum_eval_X : ∀ (s : Finset (Fin (r σ))) (f : Fin (r σ) → EuclideanSpace ℂ ι),
          (∑ w ∈ s, f w) x = ∑ w ∈ s, f w x := by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp
        | insert w s hw ih =>
          rw [Finset.sum_insert hw, Finset.sum_insert hw]
          change f w x + (∑ y ∈ s, f y) x = f w x + ∑ y ∈ s, f y x
          rw [ih]
      rw [AddSubmonoidClass.coe_finset_sum, hsum_eval_X] at hval
      change (repIso ρ g (vBasis ⟨σ, p, u⟩)) x = _ at hval
      rw [hval]
      refine Finset.sum_congr rfl fun w _ => ?_
      change (rep σ g).1 w u * (vBasis ⟨σ, p, w⟩) x = (vBasis ⟨σ, p, w⟩) x * (rep σ g).1 w u
      ring
    calc
      star W.1 * (ρ g).1 * W.1 = star W.1 * ((ρ g).1 * W.1) := by rw [Matrix.mul_assoc]
      _ = star W.1 * (W.1 * blockDiagRep idxEquiv rep g) := by rw [hmul]
      _ = (star W.1 * W.1) * blockDiagRep idxEquiv rep g := by rw [← Matrix.mul_assoc]
      _ = blockDiagRep idxEquiv rep g := by rw [unitary_coe_star_mul, Matrix.one_mul]
  exact ⟨{
    Sigma := Sigma
    a := a
    ha := ha
    r := r
    hr := hr
    rep := rep
    irred := fun σ => hρi_irred (repIdx σ)
    nonIso := hnonIso
    idxEquiv := idxEquiv
    W := W
    decomp := hdecomp
  }⟩

end Existence

end IsotypicDecomp

end QuantumJohnson
