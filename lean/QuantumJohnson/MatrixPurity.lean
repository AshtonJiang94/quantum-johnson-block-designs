import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

open scoped Matrix BigOperators ComplexOrder

namespace QuantumJohnson

section Helpers

lemma complex_mul_star_self (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma complex_star_mul_self (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, complex_mul_star_self]

lemma complex_star_mul_self_nonneg (z : ℂ) : (0 : ℂ) ≤ star z * z := by
  rw [complex_star_mul_self]
  exact_mod_cast sq_nonneg ‖z‖

lemma complex_mul_star_self_re (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
  rw [complex_mul_star_self, Complex.ofReal_re]

end Helpers

section MatrixPurity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma unitary_coe_star_mul (u : Matrix.unitaryGroup ι ℂ) : star u.1 * u.1 = 1 :=
  u.2.1

lemma unitary_coe_mul_star (u : Matrix.unitaryGroup ι ℂ) : u.1 * star u.1 = 1 :=
  u.2.2

/-- Unitary conjugation preserves positive semidefiniteness. -/
lemma posSemidef_conj_unitary {A : Matrix ι ι ℂ} (hA : A.PosSemidef)
    (u : Matrix.unitaryGroup ι ℂ) :
    (u.1 * A * star u.1).PosSemidef := by
  refine ⟨?_, fun x => ?_⟩
  · change (u.1 * A * u.1ᴴ)ᴴ = u.1 * A * u.1ᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hA.1.eq, Matrix.mul_assoc]
  · have hx : dotProduct (star x) ((u.1 * A * star u.1) *ᵥ x) =
        dotProduct (star (star u.1 *ᵥ x)) (A *ᵥ (star u.1 *ᵥ x)) := by
      have hvec : star x ᵥ* u.1 = star (star u.1 *ᵥ x) := by
        rw [Matrix.star_mulVec]
        change star x ᵥ* u.1 = star x ᵥ* (u.1ᴴ)ᴴ
        rw [Matrix.conjTranspose_conjTranspose]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, hvec]
    rw [hx]
    exact hA.2 _

lemma unitary_conj_mul (u : Matrix.unitaryGroup ι ℂ) (A B : Matrix ι ι ℂ) :
    (u.1 * A * star u.1) * (u.1 * B * star u.1) = u.1 * (A * B) * star u.1 := by
  calc
    (u.1 * A * star u.1) * (u.1 * B * star u.1)
        = u.1 * A * (star u.1 * u.1) * (B * star u.1) := by simp only [Matrix.mul_assoc]
    _ = u.1 * (A * B) * star u.1 := by
        rw [unitary_coe_star_mul, Matrix.mul_one]
        simp only [Matrix.mul_assoc]

lemma unitary_conj_one (u : Matrix.unitaryGroup ι ℂ) :
    u.1 * (1 : Matrix ι ι ℂ) * star u.1 = 1 := by
  simp only [Matrix.mul_one]
  exact unitary_coe_mul_star u

lemma trace_conj_unitary (u : Matrix.unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    (u.1 * A * star u.1).trace = A.trace := by
  rw [Matrix.trace_mul_cycle, Matrix.mul_assoc, ← Matrix.mul_assoc,
    unitary_coe_star_mul, Matrix.one_mul]

lemma rank_conj_unitary (u : Matrix.unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    (u.1 * A * star u.1).rank = A.rank := by
  have hu : IsUnit u.1.det := by
    have hdet : (u.1 * star u.1).det = 1 := by rw [unitary_coe_mul_star, Matrix.det_one]
    rw [Matrix.det_mul] at hdet
    exact isUnit_of_mul_eq_one _ _ hdet
  have hus : IsUnit (star u.1).det := by
    have hdet : (star u.1 * u.1).det = 1 := by rw [unitary_coe_star_mul, Matrix.det_one]
    rw [Matrix.det_mul] at hdet
    exact isUnit_of_mul_eq_one _ _ hdet
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hus]
  rw [Matrix.rank_mul_eq_right_of_isUnit_det _ _ hu]

/-- The trace of a Hermitian matrix equals the sum of its real eigenvalues. -/
lemma isHermitian_trace_eq_sum_eigenvalues {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    A.trace = ∑ i, (hA.eigenvalues i : ℂ) := by
  conv_lhs => rw [hA.spectral_theorem]
  calc
    (hA.eigenvectorUnitary.1 *
        Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
        star hA.eigenvectorUnitary.1).trace
        = (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)).trace :=
          trace_conj_unitary hA.eigenvectorUnitary _
    _ = ∑ i, (hA.eigenvalues i : ℂ) := by
          simp [Matrix.trace_diagonal]

/-- The trace of the square of a Hermitian matrix equals the sum of squared eigenvalues. -/
lemma isHermitian_trace_sq_eq_sum_sq_eigenvalues {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (A * A).trace = ∑ i, ((hA.eigenvalues i : ℝ) ^ 2 : ℂ) := by
  conv_lhs => rw [hA.spectral_theorem]
  rw [unitary_conj_mul, trace_conj_unitary, Matrix.diagonal_mul_diagonal]
  simp [Matrix.trace_diagonal, sq]

lemma posSemidef_trace_re_eq_sum_eigenvalues {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    A.trace.re = ∑ i, hA.1.eigenvalues i := by
  rw [isHermitian_trace_eq_sum_eigenvalues hA.1]
  simp

lemma posSemidef_trace_im_eq_zero {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    A.trace.im = 0 := by
  rw [isHermitian_trace_eq_sum_eigenvalues hA.1]
  simp

lemma posSemidef_trace_eq_ofReal_re {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    A.trace = (A.trace.re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [posSemidef_trace_im_eq_zero hA]

lemma posSemidef_trace_re_nonneg {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    0 ≤ A.trace.re := by
  rw [posSemidef_trace_re_eq_sum_eigenvalues hA]
  exact Finset.sum_nonneg fun i _ => hA.eigenvalues_nonneg i

lemma posSemidef_trace_sq_re_eq_sum_sq_eigenvalues {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    (A * A).trace.re = ∑ i, (hA.1.eigenvalues i) ^ 2 := by
  rw [isHermitian_trace_sq_eq_sum_sq_eigenvalues hA.1]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  norm_cast

lemma posSemidef_trace_sq_im_eq_zero {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    (A * A).trace.im = 0 := by
  rw [isHermitian_trace_sq_eq_sum_sq_eigenvalues hA.1]
  rw [Complex.im_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  norm_cast

lemma posSemidef_trace_sq_eq_ofReal_re {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    (A * A).trace = ((A * A).trace.re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [posSemidef_trace_sq_im_eq_zero hA]

lemma posSemidef_trace_sq_re_nonneg {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    0 ≤ (A * A).trace.re := by
  rw [posSemidef_trace_sq_re_eq_sum_sq_eigenvalues hA]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

lemma posSemidef_eq_zero_iff_eigenvalues_zero {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    A = 0 ↔ ∀ i, hA.1.eigenvalues i = 0 := by
  constructor
  · intro h0 i
    have htr : A.trace.re = 0 := by simp [h0]
    rw [posSemidef_trace_re_eq_sum_eigenvalues hA] at htr
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hA.eigenvalues_nonneg j).mp htr i
      (Finset.mem_univ i)
  · intro heig
    rw [hA.1.spectral_theorem]
    have hd : Matrix.diagonal (RCLike.ofReal ∘ hA.1.eigenvalues : ι → ℂ) = 0 := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [heig i]
      · simp [Matrix.diagonal_apply_ne _ hij]
    rw [hd, Matrix.mul_zero, Matrix.zero_mul]

lemma posSemidef_eq_zero_iff_trace_re_eq_zero {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    A = 0 ↔ A.trace.re = 0 := by
  rw [posSemidef_eq_zero_iff_eigenvalues_zero hA, posSemidef_trace_re_eq_sum_eigenvalues hA,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hA.eigenvalues_nonneg i)]
  simp

lemma posSemidef_trace_re_pos_iff {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    0 < A.trace.re ↔ A ≠ 0 := by
  constructor
  · intro hpos h0
    simp [h0] at hpos
  · intro hne
    exact lt_of_le_of_ne (posSemidef_trace_re_nonneg hA)
      (Ne.symm (mt (posSemidef_eq_zero_iff_trace_re_eq_zero hA).mpr hne))

lemma posSemidef_trace_sq_re_pos_iff {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    0 < (A * A).trace.re ↔ A ≠ 0 := by
  constructor
  · intro hpos h0
    simp [h0] at hpos
  · intro hne
    have : ∃ i, hA.1.eigenvalues i ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact hne ((posSemidef_eq_zero_iff_eigenvalues_zero hA).mpr hall)
    rcases this with ⟨i, hi⟩
    rw [posSemidef_trace_sq_re_eq_sum_sq_eigenvalues hA]
    exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩

/-- Pure algebraic lemma: for nonnegative reals `f : ι → ℝ`, `∑ f_i^2 ≤ (∑ f_i)^2`. -/
lemma sum_sq_le_sq_sum_of_nonneg {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    ∑ i, (f i) ^ 2 ≤ (∑ i, f i) ^ 2 := by
  have hdiff : (∑ i, f i) ^ 2 - ∑ i, (f i) ^ 2 =
      ∑ i, ∑ j ∈ Finset.univ.erase i, f i * f j := by
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sq]
    ring
  have hnonneg : 0 ≤ ∑ i, ∑ j ∈ Finset.univ.erase i, f i * f j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hf i) (hf j)
  linarith

/-- Equality `∑ f_i^2 = (∑ f_i)^2` for nonnegative `f` holds iff at most one `f i` is nonzero. -/
lemma sum_sq_eq_sq_sum_iff_subsingleton_support {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    ∑ i, (f i) ^ 2 = (∑ i, f i) ^ 2 ↔
      ∀ i j, f i ≠ 0 → f j ≠ 0 → i = j := by
  have hdiff : (∑ i, f i) ^ 2 - ∑ i, (f i) ^ 2 =
      ∑ i, ∑ j ∈ Finset.univ.erase i, f i * f j := by
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sq]
    ring
  constructor
  · intro heq i j hi hj
    have h0 : ∑ a, ∑ b ∈ Finset.univ.erase a, f a * f b = 0 := by linarith
    by_contra hij
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => mul_nonneg (hf a) (hf b)).mp h0 i (Finset.mem_univ i)
    have hmul := (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
      mul_nonneg (hf i) (hf b)).mp hterm j (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)
    rcases mul_eq_zero.mp hmul with h | h
    · exact hi h
    · exact hj h
  · intro huniq
    have h0 : ∑ a, ∑ b ∈ Finset.univ.erase a, f a * f b = 0 := by
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b hb => ?_
      have hne : b ≠ a := (Finset.mem_erase.mp hb).1
      by_cases ha : f a = 0
      · simp [ha]
      · by_cases hb0 : f b = 0
        · simp [hb0]
        · exact absurd (huniq b a hb0 ha) hne
    linarith

/-- Fundamental purity inequality for positive semidefinite matrices: `Tr(A^2) ≤ Tr(A)^2`. -/
lemma posSemidef_trace_sq_re_le_sq_trace_re {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    (A * A).trace.re ≤ (A.trace.re) ^ 2 := by
  rw [posSemidef_trace_sq_re_eq_sum_sq_eigenvalues hA, posSemidef_trace_re_eq_sum_eigenvalues hA]
  exact sum_sq_le_sq_sum_of_nonneg hA.eigenvalues_nonneg

/-- For a nonzero positive semidefinite matrix, `Tr(A^2) = Tr(A)^2` iff `rank A = 1`. -/
lemma posSemidef_trace_sq_re_eq_sq_trace_re_iff {A : Matrix ι ι ℂ} (hA : A.PosSemidef)
    (hne : A ≠ 0) :
    (A * A).trace.re = (A.trace.re) ^ 2 ↔ A.rank = 1 := by
  rw [posSemidef_trace_sq_re_eq_sum_sq_eigenvalues hA, posSemidef_trace_re_eq_sum_eigenvalues hA,
    sum_sq_eq_sq_sum_iff_subsingleton_support hA.eigenvalues_nonneg,
    hA.1.rank_eq_card_non_zero_eigs]
  have hex : ∃ i, hA.1.eigenvalues i ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hne ((posSemidef_eq_zero_iff_eigenvalues_zero hA).mpr hall)
  constructor
  · intro huniq
    rcases hex with ⟨i₀, hi₀⟩
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨i₀, hi₀⟩, fun ⟨j, hj⟩ => Subtype.ext (huniq j i₀ hj hi₀)⟩
  · intro hcard i j hi hj
    rw [Fintype.card_eq_one_iff] at hcard
    rcases hcard with ⟨x, hx⟩
    have h1 : (⟨i, hi⟩ : {k // hA.1.eigenvalues k ≠ 0}) = x := hx _
    have h2 : (⟨j, hj⟩ : {k // hA.1.eigenvalues k ≠ 0}) = x := hx _
    exact congrArg Subtype.val (h1.trans h2.symm)

end MatrixPurity

section OuterProj

/-- Outer product matrix `v v^*`. -/
def outerProj {ι : Type*} (v : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => v i * star (v j)

lemma outerProj_apply {ι : Type*} (v : ι → ℂ) (i j : ι) :
    outerProj v i j = v i * star (v j) := rfl

lemma outerProj_isHermitian {ι : Type*} (v : ι → ℂ) : (outerProj v).IsHermitian := by
  ext i j
  simp [outerProj, mul_comm]

lemma outerProj_eq_zero_iff {ι : Type*} (v : ι → ℂ) : outerProj v = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext i
    have hi : v i * star (v i) = 0 := by
      have := congrFun (congrFun h i) i
      simpa [outerProj_apply] using this
    rcases mul_eq_zero.mp hi with h1 | h2
    · exact h1
    · exact star_eq_zero.mp h2
  · rintro rfl
    ext i j
    simp [outerProj_apply]

lemma outerProj_smul {ι : Type*} (c : ℂ) (v : ι → ℂ) :
    outerProj (c • v) = ((‖c‖ ^ 2 : ℝ) : ℂ) • outerProj v := by
  ext i j
  simp only [outerProj_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, star_mul]
  calc
    c * v i * (star (v j) * star c) = (c * star c) * (v i * star (v j)) := by ring
    _ = ((‖c‖ ^ 2 : ℝ) : ℂ) * (v i * star (v j)) := by rw [complex_mul_star_self]

lemma outerProj_eq_outerProj_iff {ι : Type*} {v w : ι → ℂ} (hv : v ≠ 0) :
    outerProj v = outerProj w ↔ ∃ θ : ℂ, ‖θ‖ = 1 ∧ w = θ • v := by
  constructor
  · intro heq
    have hvi : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
    rcases hvi with ⟨i₀, hi₀⟩
    have hdiag : v i₀ * star (v i₀) = w i₀ * star (w i₀) := by
      have := congrFun (congrFun heq i₀) i₀
      simpa [outerProj_apply] using this
    have hwi₀ : w i₀ ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hdiag
      rcases mul_eq_zero.mp hdiag with h | h
      · exact hi₀ h
      · exact hi₀ (star_eq_zero.mp h)
    refine ⟨w i₀ / v i₀, ?_, ?_⟩
    · have hnorm : ‖v i₀‖ ^ 2 = ‖w i₀‖ ^ 2 := by
        rw [← complex_mul_star_self_re, ← complex_mul_star_self_re, hdiag]
      have hnorm_eq : ‖w i₀‖ = ‖v i₀‖ := by
        nlinarith [norm_nonneg (v i₀), norm_nonneg (w i₀)]
      rw [norm_div, hnorm_eq, div_self (norm_ne_zero_iff.mpr hi₀)]
    · funext j
      have hji : v j * star (v i₀) = w j * star (w i₀) := by
        have := congrFun (congrFun heq j) i₀
        simpa [outerProj_apply] using this
      simp only [Pi.smul_apply, smul_eq_mul]
      have hstar_ne : star (w i₀) ≠ 0 := star_ne_zero.mpr hwi₀
      apply mul_right_cancel₀ hstar_ne
      calc
        w j * star (w i₀) = v j * star (v i₀) := hji.symm
        _ = (v i₀ * star (v i₀)) / v i₀ * v j := by field_simp [hi₀]; ring
        _ = (w i₀ * star (w i₀)) / v i₀ * v j := by rw [hdiag]
        _ = (w i₀ / v i₀ * v j) * star (w i₀) := by ring
  · rintro ⟨θ, hθ, rfl⟩
    rw [outerProj_smul, hθ]
    simp

section OuterProjFintype

variable {ι : Type*} [Fintype ι]

lemma outerProj_posSemidef (v : ι → ℂ) : (outerProj v).PosSemidef := by
  refine ⟨outerProj_isHermitian v, fun x => ?_⟩
  have h : dotProduct (star x) (outerProj v *ᵥ x) =
      star (∑ i, star (v i) * x i) * (∑ i, star (v i) * x i) := by
    simp only [dotProduct, Matrix.mulVec, outerProj_apply, star_sum, star_mul', star_star,
      Pi.star_apply]
    symm
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h]
  exact complex_star_mul_self_nonneg _

lemma trace_outerProj (v : ι → ℂ) :
    (outerProj v).trace = ∑ i, ((‖v i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, outerProj_apply]
  refine Finset.sum_congr rfl fun i _ => complex_mul_star_self (v i)

lemma trace_re_outerProj (v : ι → ℂ) :
    (outerProj v).trace.re = ∑ i, ‖v i‖ ^ 2 := by
  rw [trace_outerProj, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => by rw [Complex.ofReal_re]

lemma outerProj_mul_outerProj (v : ι → ℂ) :
    outerProj v * outerProj v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) • outerProj v := by
  ext i j
  simp only [Matrix.mul_apply, outerProj_apply, Matrix.smul_apply, smul_eq_mul]
  have hsum : ∑ k, v i * star (v k) * (v k * star (v j)) =
      (∑ k, star (v k) * v k) * (v i * star (v j)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hsum]
  congr 1
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ => complex_star_mul_self (v k)

end OuterProjFintype

section OuterProjDecidable

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma rank_outerProj_of_ne_zero {v : ι → ℂ} (hv : v ≠ 0) : (outerProj v).rank = 1 := by
  have hpos := outerProj_posSemidef v
  have hne : outerProj v ≠ 0 := mt (outerProj_eq_zero_iff v).mp hv
  rw [← posSemidef_trace_sq_re_eq_sq_trace_re_iff hpos hne, outerProj_mul_outerProj]
  simp only [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, trace_re_outerProj, sq]

lemma outerProj_conj_unitary (u : Matrix.unitaryGroup ι ℂ) (v : ι → ℂ) :
    u.1 * outerProj v * star u.1 = outerProj (u.1 *ᵥ v) := by
  ext i j
  simp only [Matrix.mul_apply, outerProj_apply, Matrix.mulVec, dotProduct, star_sum, star_mul]
  calc
    ∑ x, (∑ y, u.1 i y * (v y * star (v x))) * (star u.1) x j
        = ∑ y, ∑ x, u.1 i y * v y * (star (u.1 j x) * star (v x)) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
          have hstar : (star u.1) x j = star (u.1 j x) := rfl
          rw [hstar]
          ring
    _ = (∑ y, u.1 i y * v y) * ∑ x, star (v x) * star (u.1 j x) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring

/-- A positive semidefinite matrix of rank 1 is a positive real scalar multiple of a unit outer
product `v v^*`. -/
lemma posSemidef_rank_one_exists_unit_vec {A : Matrix ι ι ℂ} (hA : A.PosSemidef)
    (hrank : A.rank = 1) :
    ∃ (c : ℝ) (v : ι → ℂ), 0 < c ∧ (∑ i, ‖v i‖ ^ 2 = 1) ∧ A = (c : ℂ) • outerProj v := by
  rw [hA.1.rank_eq_card_non_zero_eigs, Fintype.card_eq_one_iff] at hrank
  rcases hrank with ⟨⟨i₀, hi₀⟩, huniq⟩
  have hc : 0 < hA.1.eigenvalues i₀ :=
    lt_of_le_of_ne (hA.eigenvalues_nonneg i₀) (Ne.symm hi₀)
  let u := hA.1.eigenvectorUnitary
  let v : ι → ℂ := fun j => u.1 j i₀
  refine ⟨hA.1.eigenvalues i₀, v, hc, ?_, ?_⟩
  · have hcol : (star u.1 * u.1) i₀ i₀ = 1 := by rw [unitary_coe_star_mul]; simp
    rw [Matrix.mul_apply] at hcol
    have hre := congrArg Complex.re hcol
    simp only [Complex.one_re, Complex.re_sum] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hs : (star u.1) i₀ j = star (u.1 j i₀) := rfl
    rw [hs, mul_comm, complex_mul_star_self_re]
  · conv_lhs => rw [hA.1.spectral_theorem]
    ext a b
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.smul_apply, outerProj_apply,
      smul_eq_mul, Function.comp_apply]
    have hdiag_mul : ∀ x, ∑ y, u.1 a y * (if y = x then (hA.1.eigenvalues y : ℂ) else 0) =
        u.1 a x * (hA.1.eigenvalues x : ℂ) := fun x => by
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ x) h
    have hstep : ∑ x, (∑ y, u.1 a y * (if y = x then (hA.1.eigenvalues y : ℂ) else 0)) *
        (star u.1) x b = ∑ x, u.1 a x * (hA.1.eigenvalues x : ℂ) * (star u.1) x b :=
      Finset.sum_congr rfl fun x _ => by rw [hdiag_mul x]
    change ∑ x, (∑ y, u.1 a y * (if y = x then (hA.1.eigenvalues y : ℂ) else 0)) *
        (star u.1) x b = _
    rw [hstep, Finset.sum_eq_single i₀]
    · have hs : (star u.1) i₀ b = star (u.1 b i₀) := rfl
      rw [hs]; simp [v]; ring
    · intro x _ hx
      have hx0 : hA.1.eigenvalues x = 0 := by
        by_contra hne
        exact hx (congrArg Subtype.val (huniq ⟨x, hne⟩))
      simp only [hx0, Complex.ofReal_zero, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ i₀) h

end OuterProjDecidable

end OuterProj

end QuantumJohnson
