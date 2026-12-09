import QuantumJohnson.TraceBound
import QuantumJohnson.StandardComplement
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open scoped Matrix BigOperators ComplexOrder

namespace QuantumJohnson

/-!
# §7.2. Finite-Subfield Lines at Strength Two (Lemma 8 + Theorem 9)

Formalizes the paper's main new result (§7.2, lines 218–249):
- `AGL1 E`: the 1-dimensional affine group `{ x ↦ a x + b | a ∈ Eˣ, b ∈ E }` on a finite field `E`,
  sharply 2-transitive of order `q (q - 1)`.
- `subfieldLines F`: affine lines `a F + b` over a proper subfield `F ⊆ E` with `|F| = r`,
  `|E| = q = r^e`, `e ≥ 2`.
- **Lemma 8** (`lemma8_subfield_lines`):
  1. `subfieldLines F` is a Steiner `2-(q, r, 1)` system.
  2. It is a single `AGL1 E`-orbit of size `q(q - 1) / [r(r - 1)]`.
  3. The set stabilizer of the base line `F` in `AGL1 E` is `AGL1(F)`, of order `r(r - 1)`.
  4. Its action on `E \ F` is free, with `c = (q - r) / [r(r - 1)] = (r^(e - 1) - 1) / (r - 1)`
     regular orbits.
- **Theorem 9** (`theorem9_subfield_lines`):
  In the standard complement quantum Johnson space on `E` with `k = r` (`d = q - r - 1`):
  1. Full-space strength-2 minimum is `(q - r - 1) * q(q - 1) / [r(r - 1)]`, attained by an
     `AGL1 E`-invariant rank-one family supported on `subfieldLines F`.
  2. Central strength-2 minimum is `d` times this value, attained on `subfieldLines F`.
- Companion existence & uniqueness theorem (`exists_unique_subfield_of_galoisField`):
  for every prime `p`, `m ≥ 1`, `e ≥ 2`, `E = GaloisField p (m * e)` has cardinality `(p^m)^e`
  and contains a unique subfield of cardinality `p^m`.
-/

section AffineGroup

variable (E : Type*) [Field E] [Fintype E] [DecidableEq E]

/-- Affine permutation `x ↦ a * x + b` on a field `E` for `a ∈ Eˣ, b ∈ E`. -/
def agl1Elem (a : Eˣ) (b : E) : Equiv.Perm E where
  toFun x := (a : E) * x + b
  invFun y := (a⁻¹ : Eˣ) * (y - b)
  left_inv x := by simp [← mul_assoc]
  right_inv y := by simp [← mul_assoc]

omit [Fintype E] [DecidableEq E] in
@[simp]
lemma agl1Elem_apply (a : Eˣ) (b x : E) : agl1Elem E a b x = (a : E) * x + b := rfl

omit [Fintype E] [DecidableEq E] in
lemma agl1Elem_one : agl1Elem E 1 0 = 1 := by
  ext x; simp

omit [Fintype E] [DecidableEq E] in
lemma agl1Elem_mul (a₁ a₂ : Eˣ) (b₁ b₂ : E) :
    agl1Elem E a₁ b₁ * agl1Elem E a₂ b₂ = agl1Elem E (a₁ * a₂) ((a₁ : E) * b₂ + b₁) := by
  ext x
  change (a₁ : E) * ((a₂ : E) * x + b₂) + b₁ = ((a₁ * a₂ : Eˣ) : E) * x + ((a₁ : E) * b₂ + b₁)
  simp [Units.val_mul]
  ring

omit [Fintype E] [DecidableEq E] in
lemma agl1Elem_inv (a : Eˣ) (b : E) :
    (agl1Elem E a b)⁻¹ = agl1Elem E a⁻¹ (-((a⁻¹ : Eˣ) : E) * b) := by
  ext y
  change ((a⁻¹ : Eˣ) : E) * (y - b) = ((a⁻¹ : Eˣ) : E) * y + (-((a⁻¹ : Eˣ) : E) * b)
  ring

omit [Fintype E] [DecidableEq E] in
lemma agl1Elem_injective {a₁ a₂ : Eˣ} {b₁ b₂ : E}
    (h : agl1Elem E a₁ b₁ = agl1Elem E a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have h0 : b₁ = b₂ := by
    have := Equiv.congr_fun h 0
    simpa using this
  have h1 : (a₁ : E) = (a₂ : E) := by
    have h' : (a₁ : E) + b₂ = (a₂ : E) + b₂ := by
      have := Equiv.congr_fun h 1
      simpa [h0] using this
    exact add_right_cancel h'
  exact ⟨Units.ext h1, h0⟩

/-- The 1-dimensional affine group `AGL(1, E) ≤ Perm E`. -/
def AGL1 : Subgroup (Equiv.Perm E) where
  carrier := { g | ∃ (a : Eˣ) (b : E), g = agl1Elem E a b }
  mul_mem' := by
    rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    exact ⟨a₁ * a₂, (a₁ : E) * b₂ + b₁, agl1Elem_mul E a₁ a₂ b₁ b₂⟩
  one_mem' := ⟨1, 0, (agl1Elem_one E).symm⟩
  inv_mem' := by
    rintro _ ⟨a, b, rfl⟩
    exact ⟨a⁻¹, -((a⁻¹ : Eˣ) : E) * b, agl1Elem_inv E a b⟩

lemma card_AGL1 [Fintype (AGL1 E)] : Fintype.card (AGL1 E) = Fintype.card E * (Fintype.card E - 1) := by
  let e : Eˣ × E ≃ AGL1 E :=
    { toFun := fun p => ⟨agl1Elem E p.1 p.2, p.1, p.2, rfl⟩
      invFun := fun g =>
        let a := Units.mk0 (g.1 1 - g.1 0) (by
          rcases g.2 with ⟨a, b, hg⟩
          rw [hg]; simp [a.ne_zero])
        (a, g.1 0)
      left_inv := fun ⟨a, b⟩ => by
        apply Prod.ext
        · apply Units.ext; simp
        · simp
      right_inv := fun ⟨g, a, b, hg⟩ => by
        subst hg
        apply Subtype.ext
        ext x
        simp }
  rw [← Fintype.card_congr e, Fintype.card_prod, Fintype.card_units, mul_comm]

omit [Fintype E] [DecidableEq E] in
/-- `AGL(1, E)` is (sharply) 2-transitive on `E`. -/
lemma isPointTransitive_AGL1_two : IsPointTransitive E (AGL1 E) 2 := by
  intro f₁ f₂
  have h1 : f₁ 1 - f₁ 0 ≠ 0 := sub_ne_zero.mpr (fun h => by
    have := f₁.injective h; exact absurd this (by decide))
  have h2 : f₂ 1 - f₂ 0 ≠ 0 := sub_ne_zero.mpr (fun h => by
    have := f₂.injective h; exact absurd this (by decide))
  let a : Eˣ := Units.mk0 ((f₂ 1 - f₂ 0) / (f₁ 1 - f₁ 0)) (div_ne_zero h2 h1)
  let b : E := f₂ 0 - (a : E) * f₁ 0
  refine ⟨agl1Elem E a b, ⟨a, b, rfl⟩, fun i => ?_⟩
  fin_cases i
  · change (a : E) * f₁ 0 + (f₂ 0 - (a : E) * f₁ 0) = f₂ 0
    ring
  · change (a : E) * f₁ 1 + (f₂ 0 - (a : E) * f₁ 0) = f₂ 1
    have ha : (a : E) = (f₂ 1 - f₂ 0) / (f₁ 1 - f₁ 0) := rfl
    rw [ha]
    field_simp [h1]
    ring

end AffineGroup

section UnitaryCharacters

/-- Any finite cyclic group of order `n ≥ 2` admits a nontrivial 1D unitary character `G →* ℂ`. -/
lemma exists_nontrivial_unitary_char_of_cyclic {G : Type*} [Group G] [Fintype G]
    [IsCyclic G] (hcard : 2 ≤ Fintype.card G) :
    ∃ χ : G →* ℂ, (∀ g : G, ‖χ g‖ = 1) ∧ ∃ g₀ : G, χ g₀ ≠ 1 := by
  classical
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := G)
  have hord : orderOf u = Fintype.card G := by
    rw [← Nat.card_eq_fintype_card]
    exact orderOf_eq_card_of_forall_mem_zpowers hu
  have hord_pos : 0 < orderOf u := by omega
  have hpow : ∀ g : G, ∃ k : ℕ, u ^ k = g := fun g => by
    have hmem : g ∈ Subgroup.zpowers u := hu g
    rw [Subgroup.mem_zpowers_iff] at hmem
    rcases hmem with ⟨m, rfl⟩
    refine ⟨(m % (orderOf u : ℤ)).toNat, ?_⟩
    have hmod_nonneg : 0 ≤ m % (orderOf u : ℤ) := Int.emod_nonneg m (by omega)
    have hcast : ((m % (orderOf u : ℤ)).toNat : ℤ) = m % (orderOf u : ℤ) :=
      Int.toNat_of_nonneg hmod_nonneg
    rw [← zpow_natCast, hcast]
    have hdiv : (orderOf u : ℤ) ∣ m - m % (orderOf u : ℤ) := by
      have := Int.emod_add_ediv m (orderOf u : ℤ)
      refine ⟨m / (orderOf u : ℤ), by linarith⟩
    rcases hdiv with ⟨q, hq⟩
    have hm : m = m % (orderOf u : ℤ) + (orderOf u : ℤ) * q := by linarith
    conv_rhs => rw [hm]
    rw [zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, mul_one]
  let θ : ℕ → ℂ := fun k =>
    Complex.exp ((2 * Real.pi * (k : ℝ) / (orderOf u : ℝ) : ℝ) * Complex.I)
  have hθ_add : ∀ k₁ k₂ : ℕ, θ (k₁ + k₂) = θ k₁ * θ k₂ := fun k₁ k₂ => by
    dsimp [θ]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hθ_eq : ∀ {k₁ k₂ : ℕ}, u ^ k₁ = u ^ k₂ → θ k₁ = θ k₂ := by
    intro k₁ k₂ h12
    have hdvd : (orderOf u : ℤ) ∣ ((k₁ : ℤ) - (k₂ : ℤ)) := by
      rw [← zpow_natCast, ← zpow_natCast] at h12
      have h1 : u ^ ((k₁ : ℤ) - (k₂ : ℤ)) = 1 := by
        rw [zpow_sub, h12, mul_inv_cancel]
      exact orderOf_dvd_iff_zpow_eq_one.mpr h1
    rcases hdvd with ⟨q, hq⟩
    dsimp [θ]
    have hdiff : ((2 * Real.pi * (k₁ : ℝ) / (orderOf u : ℝ) : ℝ) * Complex.I) =
        ((2 * Real.pi * (k₂ : ℝ) / (orderOf u : ℝ) : ℝ) * Complex.I) +
        (q : ℂ) * (2 * Real.pi * Complex.I) := by
      have hqR : (k₁ : ℝ) - (k₂ : ℝ) = (orderOf u : ℝ) * (q : ℝ) := by exact_mod_cast hq
      have hordR : (orderOf u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hord_pos)
      have hreal : 2 * Real.pi * (k₁ : ℝ) / (orderOf u : ℝ) =
          2 * Real.pi * (k₂ : ℝ) / (orderOf u : ℝ) + (q : ℝ) * (2 * Real.pi) := by
        field_simp [hordR]
        linear_combination (2 * Real.pi) * hqR
      calc
        ((2 * Real.pi * (k₁ : ℝ) / (orderOf u : ℝ) : ℝ) * Complex.I)
            = ((2 * Real.pi * (k₂ : ℝ) / (orderOf u : ℝ) + (q : ℝ) * (2 * Real.pi) : ℝ) * Complex.I) := by
              rw [hreal]
        _ = ((2 * Real.pi * (k₂ : ℝ) / (orderOf u : ℝ) : ℝ) * Complex.I) +
              (q : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  let χ : G →* ℂ :=
    { toFun := fun g => θ (Classical.choose (hpow g))
      map_one' := by
        have h0 : u ^ (Classical.choose (hpow 1)) = u ^ 0 := by
          rw [Classical.choose_spec (hpow 1), pow_zero]
        rw [hθ_eq h0]
        simp [θ]
      map_mul' := fun g₁ g₂ => by
        have hm : u ^ (Classical.choose (hpow (g₁ * g₂))) =
            u ^ (Classical.choose (hpow g₁) + Classical.choose (hpow g₂)) := by
          rw [Classical.choose_spec (hpow (g₁ * g₂)), pow_add,
            Classical.choose_spec (hpow g₁), Classical.choose_spec (hpow g₂)]
        rw [hθ_eq hm, hθ_add] }
  refine ⟨χ, fun g => ?_, u, ?_⟩
  · dsimp [χ, θ]
    exact Complex.norm_exp_ofReal_mul_I _
  · have hu1 : u ^ (Classical.choose (hpow u)) = u ^ 1 := by
      rw [Classical.choose_spec (hpow u), pow_one]
    change θ (Classical.choose (hpow u)) ≠ 1
    rw [hθ_eq hu1]
    dsimp [θ]
    intro hexp
    rw [Nat.cast_one, mul_one, Complex.exp_eq_one_iff] at hexp
    rcases hexp with ⟨m, hm⟩
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    have hordC : (orderOf u : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hord_pos)
    have hmul : (1 : ℂ) = (m : ℂ) * (orderOf u : ℂ) := by
      have h1 : ((2 * Real.pi / (orderOf u : ℝ) : ℝ) : ℂ) = (m : ℂ) * (2 * Real.pi) := by
        apply mul_right_cancel₀ hI
        calc
          ((2 * Real.pi / (orderOf u : ℝ) : ℝ) : ℂ) * Complex.I = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
          _ = (m : ℂ) * (2 * Real.pi) * Complex.I := by ring
      have h2 : (2 * Real.pi : ℂ) / (orderOf u : ℂ) = (m : ℂ) * (2 * Real.pi : ℂ) := by
        simpa using h1
      have h3 : (2 * Real.pi : ℂ) = (m : ℂ) * (2 * Real.pi : ℂ) * (orderOf u : ℂ) :=
        (div_eq_iff hordC).mp h2
      apply mul_right_cancel₀ (mul_ne_zero (two_ne_zero (α := ℂ)) hpi)
      linear_combination h3
    have hmulZ : (1 : ℤ) = m * (orderOf u : ℤ) := by exact_mod_cast hmul
    have hdvd1 : (orderOf u : ℤ) ∣ 1 := ⟨m, by linarith⟩
    have hle1 : orderOf u ≤ 1 := by
      have := Int.le_of_dvd (by decide : (0 : ℤ) < 1) hdvd1
      omega
    omega

/-- Any group of order 2 admits a nontrivial 1D unitary character `G →* ℂ`. -/
lemma exists_nontrivial_unitary_char_of_card_two {G : Type*} [Group G] [Fintype G]
    (hcard : Fintype.card G = 2) :
    ∃ χ : G →* ℂ, (∀ g : G, ‖χ g‖ = 1) ∧ ∃ g₀ : G, χ g₀ ≠ 1 := by
  classical
  have hex : ∃ g₀ : G, g₀ ≠ 1 := by
    by_contra hall
    push_neg at hall
    have hle : Fintype.card G ≤ 1 := Fintype.card_le_one_iff.mpr fun a b => by rw [hall a, hall b]
    omega
  obtain ⟨g₀, hg₀⟩ := hex
  have hall : ∀ g : G, g = 1 ∨ g = g₀ := by
    intro g
    by_cases h1 : g = 1
    · exact Or.inl h1
    · right
      by_contra h2
      have h3 : ({1, g₀, g} : Finset G).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm h2)]
        simp [Ne.symm hg₀, Ne.symm h1]
      have hle : ({1, g₀, g} : Finset G).card ≤ Fintype.card G := Finset.card_le_univ _
      omega
  have hsq : g₀ * g₀ = 1 := by
    rcases hall (g₀ * g₀) with h | h
    · exact h
    · exfalso
      have := mul_left_cancel (h.trans (mul_one g₀).symm)
      exact hg₀ this
  let χ : G →* ℂ :=
    { toFun := fun g => if g = 1 then 1 else -1
      map_one' := by simp
      map_mul' := fun a b => by
        rcases hall a with rfl | rfl <;> rcases hall b with rfl | rfl
        · simp
        · simp [hg₀]
        · simp [hg₀]
        · simp [hg₀, hsq] }
  refine ⟨χ, fun g => ?_, g₀, ?_⟩
  · dsimp [χ]; split_ifs <;> simp
  · dsimp [χ]; rw [if_neg hg₀]; norm_num

/-- Sum of a nontrivial homomorphism `χ : G →* ℂ` over a finite group `G` vanishes. -/
lemma sum_nontrivial_char_eq_zero {G : Type*} [Group G] [Fintype G]
    (χ : G →* ℂ) {g₀ : G} (hg₀ : χ g₀ ≠ 1) :
    ∑ g : G, χ g = 0 := by
  have hshift : χ g₀ * ∑ g : G, χ g = ∑ g : G, χ g := by
    rw [Finset.mul_sum]
    simp_rw [← map_mul]
    exact Fintype.sum_equiv (Equiv.mulLeft g₀) _ _ fun _ => rfl
  have hsub : (χ g₀ - 1) * ∑ g : G, χ g = 0 := by linear_combination hshift
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hg₀)

end UnitaryCharacters

section SubfieldLines

variable {E : Type*} [Field E] [Fintype E] [DecidableEq E]
variable (F : Subfield E) [DecidablePred (· ∈ F)]

omit [DecidableEq E] in
lemma two_le_card_subfield : 2 ≤ Fintype.card F := by
  have h01 : (0 : F) ≠ (1 : F) := zero_ne_one
  exact Fintype.one_lt_card_iff.mpr ⟨0, 1, h01⟩

omit [DecidableEq E] in
lemma card_subfield_add_two_le {e : ℕ} (he : 2 ≤ e)
    (hq : Fintype.card E = (Fintype.card F) ^ e) :
    Fintype.card F + 2 ≤ Fintype.card E := by
  have hr : 2 ≤ Fintype.card F := two_le_card_subfield F
  have hpow : (Fintype.card F) ^ 2 ≤ (Fintype.card F) ^ e :=
    Nat.pow_le_pow_right (by omega) he
  have hsq : Fintype.card F + 2 ≤ (Fintype.card F) ^ 2 := by nlinarith
  omega

/-- The base affine line `B₀ = F ⊆ E` as a block of size `r = |F|`. -/
def baseLine : Block E (Fintype.card F) :=
  ⟨(Finset.univ : Finset F).map ⟨Subtype.val, Subtype.val_injective⟩, by simp⟩

omit [DecidableEq E] in
@[simp]
lemma mem_baseLine (x : E) : x ∈ (baseLine F).1 ↔ x ∈ F := by
  simp [baseLine]

/-- The family of affine `F`-lines in `E`: `{ a F + b | a ∈ Eˣ, b ∈ E }`. -/
noncomputable def subfieldLines : Finset (Block E (Fintype.card F)) := by
  classical
  exact Finset.univ.filter (fun B => ∃ g ∈ AGL1 E, g • baseLine F = B)

lemma mem_subfieldLines {B : Block E (Fintype.card F)} :
    B ∈ subfieldLines F ↔ ∃ g ∈ AGL1 E, g • baseLine F = B := by
  classical
  simp [subfieldLines]

/-- Set stabilizer of `baseLine F` in `AGL1 E`. -/
def lineStab : Subgroup (AGL1 E) :=
  MulAction.stabilizer (AGL1 E) (baseLine F)

omit [DecidableEq E] in
/-- Exact characterization of `lineStab F`: it is `AGL(1, F)`. -/
lemma mem_lineStab_iff (g : AGL1 E) :
    g ∈ lineStab F ↔ ∃ (a : Fˣ) (b : F), g.1 = agl1Elem E (Units.map F.subtype.toMonoidHom a) b.1 := by
  change g.1 • baseLine F = baseLine F ↔ _
  rcases g.2 with ⟨a, b, hg⟩
  constructor
  · intro hstab
    have hmem : ∀ u : E, u ∈ F → (a : E) * u + b ∈ F := by
      intro u hu
      have h1 : g.1 u ∈ (g.1 • baseLine F).1 := by
        rw [perm_smul_block_val, Finset.mem_map]
        exact ⟨u, (mem_baseLine F u).mpr hu, rfl⟩
      rw [hstab, mem_baseLine] at h1
      simpa [hg] using h1
    have hb : b ∈ F := by simpa using hmem 0 F.zero_mem
    have ha : (a : E) ∈ F := by
      have hab := hmem 1 F.one_mem
      have : (a : E) = ((a : E) * 1 + b) - b := by ring
      rw [this]
      exact F.sub_mem hab hb
    have ha_ne : (⟨(a : E), ha⟩ : F) ≠ 0 := by
      intro h0
      exact a.ne_zero (congrArg Subtype.val h0)
    refine ⟨Units.mk0 ⟨(a : E), ha⟩ ha_ne, ⟨b, hb⟩, ?_⟩
    rw [hg]
    ext x
    simp
  · rintro ⟨a, b, hEq⟩
    apply Subtype.ext
    ext x
    rw [mem_perm_smul_block, mem_baseLine, mem_baseLine, hEq]
    constructor
    · intro hx
      have hx' : ((a : F) : E) * ((agl1Elem E (Units.map F.subtype.toMonoidHom a) b.1)⁻¹ x) + b.1 = x :=
        (agl1Elem E (Units.map F.subtype.toMonoidHom a) b.1).apply_symm_apply x
      rw [← hx']
      exact F.add_mem (F.mul_mem a.1.2 hx) b.2
    · intro hx
      change (((Units.map F.subtype.toMonoidHom a)⁻¹ : Eˣ) : E) * (x - b.1) ∈ F
      have ha_inv : (((Units.map F.subtype.toMonoidHom a)⁻¹ : Eˣ) : E) = ((a⁻¹ : Fˣ) : F).1 := by
        simp [← map_inv]
      rw [ha_inv]
      exact F.mul_mem (a⁻¹ : Fˣ).1.2 (F.sub_mem hx b.2)

/-- Extract the unique `(a, b) ∈ Fˣ × F` representing `g ∈ lineStab F`. -/
private noncomputable def lineStabUnpack (g : lineStab F) : Fˣ × F :=
  let h := (mem_lineStab_iff F g.1).mp g.2
  (Classical.choose h, Classical.choose (Classical.choose_spec h))

omit [DecidableEq E] in
private lemma lineStabUnpack_spec (g : lineStab F) :
    g.1.1 = agl1Elem E (Units.map F.subtype.toMonoidHom (lineStabUnpack F g).1) (lineStabUnpack F g).2.1 :=
  Classical.choose_spec (Classical.choose_spec ((mem_lineStab_iff F g.1).mp g.2))

lemma card_lineStab [Fintype (lineStab F)] :
    Fintype.card (lineStab F) = Fintype.card F * (Fintype.card F - 1) := by
  let e : Fˣ × F ≃ lineStab F :=
    { toFun := fun p =>
        ⟨⟨agl1Elem E (Units.map F.subtype.toMonoidHom p.1) p.2.1,
          Units.map F.subtype.toMonoidHom p.1, p.2.1, rfl⟩,
          (mem_lineStab_iff F _).mpr ⟨p.1, p.2, rfl⟩⟩
      invFun := lineStabUnpack F
      left_inv := fun ⟨a, b⟩ => by
        have hspec := lineStabUnpack_spec F
          ⟨⟨agl1Elem E (Units.map F.subtype.toMonoidHom a) b.1,
            Units.map F.subtype.toMonoidHom a, b.1, rfl⟩,
            (mem_lineStab_iff F _).mpr ⟨a, b, rfl⟩⟩
        have hinj := agl1Elem_injective E hspec
        apply Prod.ext
        · apply Units.ext; apply Subtype.ext
          exact (congrArg Units.val hinj.1).symm
        · exact Subtype.ext hinj.2.symm
      right_inv := fun g => by
        apply Subtype.ext; apply Subtype.ext
        exact (lineStabUnpack_spec F g).symm }
  rw [← Fintype.card_congr e, Fintype.card_prod, Fintype.card_units, mul_comm]

/-- Multiplier homomorphism `lineStab F →* Fˣ` sending `x ↦ a x + b` to `a`. -/
noncomputable def lineStabMult : lineStab F →* Fˣ where
  toFun g := (lineStabUnpack F g).1
  map_one' := by
    have hspec := lineStabUnpack_spec F 1
    have h1 : (1 : Equiv.Perm E) = agl1Elem E 1 0 := (agl1Elem_one E).symm
    have heq : agl1Elem E 1 0 =
        agl1Elem E (Units.map F.subtype.toMonoidHom (lineStabUnpack F 1).1) (lineStabUnpack F 1).2.1 :=
      h1.symm.trans hspec
    have hinj := (agl1Elem_injective E heq).1
    apply Units.ext; apply Subtype.ext
    exact (congrArg Units.val hinj).symm
  map_mul' g₁ g₂ := by
    have hs₁₂ := lineStabUnpack_spec F (g₁ * g₂)
    have hs₁ := lineStabUnpack_spec F g₁
    have hs₂ := lineStabUnpack_spec F g₂
    have hmul : (g₁ * g₂).1.1 =
        agl1Elem E
          (Units.map F.subtype.toMonoidHom ((lineStabUnpack F g₁).1 * (lineStabUnpack F g₂).1))
          ((((lineStabUnpack F g₁).1 : F) : E) * (lineStabUnpack F g₂).2.1 +
            (lineStabUnpack F g₁).2.1) := by
      change g₁.1.1 * g₂.1.1 = _
      rw [hs₁, hs₂, agl1Elem_mul, map_mul]
      rfl
    have hinj := (agl1Elem_injective E (hs₁₂.symm.trans hmul)).1
    apply Units.ext; apply Subtype.ext
    exact congrArg Units.val hinj

omit [DecidableEq E] in
lemma lineStabMult_surjective : Function.Surjective (lineStabMult F) := by
  intro a
  let g : lineStab F :=
    ⟨⟨agl1Elem E (Units.map F.subtype.toMonoidHom a) 0,
      Units.map F.subtype.toMonoidHom a, 0, rfl⟩,
      (mem_lineStab_iff F _).mpr ⟨a, 0, rfl⟩⟩
  refine ⟨g, ?_⟩
  have hspec := lineStabUnpack_spec F g
  have hinj := (agl1Elem_injective E hspec).1
  apply Units.ext; apply Subtype.ext
  exact (congrArg Units.val hinj).symm

/-- Existence of a nontrivial 1D unitary character on `lineStab F = AGL(1, F)` (paper line 241). -/
lemma exists_nontrivial_char_lineStab :
    ∃ lam : lineStab F →* ℂ, (∀ g : lineStab F, ‖lam g‖ = 1) ∧ ∃ g₀ : lineStab F, lam g₀ ≠ 1 := by
  classical
  have hr : 2 ≤ Fintype.card F := two_le_card_subfield F
  by_cases hr2 : Fintype.card F = 2
  · apply exists_nontrivial_unitary_char_of_card_two
    rw [card_lineStab, hr2]
  · have hFunits : 2 ≤ Fintype.card Fˣ := by
      rw [Fintype.card_units]; omega
    obtain ⟨χ, hχnorm, u, hu⟩ := exists_nontrivial_unitary_char_of_cyclic (G := Fˣ) hFunits
    obtain ⟨g₀, hg₀⟩ := lineStabMult_surjective F u
    refine ⟨χ.comp (lineStabMult F), fun g => hχnorm _, g₀, ?_⟩
    simpa [hg₀] using hu

/-- **Lemma 8 (part 1)**: The affine subfield lines form a Steiner `2-(q, r, 1)` system. -/
lemma steiner_subfieldLines : SteinerSystem E 2 (Fintype.card F) (subfieldLines F) := by
  intro C
  obtain ⟨x, y, hxy, hCeq⟩ := Finset.card_eq_two.mp C.2
  have hyx : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  let a₀ : Eˣ := Units.mk0 (y - x) hyx
  let B₀ : Block E (Fintype.card F) := agl1Elem E a₀ x • baseLine F
  have hB₀_mem : B₀ ∈ subfieldLines F :=
    (mem_subfieldLines F).mpr ⟨agl1Elem E a₀ x, ⟨a₀, x, rfl⟩, rfl⟩
  have hB₀_sub : C.1 ⊆ B₀.1 := by
    rw [hCeq]
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [perm_smul_block_val, Finset.mem_map]
    rcases hz with hzx | hzy
    · refine ⟨0, (mem_baseLine F 0).mpr F.zero_mem, ?_⟩
      rw [hzx]; change (y - x) * 0 + x = x; ring
    · refine ⟨1, (mem_baseLine F 1).mpr F.one_mem, ?_⟩
      rw [hzy]; change (y - x) * 1 + x = y; ring
  rw [Finset.card_eq_one]
  refine ⟨B₀, ?_⟩
  ext B
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hB_line, hCB⟩
    obtain ⟨g, ⟨a, b, rfl⟩, rfl⟩ := (mem_subfieldLines F).mp hB_line
    have hxB : x ∈ (agl1Elem E a b • baseLine F).1 := hCB (by rw [hCeq]; simp)
    have hyB : y ∈ (agl1Elem E a b • baseLine F).1 := hCB (by rw [hCeq]; simp)
    rw [perm_smul_block_val, Finset.mem_map] at hxB hyB
    obtain ⟨u, hu, hux⟩ := hxB
    obtain ⟨v, hv, hvy⟩ := hyB
    rw [mem_baseLine] at hu hv
    change (a : E) * u + b = x at hux
    change (a : E) * v + b = y at hvy
    have huv : v - u ≠ 0 := by
      intro h0
      have : u = v := (sub_eq_zero.mp h0).symm
      exact hxy (by rw [← hux, ← hvy, this])
    have ha_eq : (a : E) * (v - u) = y - x := by linear_combination hvy - hux
    apply Subtype.ext
    ext z
    simp only [B₀, perm_smul_block_val, Finset.mem_map, Equiv.coe_toEmbedding, agl1Elem_apply,
      mem_baseLine]
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨(w - u) / (v - u), F.div_mem (F.sub_mem hw hu) (F.sub_mem hv hu), ?_⟩
      change (y - x) * ((w - u) / (v - u)) + x = (a : E) * w + b
      rw [← ha_eq, ← hux]
      field_simp [huv]
      ring
    · rintro ⟨t, ht, rfl⟩
      refine ⟨u + (v - u) * t, F.add_mem hu (F.mul_mem (F.sub_mem hv hu) ht), ?_⟩
      change (a : E) * (u + (v - u) * t) + b = (y - x) * t + x
      linear_combination hux + t * ha_eq
  · rintro rfl
    exact ⟨hB₀_mem, hB₀_sub⟩

/-- **Lemma 8 (part 2)**: Cardinality of the affine-subfield-line orbit is `q(q-1) / [r(r-1)]`. -/
lemma card_subfieldLines_mul :
    (subfieldLines F).card * (Fintype.card F * (Fintype.card F - 1)) =
      Fintype.card E * (Fintype.card E - 1) := by
  classical
  have hmaps : ∀ g : AGL1 E, g.1 • baseLine F ∈ subfieldLines F := fun g =>
    (mem_subfieldLines F).mpr ⟨g.1, g.2, rfl⟩
  have hfiber : ∀ B ∈ subfieldLines F,
      (Finset.univ.filter (fun g : AGL1 E => g.1 • baseLine F = B)).card =
        Fintype.card (lineStab F) := by
    intro B hB
    obtain ⟨g₀, hg₀, rfl⟩ := (mem_subfieldLines F).mp hB
    let g₀' : AGL1 E := ⟨g₀, hg₀⟩
    refine Finset.card_bij (fun g hg => ⟨g₀'⁻¹ * g, ?_⟩) ?_ ?_ ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      change (g₀⁻¹ * g.1) • baseLine F = baseLine F
      rw [mul_smul, hg, inv_smul_smul]
    · intro _ _; exact Finset.mem_univ _
    · intro g₁ _ g₂ _ heq
      exact mul_left_cancel (congrArg Subtype.val heq)
    · intro h _
      refine ⟨g₀' * h.1, ?_, by apply Subtype.ext; group⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change (g₀ * h.1.1) • baseLine F = g₀ • baseLine F
      rw [mul_smul]
      congr 1
      exact h.2
  calc
    (subfieldLines F).card * (Fintype.card F * (Fintype.card F - 1))
        = (subfieldLines F).card * Fintype.card (lineStab F) := by rw [card_lineStab]
    _ = ∑ _B ∈ subfieldLines F, Fintype.card (lineStab F) := by simp
    _ = ∑ B ∈ subfieldLines F,
          (Finset.univ.filter (fun g : AGL1 E => g.1 • baseLine F = B)).card :=
        (Finset.sum_congr rfl hfiber).symm
    _ = (Finset.univ : Finset (AGL1 E)).card :=
        (Finset.card_eq_sum_card_fiberwise (fun g _ => hmaps g)).symm
    _ = Fintype.card (AGL1 E) := rfl
    _ = Fintype.card E * (Fintype.card E - 1) := card_AGL1 E

lemma card_subfieldLines_real :
    ((subfieldLines F).card : ℝ) =
      ((Fintype.card E : ℝ) * ((Fintype.card E : ℝ) - 1)) /
        ((Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 1)) := by
  have hr : 2 ≤ Fintype.card F := two_le_card_subfield F
  have hq : 2 ≤ Fintype.card E :=
    le_trans hr (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)
  have hmulR : ((subfieldLines F).card : ℝ) *
      ((Fintype.card F : ℝ) * ((Fintype.card F - 1 : ℕ) : ℝ)) =
      (Fintype.card E : ℝ) * ((Fintype.card E - 1 : ℕ) : ℝ) := by
    exact_mod_cast card_subfieldLines_mul F
  rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card F),
    Nat.cast_sub (by omega : 1 ≤ Fintype.card E), Nat.cast_one] at hmulR
  have hden : (Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 1) ≠ 0 := by
    apply mul_ne_zero
    · exact Nat.cast_ne_zero.mpr (by omega)
    · have : (2 : ℝ) ≤ Fintype.card F := by exact_mod_cast hr
      linarith
  exact (eq_div_iff hden).mpr hmulR

/-- **Lemma 8 (part 4a)**: The action of `lineStab F = AGL(1, F)` on `E \ F` is free. -/
lemma lineStab_action_free (g : lineStab F) {x : E} (hx : x ∉ F) (hfix : g.1.1 x = x) :
    g = 1 := by
  obtain ⟨a, b, hg⟩ := (mem_lineStab_iff F g.1).mp g.2
  have heq : ((a : F) : E) * x + b.1 = x := by
    have := Equiv.congr_fun hg x
    simpa [hfix] using this.symm
  by_cases ha : a = 1
  · have hb : b.1 = 0 := by
      rw [ha] at heq
      simp only [Units.val_one, OneMemClass.coe_one, one_mul] at heq
      linear_combination heq
    apply Subtype.ext; apply Subtype.ext
    rw [hg, ha, hb]
    ext y; simp
  · exfalso
    have h1a : (1 : E) - ((a : F) : E) ≠ 0 := by
      intro h0
      apply ha
      apply Units.ext; apply Subtype.ext
      exact (sub_eq_zero.mp h0).symm
    have hx_val : x = b.1 / (1 - ((a : F) : E)) := by
      rw [eq_div_iff h1a]
      linear_combination -heq
    exact hx (hx_val ▸ F.div_mem b.2 (F.sub_mem F.one_mem a.1.2))

/-- Complement type `E \ F` carrying the `lineStab F`-action. -/
abbrev Outside (F : Subfield E) := { x : E // x ∉ F }

instance instMulActionLineStabOutside : MulAction (lineStab F) (Outside F) where
  smul g x := ⟨g.1.1 x.1, by
    intro hmem
    have h1 : g.1.1 x.1 ∈ (g.1.1 • baseLine F).1 := by
      have hstab : g.1.1 • baseLine F = baseLine F := g.2
      rwa [hstab, mem_baseLine]
    rw [mem_perm_smul_block] at h1
    have : g.1.1⁻¹ (g.1.1 x.1) = x.1 := g.1.1.symm_apply_apply x.1
    rw [this, mem_baseLine] at h1
    exact x.2 h1⟩
  one_smul x := Subtype.ext rfl
  mul_smul g₁ g₂ x := Subtype.ext rfl

/-- **Lemma 8 (part 4b)**: Exact count of regular `lineStab F`-orbits on `E \ F`:
`c * r(r - 1) = q - r` and `c * (r - 1) = r^(e - 1) - 1` (eq. 22). -/
lemma card_outside_orbits {e : ℕ} (he : 2 ≤ e) (hq : Fintype.card E = (Fintype.card F) ^ e) :
    let c := Nat.card (MulAction.orbitRel.Quotient (lineStab F) (Outside F))
    c * (Fintype.card F * (Fintype.card F - 1)) = Fintype.card E - Fintype.card F ∧
    c * (Fintype.card F - 1) = (Fintype.card F) ^ (e - 1) - 1 := by
  classical
  intro c
  have hc_eq : c = Fintype.card (MulAction.orbitRel.Quotient (lineStab F) (Outside F)) :=
    Nat.card_eq_fintype_card
  have hr : 2 ≤ Fintype.card F := two_le_card_subfield F
  have houtside_card : Fintype.card (Outside F) = Fintype.card E - Fintype.card F := by
    rw [Fintype.card_subtype_compl]
  have horbit_card : ∀ o : MulAction.orbitRel.Quotient (lineStab F) (Outside F),
      (Finset.univ.filter (fun x : Outside F =>
        Quotient.mk (MulAction.orbitRel (lineStab F) (Outside F)) x = o)).card =
        Fintype.card (lineStab F) := by
    intro o
    let x₀ : Outside F := Quotient.out o
    have hx₀ : Quotient.mk (MulAction.orbitRel (lineStab F) (Outside F)) x₀ = o := Quotient.out_eq o
    symm
    refine Finset.card_bij (fun g _ => g • x₀) ?_ ?_ ?_
    · intro g _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hx₀]
      exact Quotient.sound ⟨g, rfl⟩
    · intro g₁ _ g₂ _ heq
      dsimp only at heq
      have hfix : (g₂⁻¹ * g₁).1.1 x₀.1 = x₀.1 := by
        have : (g₂⁻¹ * g₁) • x₀ = x₀ := by rw [mul_smul, heq, inv_smul_smul]
        exact congrArg Subtype.val this
      have h1 := lineStab_action_free F (g₂⁻¹ * g₁) x₀.2 hfix
      exact (inv_mul_eq_one.mp h1).symm
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨g, hg⟩ := Quotient.exact (hx.trans hx₀.symm)
      exact ⟨g, Finset.mem_univ g, hg⟩
  have hmul : c * (Fintype.card F * (Fintype.card F - 1)) = Fintype.card E - Fintype.card F := by
    calc
      c * (Fintype.card F * (Fintype.card F - 1))
          = Fintype.card (MulAction.orbitRel.Quotient (lineStab F) (Outside F)) *
              Fintype.card (lineStab F) := by rw [hc_eq, card_lineStab]
      _ = ∑ _o : MulAction.orbitRel.Quotient (lineStab F) (Outside F), Fintype.card (lineStab F) := by
          simp
      _ = ∑ o : MulAction.orbitRel.Quotient (lineStab F) (Outside F),
            (Finset.univ.filter (fun x : Outside F =>
              Quotient.mk (MulAction.orbitRel (lineStab F) (Outside F)) x = o)).card :=
          (Finset.sum_congr rfl fun o _ => horbit_card o).symm
      _ = (Finset.univ : Finset (Outside F)).card :=
          (Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)).symm
      _ = Fintype.card E - Fintype.card F := houtside_card
  refine ⟨hmul, ?_⟩
  have hpow : Fintype.card E = Fintype.card F * (Fintype.card F) ^ (e - 1) := by
    rw [hq, ← pow_succ']
    congr 1; omega
  have hsub : Fintype.card E - Fintype.card F = Fintype.card F * ((Fintype.card F) ^ (e - 1) - 1) := by
    rw [hpow, Nat.mul_sub_left_distrib, mul_one]
  have hcancel : Fintype.card F * (c * (Fintype.card F - 1)) =
      Fintype.card F * ((Fintype.card F) ^ (e - 1) - 1) := by
    calc
      Fintype.card F * (c * (Fintype.card F - 1))
          = c * (Fintype.card F * (Fintype.card F - 1)) := by ring
      _ = Fintype.card E - Fintype.card F := hmul
      _ = Fintype.card F * ((Fintype.card F) ^ (e - 1) - 1) := hsub
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < Fintype.card F) hcancel

/-- **Lemma 8 (combined statement, paper line 221)**. -/
theorem lemma8_subfield_lines {e : ℕ} (he : 2 ≤ e)
    (hq : Fintype.card E = (Fintype.card F) ^ e) :
    SteinerSystem E 2 (Fintype.card F) (subfieldLines F) ∧
    (∀ B : Block E (Fintype.card F), B ∈ subfieldLines F ↔ ∃ g ∈ AGL1 E, g • baseLine F = B) ∧
    ((subfieldLines F).card : ℝ) =
      ((Fintype.card E : ℝ) * ((Fintype.card E : ℝ) - 1)) /
        ((Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 1)) ∧
    (∀ g : AGL1 E, g ∈ lineStab F ↔
      ∃ (a : Fˣ) (b : F), g.1 = agl1Elem E (Units.map F.subtype.toMonoidHom a) b.1) ∧
    (∀ (g : lineStab F) (x : E), x ∉ F → g.1.1 x = x → g = 1) ∧
    (let c := Nat.card (MulAction.orbitRel.Quotient (lineStab F) (Outside F));
      c * (Fintype.card F * (Fintype.card F - 1)) = Fintype.card E - Fintype.card F ∧
      c * (Fintype.card F - 1) = (Fintype.card F) ^ (e - 1) - 1) :=
  ⟨steiner_subfieldLines F, fun _ => mem_subfieldLines F, card_subfieldLines_real F,
   mem_lineStab_iff F, fun g _ hx hfix => lineStab_action_free F g hx hfix,
   card_outside_orbits F he hq⟩

/-! ### Theorem 9: Exact Full-Space and Central Strength-Two Minima on Subfield Lines -/

lemma R_t_two_eq {v k : ℕ} (hk : 2 ≤ k) (hv : k ≤ v) :
    R_t v k 2 = ((v : ℝ) * ((v : ℝ) - 1)) / ((k : ℝ) * ((k : ℝ) - 1)) := by
  unfold R_t
  rw [Nat.choose_two_right, Nat.choose_two_right]
  have hveven : 2 ∣ v * (v - 1) := Nat.even_mul_pred_self v |>.two_dvd
  have hkeven : 2 ∣ k * (k - 1) := Nat.even_mul_pred_self k |>.two_dvd
  rw [Nat.cast_div hveven (by norm_num), Nat.cast_div hkeven (by norm_num)]
  push_cast
  rw [Nat.cast_sub (by omega : 1 ≤ v), Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hk0 : (k : ℝ) * ((k : ℝ) - 1) ≠ 0 := by
    apply mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  field_simp [hk0]

/-- Seed function supported on the single `lineStab F`-orbit of `x₀` with values `lam g`. -/
private noncomputable def subfieldSeedFun (x₀ : E) (lam : lineStab F →* ℂ) : E → ℂ := by
  classical
  exact fun y => if h : ∃ g : lineStab F, g.1.1 x₀ = y then lam (Classical.choose h) else 0

private lemma subfieldSeed_orb_inj {x₀ : E} (hx₀ : x₀ ∉ F) :
    Function.Injective (fun g : lineStab F => g.1.1 x₀) := by
  intro g₁ g₂ heq
  dsimp only at heq
  have hfix : (g₂⁻¹ * g₁).1.1 x₀ = x₀ := by
    change g₂.1.1⁻¹ (g₁.1.1 x₀) = x₀
    rw [heq]
    exact g₂.1.1.symm_apply_apply x₀
  have h1 := lineStab_action_free F (g₂⁻¹ * g₁) hx₀ hfix
  exact (inv_mul_eq_one.mp h1).symm

private lemma subfieldSeedFun_apply_orb {x₀ : E} (hx₀ : x₀ ∉ F) (lam : lineStab F →* ℂ)
    (g : lineStab F) : subfieldSeedFun F x₀ lam (g.1.1 x₀) = lam g := by
  have hex : ∃ g' : lineStab F, g'.1.1 x₀ = g.1.1 x₀ := ⟨g, rfl⟩
  unfold subfieldSeedFun
  rw [dif_pos hex]
  congr 1
  exact subfieldSeed_orb_inj F hx₀ (Classical.choose_spec hex)

private lemma subfieldSeedFun_apply_not_orb (x₀ : E) (lam : lineStab F →* ℂ)
    {y : E} (hy : ¬ ∃ g : lineStab F, g.1.1 x₀ = y) :
    subfieldSeedFun F x₀ lam y = 0 := by
  unfold subfieldSeedFun
  exact dif_neg hy

private lemma subfieldSeed_zero_base {x₀ : E} (hx₀ : x₀ ∉ F) (lam : lineStab F →* ℂ) :
    ∀ y ∈ (baseLine F).1, subfieldSeedFun F x₀ lam y = 0 := by
  intro y hy
  rw [mem_baseLine] at hy
  apply subfieldSeedFun_apply_not_orb
  rintro ⟨g, rfl⟩
  have h1 : g.1.1 x₀ ∈ (g.1.1 • baseLine F).1 := by
    have hstab : g.1.1 • baseLine F = baseLine F := g.2
    rwa [hstab, mem_baseLine]
  rw [mem_perm_smul_block] at h1
  have hinv : g.1.1⁻¹ (g.1.1 x₀) = x₀ := g.1.1.symm_apply_apply x₀
  rw [hinv, mem_baseLine] at h1
  exact hx₀ h1

private lemma subfieldSeed_sum_zero {x₀ : E} (hx₀ : x₀ ∉ F) (lam : lineStab F →* ℂ)
    {g_nt : lineStab F} (hg_nt : lam g_nt ≠ 1) :
    ∑ y : E, subfieldSeedFun F x₀ lam y = 0 := by
  letI : Fintype (lineStab F) := Fintype.ofFinite (lineStab F)
  let orbFinset : Finset E := Finset.univ.image (fun g : lineStab F => g.1.1 x₀)
  have hsub : ∑ y : E, subfieldSeedFun F x₀ lam y = ∑ y ∈ orbFinset, subfieldSeedFun F x₀ lam y := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
    apply subfieldSeedFun_apply_not_orb
    rintro ⟨g, rfl⟩
    exact hy (Finset.mem_image.mpr ⟨g, Finset.mem_univ g, rfl⟩)
  rw [hsub, Finset.sum_image (fun g₁ _ g₂ _ h => subfieldSeed_orb_inj F hx₀ h)]
  simp_rw [subfieldSeedFun_apply_orb F hx₀ lam]
  exact sum_nontrivial_char_eq_zero lam hg_nt

private lemma subfieldSeedFun_shift {x₀ : E} (hx₀ : x₀ ∉ F) (lam : lineStab F →* ℂ)
    (h : lineStab F) (y : E) :
    subfieldSeedFun F x₀ lam (h.1.1⁻¹ y) = (lam h)⁻¹ * subfieldSeedFun F x₀ lam y := by
  rcases Classical.em (∃ g : lineStab F, g.1.1 x₀ = y) with ⟨g, rfl⟩ | hy
  · have hinv : h.1.1⁻¹ (g.1.1 x₀) = (h⁻¹ * g).1.1 x₀ := rfl
    rw [hinv, subfieldSeedFun_apply_orb F hx₀ lam, subfieldSeedFun_apply_orb F hx₀ lam,
      map_mul, map_inv]
  · have hy' : ¬ ∃ g : lineStab F, g.1.1 x₀ = h.1.1⁻¹ y := by
      rintro ⟨g, hg⟩
      apply hy
      refine ⟨h * g, ?_⟩
      change h.1.1 (g.1.1 x₀) = y
      rw [hg]
      exact h.1.1.apply_symm_apply y
    rw [subfieldSeedFun_apply_not_orb F x₀ lam hy, subfieldSeedFun_apply_not_orb F x₀ lam hy',
      mul_zero]

omit [Field E] [DecidableEq E] in
private noncomputable def mkStdCompVec {k : ℕ} (B : Block E k) (f : E → ℂ)
    (hf0 : ∀ x ∈ B.1, f x = 0) (hfs : ∑ x : E, f x = 0) : stdCompSubmodule B :=
  ⟨(WithLp.equiv 2 (E → ℂ)).symm f, hf0, hfs⟩

omit [Field E] [DecidableEq E] in
private lemma mkStdCompVec_apply {k : ℕ} (B : Block E k) (f : E → ℂ)
    (hf0 : ∀ x ∈ B.1, f x = 0) (hfs : ∑ x : E, f x = 0) (x : E) :
    (mkStdCompVec B f hf0 hfs).1 x = f x := rfl

omit [Field E] [DecidableEq E] in
private lemma stdCompTransport_mkStdCompVec {k : ℕ} (B : Block E k) (g : Equiv.Perm E)
    (f : E → ℂ) (hf0 : ∀ x ∈ B.1, f x = 0) (hfs : ∑ x : E, f x = 0) (c : ℂ)
    (hshift : ∀ y : E, f (g⁻¹ y) = c * f y) :
    (stdCompTransport g B (mkStdCompVec B f hf0 hfs)).1 =
      (c • mkStdCompVec B f hf0 hfs).1 := by
  ext y
  exact hshift y

omit [Field E] in
private lemma stdCompProj_stab_of_eigen {k : ℕ} (hk : k + 2 ≤ Fintype.card E)
    (g : Equiv.Perm E) (B : Block E k) (w : stdCompSubmodule B) (c : ℂ)
    (hc : ‖c‖ = 1) (hstab : g • B = B)
    (heig : (stdCompTransport g B w).1 = (c • w).1) :
    (stdCompU hk g B).1 * stdCompProj hk B w * star (stdCompU hk g B).1 =
      stdCompProj hk B w := by
  rw [stdCompProj_transport]
  have hgen : ∀ (B' : Block E k) (hB : B' = B) (z : stdCompSubmodule B'),
      z.1 = (c • w).1 → stdCompProj hk B' z = stdCompProj hk B w := by
    rintro _ rfl z hz
    have hzw : z = c • w := Subtype.ext hz
    rw [hzw, stdCompProj_smul, hc]; simp
  exact hgen (g • B) hstab (stdCompTransport g B w) heig

/-- Explicit rank-one seed vector on one free `lineStab F`-orbit inside `E \ F` (paper line 245). -/
private lemma exists_subfield_seed (hq_le : Fintype.card F + 2 ≤ Fintype.card E) :
    ∃ w : stdCompSubmodule (baseLine F), w ≠ 0 ∧
      ∀ h : lineStab F,
        (stdCompU hq_le h.1.1 (baseLine F)).1 * stdCompProj hq_le (baseLine F) w *
          star (stdCompU hq_le h.1.1 (baseLine F)).1 = stdCompProj hq_le (baseLine F) w := by
  have hlt : (baseLine F).1.card < (Finset.univ : Finset E).card := by
    rw [(baseLine F).2, Finset.card_univ]; omega
  obtain ⟨x₀, _, hx₀'⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hx₀ : x₀ ∉ F := fun hmem => hx₀' ((mem_baseLine F x₀).mpr hmem)
  obtain ⟨lam, hlam_norm, g_nt, hg_nt⟩ := exists_nontrivial_char_lineStab F
  let w : stdCompSubmodule (baseLine F) :=
    mkStdCompVec (baseLine F) (subfieldSeedFun F x₀ lam)
      (subfieldSeed_zero_base F hx₀ lam) (subfieldSeed_sum_zero F hx₀ lam hg_nt)
  have hw_ne_zero : w ≠ 0 := by
    intro h0
    have hx : w.1 x₀ = (0 : stdCompSubmodule (baseLine F)).1 x₀ := by rw [h0]
    rw [mkStdCompVec_apply] at hx
    have h1 : subfieldSeedFun F x₀ lam x₀ = 1 := by
      have h0' := subfieldSeedFun_apply_orb F hx₀ lam 1
      rw [map_one] at h0'
      exact h0'
    have h3 : (0 : stdCompSubmodule (baseLine F)).1 x₀ = 0 := rfl
    rw [h1, h3] at hx
    exact one_ne_zero hx
  refine ⟨w, hw_ne_zero, fun h => ?_⟩
  have hval : (stdCompTransport h.1.1 (baseLine F) w).1 = ((lam h)⁻¹ • w).1 :=
    stdCompTransport_mkStdCompVec (baseLine F) h.1.1 (subfieldSeedFun F x₀ lam)
      (subfieldSeed_zero_base F hx₀ lam) (subfieldSeed_sum_zero F hx₀ lam hg_nt)
      (lam h)⁻¹ (subfieldSeedFun_shift F hx₀ lam h)
  have hnorm : ‖(lam h)⁻¹‖ = 1 := by rw [norm_inv, hlam_norm h, inv_one]
  exact stdCompProj_stab_of_eigen hq_le h.1.1 (baseLine F) w (lam h)⁻¹ hnorm h.2 hval

/-- **Theorem 9 (paper line 232)**:
For `q = r^e`, `e ≥ 2`, in the standard complement quantum Johnson space on `E` (`|E| = q`)
with `k = r` (`d = q - r - 1`):
1. Every strength-2 element satisfies `esize(χ) ≥ (q - r - 1) * q(q - 1) / [r(r - 1)]`.
2. There exists an `AGL(1, q)`-invariant rank-one strength-2 element supported on `subfieldLines F`
   attaining `(q - r - 1) * q(q - 1) / [r(r - 1)]`.
3. Every central strength-2 element satisfies `esize(χ) ≥ (q - r - 1)² * q(q - 1) / [r(r - 1)]`.
4. There exists a central strength-2 element supported on `subfieldLines F` attaining
   `(q - r - 1)² * q(q - 1) / [r(r - 1)]`. -/
theorem theorem9_subfield_lines {e : ℕ} (he : 2 ≤ e)
    (hq : Fintype.card E = (Fintype.card F) ^ e) :
    let r := Fintype.card F
    let q := Fintype.card E
    let hr_pos : 1 ≤ r := by have := two_le_card_subfield F; omega
    let hq_le : r + 2 ≤ q := card_subfield_add_two_le F he hq
    let D := stdCompData (X := E) (k := r) hr_pos hq_le
    let minVal : ℝ := ((q : ℝ) - (r : ℝ) - 1) *
      (((q : ℝ) * ((q : ℝ) - 1)) / ((r : ℝ) * ((r : ℝ) - 1)))
    (∀ χ : QJAlg E r (Fin (q - r - 1)), D.HasStrength 2 χ → minVal ≤ D.esize χ) ∧
    (∃ χ : QJAlg E r (Fin (q - r - 1)),
      (∀ g ∈ AGL1 E, D.act g χ = χ) ∧
      D.HasStrength 2 χ ∧
      support χ = subfieldLines F ∧
      (∀ B ∈ support χ, (χ B).rank = 1) ∧
      D.esize χ = minVal) ∧
    (∀ χ : QJAlg E r (Fin (q - r - 1)), D.HasStrength 2 χ → IsCentral χ →
      ((q : ℝ) - (r : ℝ) - 1) * minVal ≤ D.esize χ) ∧
    (∃ χ : QJAlg E r (Fin (q - r - 1)),
      IsCentral χ ∧
      D.HasStrength 2 χ ∧
      support χ = subfieldLines F ∧
      D.esize χ = ((q : ℝ) - (r : ℝ) - 1) * minVal) := by
  classical
  intro r q hr_pos hq_le D minVal
  have hr2 : 2 ≤ r := two_le_card_subfield F
  have hdim_cast : (Fintype.card (Fin (q - r - 1)) : ℝ) = (q : ℝ) - (r : ℝ) - 1 := by
    rw [Fintype.card_fin, Nat.cast_sub (by omega : 1 ≤ q - r),
      Nat.cast_sub (by omega : r ≤ q), Nat.cast_one]
  have hRt : R_t q r 2 = ((q : ℝ) * ((q : ℝ) - 1)) / ((r : ℝ) * ((r : ℝ) - 1)) :=
    R_t_two_eq hr2 (by omega)
  have hmin_eq : (Fintype.card (Fin (q - r - 1)) : ℝ) * R_t q r 2 = minVal := by
    rw [hdim_cast, hRt]
  have hcent_min_eq : ((Fintype.card (Fin (q - r - 1)) : ℝ) ^ 2) * R_t q r 2 =
      ((q : ℝ) - (r : ℝ) - 1) * minVal := by
    rw [sq, mul_assoc, hmin_eq, hdim_cast]
  have hpart1 : ∀ χ, D.HasStrength 2 χ → minVal ≤ D.esize χ := fun χ hχ => by
    rw [← hmin_eq]
    exact trace_bound_general D (by omega : 1 ≤ 2) hχ
  have hpart3 : ∀ χ, D.HasStrength 2 χ → IsCentral χ →
      ((q : ℝ) - (r : ℝ) - 1) * minVal ≤ D.esize χ := fun χ hχ hcent => by
    rw [← hcent_min_eq]
    exact trace_bound_central D (by omega : 1 ≤ 2) hχ hcent
  have hpart4 : ∃ χ, IsCentral χ ∧ D.HasStrength 2 χ ∧ support χ = subfieldLines F ∧
      D.esize χ = ((q : ℝ) - (r : ℝ) - 1) * minVal := by
    have h := central_of_steiner_hasStrength D (t := 2) (S := subfieldLines F)
      (by omega) hr2 (steiner_subfieldLines F) (c := 1) zero_lt_one
    refine ⟨_, h.1, h.2.1, h.2.2.1, ?_⟩
    rw [h.2.2.2, hcent_min_eq]
  have hpart2 : ∃ χ, (∀ g ∈ AGL1 E, D.act g χ = χ) ∧ D.HasStrength 2 χ ∧
      support χ = subfieldLines F ∧ (∀ B ∈ support χ, (χ B).rank = 1) ∧
      D.esize χ = minVal := by
    obtain ⟨w, hw_ne_zero, hw_equiv⟩ := exists_subfield_seed F hq_le
    let P₀ := stdCompProj hq_le (baseLine F) w
    let χ : QJAlg E r (Fin (q - r - 1)) := fun B =>
      if hB : B ∈ subfieldLines F then
        let g := Classical.choose ((mem_subfieldLines F).mp hB)
        (D.U g (baseLine F)).1 * P₀ * star (D.U g (baseLine F)).1
      else 0
    have hχ_eq : ∀ (g : AGL1 E),
        χ (g.1 • baseLine F) = (D.U g.1 (baseLine F)).1 * P₀ * star (D.U g.1 (baseLine F)).1 := by
      intro g
      have hmem : g.1 • baseLine F ∈ subfieldLines F := (mem_subfieldLines F).mpr ⟨g.1, g.2, rfl⟩
      dsimp [χ]
      rw [dif_pos hmem]
      set g₁ := Classical.choose ((mem_subfieldLines F).mp hmem)
      have hg₁ : g₁ ∈ AGL1 E ∧ g₁ • baseLine F = g.1 • baseLine F :=
        Classical.choose_spec ((mem_subfieldLines F).mp hmem)
      let h_el : AGL1 E := g⁻¹ * ⟨g₁, hg₁.1⟩
      have hh_mem : h_el ∈ lineStab F := by
        change (g.1⁻¹ * g₁) • baseLine F = baseLine F
        rw [mul_smul, hg₁.2, inv_smul_smul]
      have hg₁_eq : g₁ = g.1 * h_el.1 := by
        change g₁ = g.1 * (g.1⁻¹ * g₁); group
      rw [hg₁_eq, D.U_mul, show h_el.1 • baseLine F = baseLine F from hh_mem]
      simp only [Submonoid.coe_mul, star_mul, Matrix.mul_assoc]
      have hw' : (D.U h_el.1 (baseLine F)).1 * P₀ * star (D.U h_el.1 (baseLine F)).1 = P₀ :=
        hw_equiv ⟨h_el, hh_mem⟩
      calc
        (D.U g.1 (baseLine F)).1 * ((D.U h_el.1 (baseLine F)).1 *
            (P₀ * (star (D.U h_el.1 (baseLine F)).1 * star (D.U g.1 (baseLine F)).1)))
            = (D.U g.1 (baseLine F)).1 *
                ((D.U h_el.1 (baseLine F)).1 * P₀ * star (D.U h_el.1 (baseLine F)).1) *
                star (D.U g.1 (baseLine F)).1 := by simp only [Matrix.mul_assoc]
        _ = (D.U g.1 (baseLine F)).1 * P₀ * star (D.U g.1 (baseLine F)).1 := by rw [hw']
        _ = (D.U g.1 (baseLine F)).1 * (P₀ * star (D.U g.1 (baseLine F)).1) := by rw [Matrix.mul_assoc]
    have hχ_inv : ∀ g ∈ AGL1 E, D.act g χ = χ := by
      intro g hg
      funext B
      by_cases hB : B ∈ subfieldLines F
      · obtain ⟨g₀, hg₀, rfl⟩ := (mem_subfieldLines F).mp hB
        have hB' : g⁻¹ • (g₀ • baseLine F) = (g⁻¹ * g₀) • baseLine F := (mul_smul _ _ _).symm
        dsimp [QJData.act]
        rw [hB', hχ_eq ⟨g⁻¹ * g₀, (AGL1 E).mul_mem ((AGL1 E).inv_mem hg) hg₀⟩,
          hχ_eq ⟨g₀, hg₀⟩]
        have hU : D.U g ((g⁻¹ * g₀) • baseLine F) * D.U (g⁻¹ * g₀) (baseLine F) = D.U g₀ (baseLine F) := by
          rw [← D.U_mul]; congr 1; group
        calc
          (D.U g ((g⁻¹ * g₀) • baseLine F)).1 *
              ((D.U (g⁻¹ * g₀) (baseLine F)).1 * P₀ * star (D.U (g⁻¹ * g₀) (baseLine F)).1) *
              star (D.U g ((g⁻¹ * g₀) • baseLine F)).1
              = (D.U g ((g⁻¹ * g₀) • baseLine F) * D.U (g⁻¹ * g₀) (baseLine F)).1 * P₀ *
                  star (D.U g ((g⁻¹ * g₀) • baseLine F) * D.U (g⁻¹ * g₀) (baseLine F)).1 := by
                simp only [Submonoid.coe_mul, star_mul, Matrix.mul_assoc]
          _ = (D.U g₀ (baseLine F)).1 * P₀ * star (D.U g₀ (baseLine F)).1 := by rw [hU]
      · have hBnot : g⁻¹ • B ∉ subfieldLines F := by
          intro hmem
          obtain ⟨g₀, hg₀, heq⟩ := (mem_subfieldLines F).mp hmem
          apply hB
          rw [mem_subfieldLines]
          refine ⟨g * g₀, (AGL1 E).mul_mem hg hg₀, ?_⟩
          rw [mul_smul, heq, smul_inv_smul]
        dsimp [QJData.act, χ]
        rw [dif_neg hB, dif_neg hBnot]
        simp
    have hP₀_pos : P₀.PosSemidef := stdCompProj_posSemidef hq_le (baseLine F) w
    have hP₀_ne : P₀ ≠ 0 := stdCompProj_ne_zero hq_le (baseLine F) hw_ne_zero
    have hP₀_rank : P₀.rank = 1 := stdCompProj_rank hq_le (baseLine F) hw_ne_zero
    have hP₀_trpos : 0 < P₀.trace.re := (posSemidef_trace_re_pos_iff hP₀_pos).mpr hP₀_ne
    have hχ_pos : D.IsPosNonzero χ := by
      refine ⟨fun B => ?_, ?_⟩
      · by_cases hB : B ∈ subfieldLines F
        · obtain ⟨g, hg, rfl⟩ := (mem_subfieldLines F).mp hB
          rw [hχ_eq ⟨g, hg⟩]
          exact posSemidef_conj_unitary hP₀_pos _
        · dsimp [χ]; rw [dif_neg hB]; exact Matrix.PosSemidef.zero
      · intro h0
        have h1 : χ (baseLine F) = P₀ := by
          have := hχ_eq 1
          simpa [D.U_one] using this
        exact hP₀_ne (h1.symm.trans (congrFun h0 (baseLine F)))
    have hχ_str : D.HasStrength 2 χ :=
      D.hasStrength_of_pointTransitive hr2 (isPointTransitive_AGL1_two E) hχ_pos hχ_inv
    have hχ_supp : support χ = subfieldLines F := by
      ext B
      rw [mem_support]
      by_cases hB : B ∈ subfieldLines F
      · simp only [hB, iff_true]
        obtain ⟨g, hg, rfl⟩ := (mem_subfieldLines F).mp hB
        rw [hχ_eq ⟨g, hg⟩]
        intro h0
        have htr : P₀.trace = 0 := by
          rw [← trace_conj_unitary (D.U g (baseLine F)) P₀, h0, Matrix.trace_zero]
        exact hP₀_ne ((posSemidef_eq_zero_iff_trace_re_eq_zero hP₀_pos).mpr (by simp [htr]))
      · simp only [hB, iff_false, not_not]
        dsimp [χ]; rw [dif_neg hB]
    have hχ_trace : ∀ B ∈ support χ, (χ B).trace.re = P₀.trace.re := by
      intro B hB
      rw [hχ_supp] at hB
      obtain ⟨g, hg, rfl⟩ := (mem_subfieldLines F).mp hB
      rw [hχ_eq ⟨g, hg⟩, trace_conj_unitary]
    have hχ_rank : ∀ B ∈ support χ, (χ B).rank = 1 := by
      intro B hB
      rw [hχ_supp] at hB
      obtain ⟨g, hg, rfl⟩ := (mem_subfieldLines F).mp hB
      rw [hχ_eq ⟨g, hg⟩, rank_conj_unitary, hP₀_rank]
    have hχ_esize : D.esize χ = minVal := by
      rw [← hmin_eq, trace_bound_general_eq_iff D (by omega : 1 ≤ 2) hχ_str]
      exact ⟨⟨P₀.trace.re, hP₀_trpos, hχ_trace⟩, hχ_rank, hχ_supp ▸ steiner_subfieldLines F⟩
    exact ⟨χ, hχ_inv, hχ_str, hχ_supp, hχ_rank, hχ_esize⟩
  exact ⟨hpart1, hpart2, hpart3, hpart4⟩

end SubfieldLines

/-! ### Existence and Uniqueness of the Subfield `𝔽_r ⊆ 𝔽_{r^e}` -/

section GaloisSubfieldExistence

private lemma nat_sub_one_dvd_pow_sub_one (r e : ℕ) (hr : 1 ≤ r) :
    (r - 1) ∣ (r ^ e - 1) := by
  induction e with
  | zero => simp
  | succ n ih =>
    rcases ih with ⟨t, ht⟩
    refine ⟨r ^ n + t, ?_⟩
    have h1 : 1 ≤ r ^ n := Nat.one_le_pow n r (by omega)
    have h2 : r ^ (n + 1) - 1 = (r - 1) * r ^ n + (r ^ n - 1) := by
      rw [pow_succ', Nat.mul_sub_right_distrib, one_mul]
      have : r ^ n ≤ r * r ^ n := Nat.le_mul_of_pos_left _ (by omega)
      omega
    rw [h2, ht, mul_add]

/-- For any prime `p`, `m ≥ 1`, `e ≥ 2`, the Galois field `E = GaloisField p (m * e)` has
cardinality `(p^m)^e` and contains a unique subfield `F` of cardinality `p^m`. -/
theorem exists_unique_subfield_of_galoisField (p : ℕ) [Fact p.Prime] {m e : ℕ}
    (hm : 1 ≤ m) (he : 2 ≤ e) :
    let E := GaloisField p (m * e)
    Nat.card E = (p ^ m) ^ e ∧
    ∃! F : Subfield E, Nat.card F = p ^ m := by
  classical
  intro E
  letI : Fintype E := Fintype.ofFinite E
  have hme_ne : m * e ≠ 0 := by positivity
  have hcardE_nat : Nat.card E = (p ^ m) ^ e := by
    rw [GaloisField.card p (m * e) hme_ne, pow_mul]
  have hcardE : Fintype.card E = (p ^ m) ^ e := by
    rw [← Nat.card_eq_fintype_card]; exact hcardE_nat
  refine ⟨hcardE_nat, ?_⟩
  have hchar : CharP E p := inferInstance
  let F : Subfield E :=
    { carrier := { x : E | x ^ (p ^ m) = x }
      mul_mem' := fun {a b} ha hb => by
        change (a * b) ^ (p ^ m) = a * b
        rw [mul_pow, ha, hb]
      one_mem' := by change (1 : E) ^ (p ^ m) = 1; simp
      add_mem' := fun {a b} ha hb => by
        change (a + b) ^ (p ^ m) = a + b
        rw [add_pow_char_pow a b p m, ha, hb]
      zero_mem' := by
        change (0 : E) ^ (p ^ m) = 0
        exact zero_pow (pow_ne_zero m (Fact.out : p.Prime).ne_zero)
      neg_mem' := fun {a} ha => by
        change (-a) ^ (p ^ m) = -a
        have h : (a + (-a)) ^ (p ^ m) = 0 := by
          rw [add_neg_cancel, zero_pow (pow_ne_zero m (Fact.out : p.Prime).ne_zero)]
        rw [add_pow_char_pow a (-a) p m, ha] at h
        exact eq_neg_of_add_eq_zero_right h
      inv_mem' := fun {a} ha => by
        change (a⁻¹) ^ (p ^ m) = a⁻¹
        rw [inv_pow, ha] }
  letI : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = p ^ m := by
    let r := p ^ m
    have hr_gt1 : 1 < r := one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega)
    let g : Polynomial E := Polynomial.X ^ r - Polynomial.X
    have hg_deg : g.natDegree = r := by
      dsimp [g]
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow r
      · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact hr_gt1
    have hg_deriv : g.derivative = -1 := by
      dsimp [g]
      rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X]
      have hr0 : (r : E) = 0 := by
        dsimp [r]
        rw [Nat.cast_pow, CharP.cast_eq_zero E p, zero_pow (by omega)]
      rw [hr0, Polynomial.C_0, zero_mul, zero_sub]
    have hg_sep : g.Separable := by
      rw [Polynomial.Separable, hg_deriv]
      exact ⟨0, -1, by ring⟩
    let Q : Polynomial E := Polynomial.X ^ (r ^ e) - Polynomial.X
    have hre_gt1 : 1 < r ^ e := one_lt_pow₀ hr_gt1 (by omega)
    have hQ_deg : Q.natDegree = r ^ e := by
      dsimp [Q]
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow (r ^ e)
      · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact hre_gt1
    have hQ_ne : Q ≠ 0 := fun h0 => by
      have := congrArg Polynomial.natDegree h0
      rw [hQ_deg, Polynomial.natDegree_zero] at this; omega
    have hQ_deriv : Q.derivative = -1 := by
      dsimp [Q]
      rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X]
      have hre0 : ((r ^ e : ℕ) : E) = 0 := by
        dsimp [r]
        rw [Nat.cast_pow, Nat.cast_pow, CharP.cast_eq_zero E p, zero_pow (by omega), zero_pow (by omega)]
      rw [hre0, Polynomial.C_0, zero_mul, zero_sub]
    have hQ_sep : Q.Separable := by
      rw [Polynomial.Separable, hQ_deriv]
      exact ⟨0, -1, by ring⟩
    have hdvd : g ∣ Q := by
      dsimp [g, Q]
      obtain ⟨t, ht⟩ := nat_sub_one_dvd_pow_sub_one r e (by omega)
      have hpoly_dvd : (Polynomial.X ^ (r - 1) - 1 : Polynomial E) ∣
          (Polynomial.X ^ (r ^ e - 1) - 1 : Polynomial E) := by
        refine ⟨∑ i ∈ Finset.range t, (Polynomial.X ^ (r - 1) : Polynomial E) ^ i, ?_⟩
        conv_rhs => rw [mul_comm, geom_sum_mul, ← pow_mul, ← ht]
      rcases hpoly_dvd with ⟨h, hh⟩
      refine ⟨h, ?_⟩
      have h1 : (Polynomial.X ^ r - Polynomial.X : Polynomial E) =
          Polynomial.X * (Polynomial.X ^ (r - 1) - 1) := by
        rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel (by omega)]
      have h2 : (Polynomial.X ^ (r ^ e) - Polynomial.X : Polynomial E) =
          Polynomial.X * (Polynomial.X ^ (r ^ e - 1) - 1) := by
        have hre : 1 ≤ r ^ e := Nat.one_le_pow e r (by omega)
        rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel hre]
      rw [h1, h2, hh, mul_assoc]
    have hQ_splits : Q.Splits (RingHom.id E) := by
      rw [Polynomial.splits_iff_card_roots]
      have hnodup : Q.roots.Nodup := Polynomial.nodup_roots hQ_sep
      have hall_roots : ∀ x : E, x ∈ Q.roots.toFinset := fun x => by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def]
        dsimp [Q]
        simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
        have hx := FiniteField.pow_card x
        rwa [hcardE] at hx
      have hsub : Finset.univ ⊆ Q.roots.toFinset := fun x _ => hall_roots x
      have hge : r ^ e ≤ Q.roots.card := by
        calc
          r ^ e = Fintype.card E := hcardE.symm
          _ = (Finset.univ : Finset E).card := rfl
          _ ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
          _ = Q.roots.card := Multiset.toFinset_card_of_nodup hnodup
      have hle : Q.roots.card ≤ r ^ e := hQ_deg ▸ Polynomial.card_roots' Q
      rw [hQ_deg]; omega
    have hg_splits : g.Splits (RingHom.id E) := Polynomial.splits_of_splits_of_dvd _ hQ_ne hQ_splits hdvd
    have hcard_roots : g.roots.toFinset.card = r := by
      have hnodup : g.roots.Nodup := Polynomial.nodup_roots hg_sep
      rw [Multiset.toFinset_card_of_nodup hnodup, Polynomial.splits_iff_card_roots.mp hg_splits, hg_deg]
    have hset_eq : (Finset.univ.filter (fun x : E => x ∈ F)) = g.roots.toFinset := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Multiset.mem_toFinset]
      have hg_ne : g ≠ 0 := fun h0 => by
        have := congrArg Polynomial.natDegree h0
        rw [hg_deg, Polynomial.natDegree_zero] at this; omega
      rw [Polynomial.mem_roots hg_ne, Polynomial.IsRoot.def]
      change x ^ r = x ↔ Polynomial.eval x (Polynomial.X ^ r - Polynomial.X) = 0
      simp [sub_eq_zero]
    have eF : F ≃ { x : E // x ∈ Finset.univ.filter (fun x : E => x ∈ F) } :=
      { toFun := fun x => ⟨x.1, by simp [x.2]⟩
        invFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr eF, Fintype.card_coe, hset_eq, hcard_roots]
  have hcardF_nat : Nat.card F = p ^ m := by
    rw [Nat.card_eq_fintype_card]; exact hcardF
  refine ⟨F, hcardF_nat, fun K hK => ?_⟩
  letI : Fintype K := Fintype.ofFinite K
  have hK_fin : Fintype.card K = p ^ m := by
    rw [← Nat.card_eq_fintype_card]; exact hK
  have hle : (K : Set E) ⊆ (F : Set E) := by
    intro x hx
    change x ^ (p ^ m) = x
    have hpow : (⟨x, hx⟩ : K) ^ (Fintype.card K) = (⟨x, hx⟩ : K) := FiniteField.pow_card (⟨x, hx⟩ : K)
    rw [hK_fin] at hpow
    exact congrArg Subtype.val hpow
  have hfin_eq : (Finset.univ.filter (fun x : E => x ∈ K)) =
      (Finset.univ.filter (fun x : E => x ∈ F)) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hle hx
    · have hcK : (Finset.univ.filter (fun x : E => x ∈ K)).card = Fintype.card K := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr
          { toFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
            invFun := fun x => ⟨x.1, by simp [x.2]⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      have hcF : (Finset.univ.filter (fun x : E => x ∈ F)).card = Fintype.card F := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr
          { toFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
            invFun := fun x => ⟨x.1, by simp [x.2]⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [hcK, hcF, hK_fin, hcardF]
  ext x
  have hx := Finset.ext_iff.mp hfin_eq x
  simpa using hx

end GaloisSubfieldExistence

end QuantumJohnson
