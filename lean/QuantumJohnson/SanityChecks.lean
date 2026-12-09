import QuantumJohnson.MatrixPurity
import QuantumJohnson.Defs
import QuantumJohnson.TraceBound
import QuantumJohnson.StandardComplement
import QuantumJohnson.Isotypic
import QuantumJohnson.MultiOrbit
import QuantumJohnson.CyclicPartitions
import QuantumJohnson.SubfieldLines
import QuantumJohnson.AffineTwoPoint

open scoped Matrix BigOperators ComplexOrder

namespace QuantumJohnson

/-!
# Definition-Layer Sanity Checks and Axiom Verification

Verifies the numerical sanity-check values from `BRIEF.md` directly against our Lean definitions
and theorems using kernel-checked proofs, and runs `#print axioms` on every target theorem.

**Important scope note (paper line 249 / BRIEF.md)**:
At `v = 9, k = 3`, the minima `15` (strength 1), `60` (strength 2), and `420` (strength 3)
correspond to *distinct* strength constraints; lower-strength minima are NOT improvements over
higher-strength minima.
-/

section NumericalSanityChecks

/-! ### 1. Basic definition checks: `R_t`, `h(1) = M d²`, and block counts -/

lemma sanity_Rt_values :
    R_t 9 3 1 = 3 ∧
    R_t 9 3 2 = 12 ∧
    R_t 9 3 3 = 84 ∧
    R_t 16 4 2 = 20 ∧
    R_t 6 3 1 = 2 ∧
    R_t 5 2 2 = 10 := by
  unfold R_t
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [Nat.choose]

lemma sanity_h_one_v5_k2 :
    let hv : 2 + 2 ≤ Fintype.card (ZMod 5) := by rw [ZMod.card]; omega
    let D := stdCompData (X := ZMod 5) (k := 2) (by omega) hv
    D.hReal (1 : QJAlg (ZMod 5) 2 (Fin (Fintype.card (ZMod 5) - 2 - 1))) = 40 := by
  intro hv D
  unfold QJData.hReal
  simp only [Pi.one_apply, Matrix.trace_one, Complex.natCast_re, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, card_block, Fintype.card_fin, ZMod.card]
  norm_num [Nat.choose]

lemma sanity_h_one_v9_k3 :
    let hv : 3 + 2 ≤ Fintype.card (ZMod 9) := by rw [ZMod.card]; omega
    let D := stdCompData (X := ZMod 9) (k := 3) (by omega) hv
    D.hReal (1 : QJAlg (ZMod 9) 3 (Fin (Fintype.card (ZMod 9) - 3 - 1))) = 2100 := by
  intro hv D
  unfold QJData.hReal
  simp only [Pi.one_apply, Matrix.trace_one, Complex.natCast_re, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, card_block, Fintype.card_fin, ZMod.card]
  norm_num [Nat.choose]

/-! ### 2. Subfield lines sanity check: `q = 9, r = 3` (min 60, central 300, 12 of 84 blocks, `c = 1`) -/

theorem sanity_subfield_q9_r3 :
    let E := GaloisField 3 (1 * 2)
    ∃ (_ : Fintype E) (_ : DecidableEq E) (F : Subfield E) (_ : DecidablePred (· ∈ F))
      (hE : Fintype.card E = 9) (hF : Fintype.card F = 3),
      Fintype.card (Block E 3) = 84 ∧
      (subfieldLines F).card = 12 ∧
      Nat.card (MulAction.orbitRel.Quotient (lineStab F) (Outside F)) = 1 ∧
      (let hr : 1 ≤ Fintype.card F := by omega
       let hq : Fintype.card F + 2 ≤ Fintype.card E := by omega
       let D := stdCompData (X := E) (k := Fintype.card F) hr hq
       (∀ χ, D.HasStrength 2 χ → (60 : ℝ) ≤ D.esize χ) ∧
       (∃ χ, (∀ g ∈ AGL1 E, D.act g χ = χ) ∧ D.HasStrength 2 χ ∧
         support χ = subfieldLines F ∧ (∀ B ∈ support χ, (χ B).rank = 1) ∧
         D.esize χ = 60) ∧
       (∀ χ, D.HasStrength 2 χ → IsCentral χ → (300 : ℝ) ≤ D.esize χ) ∧
       (∃ χ, IsCentral χ ∧ D.HasStrength 2 χ ∧
         support χ = subfieldLines F ∧ D.esize χ = 300)) := by
  classical
  intro E
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  letI : Fintype E := Fintype.ofFinite E
  obtain ⟨hE_nat, F, hF_nat, _⟩ := exists_unique_subfield_of_galoisField 3 (m := 1) (e := 2) le_rfl le_rfl
  have hE : Fintype.card E = 9 := by rw [← Nat.card_eq_fintype_card]; simpa using hE_nat
  have hF : Fintype.card F = 3 := by rw [← Nat.card_eq_fintype_card]; simpa using hF_nat
  have hpow : Fintype.card E = (Fintype.card F) ^ 2 := by rw [hE, hF]; norm_num
  have hblocks : Fintype.card (Block E 3) = 84 := by rw [card_block, hE]; decide
  have hlines : (subfieldLines F).card = 12 := by
    have hmul := card_subfieldLines_mul F
    rw [hE] at hmul
    conv at hmul => lhs; arg 2; rw [hF]
    omega
  have horb : Nat.card (MulAction.orbitRel.Quotient (lineStab F) (Outside F)) = 1 := by
    have hc := (card_outside_orbits F (e := 2) le_rfl hpow).1
    rw [hE] at hc
    conv at hc => lhs; arg 2; rw [hF]
    conv at hc => rhs; arg 2; rw [hF]
    omega
  have hthm := theorem9_subfield_lines F (e := 2) le_rfl hpow
  have hmin60 : (((Fintype.card (GaloisField 3 (1 * 2)) : ℝ) - (Fintype.card F : ℝ) - 1) *
      (((Fintype.card (GaloisField 3 (1 * 2)) : ℝ) * ((Fintype.card (GaloisField 3 (1 * 2)) : ℝ) - 1)) /
        ((Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 1)))) = 60 := by
    change (((Fintype.card E : ℝ) - (Fintype.card F : ℝ) - 1) *
      (((Fintype.card E : ℝ) * ((Fintype.card E : ℝ) - 1)) /
        ((Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 1)))) = 60
    rw [hE, hF]; norm_num
  have hcent300 : ((Fintype.card (GaloisField 3 (1 * 2)) : ℝ) - (Fintype.card F : ℝ) - 1) * 60 = 300 := by
    change ((Fintype.card E : ℝ) - (Fintype.card F : ℝ) - 1) * 60 = 300
    rw [hE, hF]; norm_num
  refine ⟨inferInstance, inferInstance, F, inferInstance, hE, hF, hblocks, hlines, horb, ?_⟩
  rcases hthm with ⟨h1, ⟨χ, hinv, hstr, hsupp, hrk, hes⟩, h3, ⟨χc, hc, hstrc, hsuppc, hesc⟩⟩
  rw [hmin60] at h1 hes h3 hesc
  rw [hcent300] at h3 hesc
  exact ⟨h1, ⟨χ, hinv, hstr, hsupp, hrk, hes⟩, h3, ⟨χc, hc, hstrc, hsuppc, hesc⟩⟩

/-! ### 3. Subfield lines sanity check: `q = 16, r = 4` (min 220, central 2420, 20 of 1820 blocks, `c = 1`) -/

theorem sanity_subfield_q16_r4 :
    let E := GaloisField 2 (2 * 2)
    ∃ (_ : Fintype E) (_ : DecidableEq E) (F : Subfield E) (_ : DecidablePred (· ∈ F))
      (hE : Fintype.card E = 16) (hF : Fintype.card F = 4),
      Fintype.card (Block E 4) = 1820 ∧
      (subfieldLines F).card = 20 ∧
      Nat.card (MulAction.orbitRel.Quotient (lineStab F) (Outside F)) = 1 ∧
      (let hr : 1 ≤ Fintype.card F := by omega
       let hq : Fintype.card F + 2 ≤ Fintype.card E := by omega
       let D := stdCompData (X := E) (k := Fintype.card F) hr hq
       (∀ χ, D.HasStrength 2 χ → (220 : ℝ) ≤ D.esize χ) ∧
       (∃ χ, (∀ g ∈ AGL1 E, D.act g χ = χ) ∧ D.HasStrength 2 χ ∧
         support χ = subfieldLines F ∧ (∀ B ∈ support χ, (χ B).rank = 1) ∧
         D.esize χ = 220) ∧
       (∀ χ, D.HasStrength 2 χ → IsCentral χ → (2420 : ℝ) ≤ D.esize χ) ∧
       (∃ χ, IsCentral χ ∧ D.HasStrength 2 χ ∧
         support χ = subfieldLines F ∧ D.esize χ = 2420)) := by
  classical
  intro E
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  letI : Fintype E := Fintype.ofFinite E
  obtain ⟨hE_nat, F, hF_nat, _⟩ := exists_unique_subfield_of_galoisField 2 (m := 2) (e := 2) (by omega) le_rfl
  have hE : Fintype.card E = 16 := by rw [← Nat.card_eq_fintype_card]; simpa using hE_nat
  have hF : Fintype.card F = 4 := by rw [← Nat.card_eq_fintype_card]; simpa using hF_nat
  have hpow : Fintype.card E = (Fintype.card F) ^ 2 := by rw [hE, hF]; norm_num
  have hblocks : Fintype.card (Block E 4) = 1820 := by rw [card_block, hE]; decide
  have hlines : (subfieldLines F).card = 20 := by
    have hmul := card_subfieldLines_mul F
    rw [hE] at hmul
    conv at hmul => lhs; arg 2; rw [hF]
    omega
  have horb : Nat.card (MulAction.orbitRel.Quotient (lineStab F) (Outside F)) = 1 := by
    have hc := (card_outside_orbits F (e := 2) le_rfl hpow).1
    rw [hE] at hc
    conv at hc => lhs; arg 2; rw [hF]
    conv at hc => rhs; arg 2; rw [hF]
    omega
  have hthm := theorem9_subfield_lines F (e := 2) le_rfl hpow
  have hmin220 : (((Fintype.card (GaloisField 2 (2 * 2)) : ℝ) - (Fintype.card F : ℝ) - 1) *
      (((Fintype.card (GaloisField 2 (2 * 2)) : ℝ) * ((Fintype.card (GaloisField 2 (2 * 2)) : ℝ) - 1)) /
        ((Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 1)))) = 220 := by
    change (((Fintype.card E : ℝ) - (Fintype.card F : ℝ) - 1) *
      (((Fintype.card E : ℝ) * ((Fintype.card E : ℝ) - 1)) /
        ((Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 1)))) = 220
    rw [hE, hF]; norm_num
  have hcent2420 : ((Fintype.card (GaloisField 2 (2 * 2)) : ℝ) - (Fintype.card F : ℝ) - 1) * 220 = 2420 := by
    change ((Fintype.card E : ℝ) - (Fintype.card F : ℝ) - 1) * 220 = 2420
    rw [hE, hF]; norm_num
  refine ⟨inferInstance, inferInstance, F, inferInstance, hE, hF, hblocks, hlines, horb, ?_⟩
  rcases hthm with ⟨h1, ⟨χ, hinv, hstr, hsupp, hrk, hes⟩, h3, ⟨χc, hc, hstrc, hsuppc, hesc⟩⟩
  rw [hmin220] at h1 hes h3 hesc
  rw [hcent2420] at h3 hesc
  exact ⟨h1, ⟨χ, hinv, hstr, hsupp, hrk, hes⟩, h3, ⟨χc, hc, hstrc, hsuppc, hesc⟩⟩

/-! ### 4. `v = 9, k = 3` at strength 1 (15 / 75) and strength 3 trace bounds (420 / 2100)
(Strength 2 is 60 / 300 above; these three correspond to distinct strength requirements.) -/

theorem sanity_v9_k3_strength1 :
    let hv : 3 + 2 ≤ Fintype.card (ZMod 9) := by rw [ZMod.card]; omega
    let D := stdCompData (X := ZMod 9) (k := 3) (by omega) hv
    (∀ χ, D.HasStrength 1 χ → (15 : ℝ) ≤ D.esize χ) ∧
    (∃ χ, D.HasStrength 1 χ ∧ D.esize χ = 15 ∧ ¬ IsCentral χ) ∧
    (∀ χ, D.HasStrength 1 χ → IsCentral χ → (75 : ℝ) ≤ D.esize χ) ∧
    (∃ χ, IsCentral χ ∧ D.HasStrength 1 χ ∧ D.esize χ = 75) := by
  intro hv D
  have hthm := theorem7_cyclic_partitions (v := 9) (k := 3) (by omega) ⟨3, rfl⟩ (by omega)
  have h15 : ((9 : ℕ) : ℝ) * (((9 : ℕ) : ℝ) - ((3 : ℕ) : ℝ) - 1) / ((3 : ℕ) : ℝ) = 15 := by norm_num
  have h75 : ((9 : ℕ) : ℝ) * (((9 : ℕ) : ℝ) - ((3 : ℕ) : ℝ) - 1) ^ 2 / ((3 : ℕ) : ℝ) = 75 := by norm_num
  rcases hthm with ⟨h1, ⟨χ, _, hstr, _, _, hes, hnc⟩, h3, ⟨χc, hcent, hstrc, _, hesc⟩⟩
  rw [h15] at h1 hes
  rw [h75] at h3 hesc
  exact ⟨h1, ⟨χ, hstr, hes, hnc (by omega)⟩, h3, ⟨χc, hcent, hstrc, hesc⟩⟩

theorem sanity_v9_k3_strength3_bounds :
    let hv : 3 + 2 ≤ Fintype.card (ZMod 9) := by rw [ZMod.card]; omega
    let D := stdCompData (X := ZMod 9) (k := 3) (by omega) hv
    (∀ χ, D.HasStrength 3 χ → (420 : ℝ) ≤ D.esize χ) ∧
    (∀ χ, D.HasStrength 3 χ → IsCentral χ → (2100 : ℝ) ≤ D.esize χ) ∧
    (∃ χ, IsCentral χ ∧ D.HasStrength 3 χ ∧ D.esize χ = 2100) := by
  intro hv D
  have h420 : (Fintype.card (Fin (Fintype.card (ZMod 9) - 3 - 1)) : ℝ) *
      R_t (Fintype.card (ZMod 9)) 3 3 = 420 := by
    rw [Fintype.card_fin, ZMod.card]; unfold R_t; norm_num [Nat.choose]
  have h2100 : ((Fintype.card (Fin (Fintype.card (ZMod 9) - 3 - 1)) : ℝ) ^ 2) *
      R_t (Fintype.card (ZMod 9)) 3 3 = 2100 := by
    rw [Fintype.card_fin, ZMod.card]; unfold R_t; norm_num [Nat.choose]
  refine ⟨fun χ hχ => h420 ▸ trace_bound_general D (by omega) hχ,
    fun χ hχ hc => h2100 ▸ trace_bound_central D (by omega) hχ hc, ?_⟩
  have hst : SteinerSystem (ZMod 9) 3 3 Finset.univ := by
    intro C
    rw [Finset.card_eq_one]
    refine ⟨C, ?_⟩
    ext B
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hsub; exact Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [C.2, B.2])).symm
    · rintro rfl; exact Finset.Subset.rfl
  have ⟨hc, hstr, _, hes⟩ :=
    central_of_steiner_hasStrength D (t := 3) (S := Finset.univ) (by omega) le_rfl hst (c := 1) zero_lt_one
  exact ⟨_, hc, hstr, by rw [hes, h2100]⟩

/-! ### 5. `v = 6, k = 3` strength 1 (4 / 8) and `q = 5, k = 2` strength 2 (20 / 40, Misawa Thm 8.3) -/

theorem sanity_v6_k3_strength1 :
    let hv : 3 + 2 ≤ Fintype.card (ZMod 6) := by rw [ZMod.card]; omega
    let D := stdCompData (X := ZMod 6) (k := 3) (by omega) hv
    (∀ χ, D.HasStrength 1 χ → (4 : ℝ) ≤ D.esize χ) ∧
    (∃ χ, D.HasStrength 1 χ ∧ D.esize χ = 4 ∧ ¬ IsCentral χ) ∧
    (∀ χ, D.HasStrength 1 χ → IsCentral χ → (8 : ℝ) ≤ D.esize χ) ∧
    (∃ χ, IsCentral χ ∧ D.HasStrength 1 χ ∧ D.esize χ = 8) := by
  intro hv D
  have hthm := theorem7_cyclic_partitions (v := 6) (k := 3) (by omega) ⟨2, rfl⟩ (by omega)
  have h4 : ((6 : ℕ) : ℝ) * (((6 : ℕ) : ℝ) - ((3 : ℕ) : ℝ) - 1) / ((3 : ℕ) : ℝ) = 4 := by norm_num
  have h8 : ((6 : ℕ) : ℝ) * (((6 : ℕ) : ℝ) - ((3 : ℕ) : ℝ) - 1) ^ 2 / ((3 : ℕ) : ℝ) = 8 := by norm_num
  rcases hthm with ⟨h1, ⟨χ, _, hstr, _, _, hes, hnc⟩, h3, ⟨χc, hcent, hstrc, _, hesc⟩⟩
  rw [h4] at h1 hes
  rw [h8] at h3 hesc
  exact ⟨h1, ⟨χ, hstr, hes, hnc (by omega)⟩, h3, ⟨χc, hcent, hstrc, hesc⟩⟩

theorem sanity_q5_k2_affine_two_point :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    let hv : 2 + 2 ≤ Fintype.card (ZMod 5) := by rw [ZMod.card]; omega
    let D := stdCompData (X := ZMod 5) (k := 2) (by omega) hv
    (∀ χ, D.HasStrength 2 χ → (20 : ℝ) ≤ D.esize χ) ∧
    (∃ χ, D.HasStrength 2 χ ∧ D.esize χ = 20 ∧ ¬ IsCentral χ) ∧
    (∀ χ, D.HasStrength 2 χ → IsCentral χ → (40 : ℝ) ≤ D.esize χ) ∧
    (∃ χ, IsCentral χ ∧ D.HasStrength 2 χ ∧ D.esize χ = 40) := by
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro hv D
  have hq : 5 ≤ Fintype.card (ZMod 5) := by rw [ZMod.card]
  have hthm := affine_two_point_design (E := ZMod 5) hq
  have h20 : (((Fintype.card (ZMod 5)).choose 2 : ℕ) : ℝ) * ((Fintype.card (ZMod 5) : ℝ) - 3) = 20 := by
    rw [ZMod.card]; norm_num [Nat.choose]
  have h40 : (((Fintype.card (ZMod 5)).choose 2 : ℕ) : ℝ) * ((Fintype.card (ZMod 5) : ℝ) - 3) ^ 2 = 40 := by
    rw [ZMod.card]; norm_num [Nat.choose]
  rcases hthm with ⟨h1, ⟨χ, _, hstr, _, hes, hnc⟩, h3, ⟨χc, hc, hstrc, hesc⟩⟩
  rw [h20] at h1 hes
  rw [h40] at h3 hesc
  exact ⟨h1, ⟨χ, hstr, hes, hnc⟩, h3, ⟨χc, hc, hstrc, hesc⟩⟩

end NumericalSanityChecks

/-! ### Axiom Audit (`#print axioms`) for All Target Theorems -/

#print axioms QuantumJohnson.avgOp_comp_eq_top
#print axioms QuantumJohnson.QJData.hasStrength_of_pointTransitive
#print axioms QuantumJohnson.trace_bound_general
#print axioms QuantumJohnson.trace_bound_general_eq_iff
#print axioms QuantumJohnson.trace_bound_central
#print axioms QuantumJohnson.trace_bound_central_eq_iff
#print axioms QuantumJohnson.central_of_steiner_hasStrength
#print axioms QuantumJohnson.exists_isotypicDecomp
#print axioms QuantumJohnson.commutant_iff_exists_blockDiagComm
#print axioms QuantumJohnson.theorem4_lower_bound
#print axioms QuantumJohnson.theorem4_attained
#print axioms QuantumJohnson.theorem4_minimizer_structure
#print axioms QuantumJohnson.theorem4_minimizer_equiv
#print axioms QuantumJohnson.proposition5_point_k_transitive
#print axioms QuantumJohnson.theorem7_cyclic_partitions
#print axioms QuantumJohnson.lemma8_subfield_lines
#print axioms QuantumJohnson.theorem9_subfield_lines
#print axioms QuantumJohnson.exists_unique_subfield_of_galoisField
#print axioms QuantumJohnson.affine_two_point_design
#print axioms QuantumJohnson.sanity_subfield_q9_r3
#print axioms QuantumJohnson.sanity_subfield_q16_r4
#print axioms QuantumJohnson.sanity_v9_k3_strength1
#print axioms QuantumJohnson.sanity_v9_k3_strength3_bounds
#print axioms QuantumJohnson.sanity_v6_k3_strength1
#print axioms QuantumJohnson.sanity_q5_k2_affine_two_point

end QuantumJohnson
