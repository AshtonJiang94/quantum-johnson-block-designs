import QuantumJohnson.SubfieldLines

open scoped Matrix BigOperators ComplexOrder

namespace QuantumJohnson

/-!
# §5. Affine Two-Point Designs (Paper lines 137–151, eq. 14)

For any finite field `E` of order `q ≥ 5`, in the standard complement quantum Johnson space
on `E` with `k = 2` (`d = q - 3`):
1. The unrestricted strength-2 minimum effective size is `C(q, 2) * (q - 3)`.
2. There exists an `AGL(1, E)`-invariant rank-one strength-2 design (supported on all `C(q, 2)`
   two-point blocks) attaining `C(q, 2) * (q - 3)`, noncentral since `d = q - 3 ≥ 2`.
3. The central strength-2 minimum is `C(q, 2) * (q - 3)²`, attained by constant scalar blocks.
   At `q = 5`, this reproduces Misawa's Theorem 8.3 example (`min = 20`, `central = 40`).
-/

section AffineTwoPoint

variable {E : Type*} [Field E] [Fintype E] [DecidableEq E]

/-- The base two-point block `B₀ = {0, 1} ⊆ E`. -/
def basePair (E : Type*) [Field E] [DecidableEq E] : Block E 2 :=
  ⟨{(0 : E), 1}, Finset.card_pair zero_ne_one⟩

/-- The involution `j(x) = 1 - x` in `AGL(1, E)` stabilizing `basePair E`. -/
def pairSwap (E : Type*) [Field E] : Equiv.Perm E :=
  agl1Elem E (-1) 1

omit [Fintype E] [DecidableEq E] in
lemma pairSwap_apply (x : E) : pairSwap E x = 1 - x := by
  change ((-1 : Eˣ) : E) * x + 1 = 1 - x
  simp [sub_eq_add_neg, add_comm]

omit [Fintype E] [DecidableEq E] in
lemma pairSwap_mem_AGL1 : pairSwap E ∈ AGL1 E :=
  ⟨-1, 1, rfl⟩

omit [Fintype E] [DecidableEq E] in
lemma pairSwap_inv : (pairSwap E)⁻¹ = pairSwap E := by
  ext x
  apply (pairSwap E).injective
  rw [show (pairSwap E) ((pairSwap E)⁻¹ x) = x from (pairSwap E).apply_symm_apply x,
    pairSwap_apply, pairSwap_apply]
  ring

omit [Fintype E] in
lemma pairSwap_smul_basePair : pairSwap E • basePair E = basePair E := by
  apply Subtype.ext; ext x
  rw [mem_perm_smul_block, pairSwap_inv]
  simp only [basePair, Finset.mem_insert, Finset.mem_singleton, pairSwap_apply]
  constructor
  · rintro (h | h)
    · right; linear_combination -h
    · left; linear_combination -h
  · rintro (rfl | rfl)
    · right; ring
    · left; ring

omit [Fintype E] in
/-- `AGL(1, E)` acts transitively on all two-point blocks `Block E 2`. -/
lemma AGL1_transitive_pairs (B : Block E 2) : ∃ g ∈ AGL1 E, g • basePair E = B := by
  obtain ⟨x, y, hxy, hBeq⟩ := Finset.card_eq_two.mp B.2
  let a : Eˣ := Units.mk0 (y - x) (sub_ne_zero.mpr (Ne.symm hxy))
  refine ⟨agl1Elem E a x, ⟨a, x, rfl⟩, ?_⟩
  apply Subtype.ext; ext z
  rw [perm_smul_block_val, Finset.mem_map, hBeq]
  simp only [basePair, Finset.mem_insert, Finset.mem_singleton, Equiv.coe_toEmbedding, agl1Elem_apply]
  constructor
  · rintro ⟨u, rfl | rfl, rfl⟩
    · left; change (y - x) * 0 + x = x; ring
    · right; change (y - x) * 1 + x = y; ring
  · rintro (hz | hz)
    · exact ⟨0, Or.inl rfl, by rw [hz]; change (y - x) * 0 + x = x; ring⟩
    · exact ⟨1, Or.inr rfl, by rw [hz]; change (y - x) * 1 + x = y; ring⟩

omit [Fintype E] in
/-- Exact characterization of the set stabilizer of `{0, 1}` in `AGL(1, E)`: `{1, j}`. -/
lemma AGL1_stab_basePair {g : Equiv.Perm E} (hg : g ∈ AGL1 E)
    (hstab : g • basePair E = basePair E) : g = 1 ∨ g = pairSwap E := by
  rcases hg with ⟨a, b, rfl⟩
  have h0 : agl1Elem E a b 0 ∈ (basePair E).1 := by
    rw [← hstab, perm_smul_block_val, Finset.mem_map]
    exact ⟨0, by simp [basePair], rfl⟩
  have h1 : agl1Elem E a b 1 ∈ (basePair E).1 := by
    rw [← hstab, perm_smul_block_val, Finset.mem_map]
    exact ⟨1, by simp [basePair], rfl⟩
  simp only [basePair, Finset.mem_insert, Finset.mem_singleton, agl1Elem_apply, mul_zero,
    zero_add, mul_one] at h0 h1
  rcases h0 with rfl | rfl
  · rcases h1 with h1 | h1
    · exfalso; rw [add_zero] at h1; exact a.ne_zero h1
    · left
      rw [add_zero] at h1
      ext x; simp [h1]
  · rcases h1 with h1 | h1
    · right
      have ha : (a : E) = -1 := by linear_combination h1
      ext x; rw [agl1Elem_apply, pairSwap_apply, ha]; ring
    · exfalso
      have ha : (a : E) = 0 := by linear_combination h1
      exact a.ne_zero ha

private lemma exists_pair_seed (hq : 5 ≤ Fintype.card E) :
    let hq_le : 2 + 2 ≤ Fintype.card E := by omega
    ∃ w : stdCompSubmodule (basePair E), w ≠ 0 ∧
      ∀ g ∈ AGL1 E, g • basePair E = basePair E →
        (stdCompU hq_le g (basePair E)).1 * stdCompProj hq_le (basePair E) w *
          star (stdCompU hq_le g (basePair E)).1 = stdCompProj hq_le (basePair E) w := by
  intro hq_le
  -- Find `x₀ ∈ E \ {0, 1}` with `x₀ ≠ 1 - x₀` (exists since `|E| ≥ 5` and `2x = 1` has ≤ 1 root).
  have hex : ∃ x₀ : E, x₀ ≠ 0 ∧ x₀ ≠ 1 ∧ x₀ ≠ 1 - x₀ := by
    let bad : Finset E := Finset.univ.filter (fun x : E => x = 0 ∨ x = 1 ∨ x = 1 - x)
    have hbad_le : bad.card ≤ 3 := by
      have hfix_le : (Finset.univ.filter (fun x : E => x = 1 - x)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro x hx y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        have h2 : (2 : E) * (x - y) = 0 := by linear_combination hx - hy
        by_cases h2z : (2 : E) = 0
        · exfalso
          have h10 : (1 : E) = 0 := by linear_combination -hx + x * h2z
          exact one_ne_zero h10
        · exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left h2z)
      have hsub : bad ⊆ ({(0 : E), 1} : Finset E) ∪ Finset.univ.filter (fun x : E => x = 1 - x) := by
        intro x hx
        simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        tauto
      calc
        bad.card ≤ (({(0 : E), 1} : Finset E) ∪ Finset.univ.filter (fun x : E => x = 1 - x)).card :=
          Finset.card_le_card hsub
        _ ≤ ({(0 : E), 1} : Finset E).card + (Finset.univ.filter (fun x : E => x = 1 - x)).card :=
          Finset.card_union_le _ _
        _ ≤ 2 + 1 := by rw [Finset.card_pair zero_ne_one]; omega
        _ = 3 := rfl
    have hlt : bad.card < (Finset.univ : Finset E).card := by
      rw [Finset.card_univ]; omega
    obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hx₀
    exact ⟨x₀, hx₀.1, hx₀.2.1, hx₀.2.2⟩
  obtain ⟨x₀, hx0, hx1, hxswap⟩ := hex
  have h1x0 : 1 - x₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
  have h1x1 : 1 - x₀ ≠ 1 := fun h => hx0 (by linear_combination -h)
  let wFun : E → ℂ := fun y =>
    if y = x₀ then 1 else if y = 1 - x₀ then -1 else 0
  have hw_zero : ∀ y ∈ (basePair E).1, wFun y = 0 := by
    intro y hy
    simp only [basePair, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> simp [wFun, hx0.symm, hx1.symm, h1x0.symm, h1x1.symm]
  have hw_sum : ∑ y : E, wFun y = 0 := by
    have hsub : ∑ y : E, wFun y = ∑ y ∈ ({x₀, 1 - x₀} : Finset E), wFun y := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
      simp [wFun, hy.1, hy.2]
    rw [hsub, Finset.sum_pair hxswap]
    simp [wFun, hxswap.symm]
  let w : stdCompSubmodule (basePair E) :=
    ⟨(WithLp.equiv 2 (E → ℂ)).symm wFun, hw_zero, hw_sum⟩
  have hw_ne : w ≠ 0 := by
    intro h0
    have h1 := congrFun (congrArg (fun z : stdCompSubmodule (basePair E) => (z.1 : E → ℂ)) h0) x₀
    change wFun x₀ = 0 at h1
    simp [wFun] at h1
  refine ⟨w, hw_ne, fun g hg hstab => ?_⟩
  rcases AGL1_stab_basePair hg hstab with rfl | rfl
  · simp [stdCompU_one]
  · rw [stdCompProj_transport]
    have hval : (stdCompTransport (pairSwap E) (basePair E) w).1 = ((-1 : ℂ) • w).1 := by
      ext y
      change wFun ((pairSwap E)⁻¹ y) = (-1 : ℂ) * wFun y
      rw [pairSwap_inv, pairSwap_apply]
      dsimp [wFun]
      by_cases hy1 : y = x₀
      · subst hy1
        rw [if_neg hxswap.symm, if_pos rfl, if_pos rfl]; ring
      · by_cases hy2 : y = 1 - x₀
        · subst hy2
          have h11 : 1 - (1 - x₀) = x₀ := by ring
          rw [h11, if_pos rfl, if_neg hxswap.symm, if_pos rfl]; ring
        · have h1y1 : 1 - y ≠ x₀ := fun h => hy2 (by linear_combination -h)
          have h1y2 : 1 - y ≠ 1 - x₀ := fun h => hy1 (by linear_combination -h)
          rw [if_neg h1y1, if_neg h1y2, if_neg hy1, if_neg hy2, mul_zero]
    have hgen : ∀ (B' : Block E 2) (hB : B' = basePair E) (z : stdCompSubmodule B'),
        z.1 = ((-1 : ℂ) • w).1 → stdCompProj hq_le B' z = stdCompProj hq_le (basePair E) w := by
      rintro _ rfl z hz
      have hzw : z = (-1 : ℂ) • w := Subtype.ext hz
      rw [hzw, stdCompProj_smul]; simp
    exact hgen (pairSwap E • basePair E) hstab (stdCompTransport (pairSwap E) (basePair E) w) hval

/-- **§5 Affine Two-Point Family (paper eq. 14, lines 145–151)**:
For every finite field `E` of order `q ≥ 5`, in the standard complement quantum Johnson space
on `E` with `k = 2` (`d = q - 3`):
1. Every strength-2 element satisfies `esize(χ) ≥ C(q, 2) * (q - 3)`.
2. There exists an `AGL(1, E)`-invariant rank-one strength-2 element (supported on all blocks,
   noncentral since `d ≥ 2`) attaining `C(q, 2) * (q - 3)`.
3. Every central strength-2 element satisfies `esize(χ) ≥ C(q, 2) * (q - 3)²`.
4. There exists a central strength-2 element attaining `C(q, 2) * (q - 3)²`. -/
theorem affine_two_point_design (hq : 5 ≤ Fintype.card E) :
    let q := Fintype.card E
    let hq_le : 2 + 2 ≤ q := by omega
    let D := stdCompData (X := E) (k := 2) (by omega) hq_le
    let minVal : ℝ := ((q.choose 2 : ℕ) : ℝ) * ((q : ℝ) - 3)
    let centMinVal : ℝ := ((q.choose 2 : ℕ) : ℝ) * ((q : ℝ) - 3) ^ 2
    (∀ χ : QJAlg E 2 (Fin (q - 2 - 1)), D.HasStrength 2 χ → minVal ≤ D.esize χ) ∧
    (∃ χ : QJAlg E 2 (Fin (q - 2 - 1)),
      (∀ g ∈ AGL1 E, D.act g χ = χ) ∧
      D.HasStrength 2 χ ∧
      (∀ B : Block E 2, (χ B).rank = 1) ∧
      D.esize χ = minVal ∧
      ¬ IsCentral χ) ∧
    (∀ χ : QJAlg E 2 (Fin (q - 2 - 1)), D.HasStrength 2 χ → IsCentral χ →
      centMinVal ≤ D.esize χ) ∧
    (∃ χ : QJAlg E 2 (Fin (q - 2 - 1)),
      IsCentral χ ∧ D.HasStrength 2 χ ∧ D.esize χ = centMinVal) := by
  classical
  intro q hq_le D minVal centMinVal
  have hdim_cast : (Fintype.card (Fin (q - 2 - 1)) : ℝ) = (q : ℝ) - 3 := by
    rw [Fintype.card_fin]
    have hsub : q - 2 - 1 = q - 3 := by omega
    rw [hsub, Nat.cast_sub (by omega : 3 ≤ q)]
    norm_num
  have hRt : R_t q 2 2 = (q.choose 2 : ℝ) := by
    unfold R_t; simp
  have hmin_eq : (Fintype.card (Fin (q - 2 - 1)) : ℝ) * R_t q 2 2 = minVal := by
    rw [hdim_cast, hRt]; dsimp [minVal]; ring
  have hcent_eq : ((Fintype.card (Fin (q - 2 - 1)) : ℝ) ^ 2) * R_t q 2 2 = centMinVal := by
    rw [hdim_cast, hRt]; dsimp [centMinVal]; ring
  have hpart1 : ∀ χ, D.HasStrength 2 χ → minVal ≤ D.esize χ := fun χ hχ => by
    rw [← hmin_eq]; exact trace_bound_general D (by omega : 1 ≤ 2) hχ
  have hpart3 : ∀ χ, D.HasStrength 2 χ → IsCentral χ → centMinVal ≤ D.esize χ := fun χ hχ hc => by
    rw [← hcent_eq]; exact trace_bound_central D (by omega : 1 ≤ 2) hχ hc
  have hsteiner_univ : SteinerSystem E 2 2 (Finset.univ : Finset (Block E 2)) := by
    intro C
    rw [Finset.card_eq_one]
    refine ⟨C, ?_⟩
    ext B
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hsub
      exact Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [C.2, B.2])).symm
    · rintro rfl; exact Finset.Subset.rfl
  have hpart4 : ∃ χ, IsCentral χ ∧ D.HasStrength 2 χ ∧ D.esize χ = centMinVal := by
    have ⟨hcent_c, hstr_c, _, hes_c⟩ :=
      central_of_steiner_hasStrength D (t := 2) (S := Finset.univ) (by omega) (by omega)
        hsteiner_univ (c := 1) zero_lt_one
    exact ⟨_, hcent_c, hstr_c, by rw [hes_c, hcent_eq]⟩
  obtain ⟨w, hw_ne, hw_stab⟩ := exists_pair_seed hq
  let P₀ := stdCompProj hq_le (basePair E) w
  let χ : QJAlg E 2 (Fin (q - 2 - 1)) := fun B =>
    let g := Classical.choose (AGL1_transitive_pairs B)
    (D.U g (basePair E)).1 * P₀ * star (D.U g (basePair E)).1
  have hχ_eq : ∀ g : AGL1 E,
      χ (g.1 • basePair E) = (D.U g.1 (basePair E)).1 * P₀ * star (D.U g.1 (basePair E)).1 := by
    intro g
    dsimp [χ]
    set g₁ := Classical.choose (AGL1_transitive_pairs (g.1 • basePair E))
    have hg₁ := Classical.choose_spec (AGL1_transitive_pairs (g.1 • basePair E))
    have hh_mem : g.1⁻¹ * g₁ ∈ AGL1 E := (AGL1 E).mul_mem ((AGL1 E).inv_mem g.2) hg₁.1
    have hh_stab : (g.1⁻¹ * g₁) • basePair E = basePair E := by
      rw [mul_smul, hg₁.2, inv_smul_smul]
    have hg₁_eq : g₁ = g.1 * (g.1⁻¹ * g₁) := by group
    rw [hg₁_eq, D.U_mul, hh_stab]
    simp only [Submonoid.coe_mul, star_mul, Matrix.mul_assoc]
    have hw' : (D.U (g.1⁻¹ * g₁) (basePair E)).1 * P₀ * star (D.U (g.1⁻¹ * g₁) (basePair E)).1 = P₀ :=
      hw_stab (g.1⁻¹ * g₁) hh_mem hh_stab
    calc
      (D.U g.1 (basePair E)).1 * ((D.U (g.1⁻¹ * g₁) (basePair E)).1 *
          (P₀ * (star (D.U (g.1⁻¹ * g₁) (basePair E)).1 * star (D.U g.1 (basePair E)).1)))
          = (D.U g.1 (basePair E)).1 *
              ((D.U (g.1⁻¹ * g₁) (basePair E)).1 * P₀ * star (D.U (g.1⁻¹ * g₁) (basePair E)).1) *
              star (D.U g.1 (basePair E)).1 := by simp only [Matrix.mul_assoc]
      _ = (D.U g.1 (basePair E)).1 * P₀ * star (D.U g.1 (basePair E)).1 := by rw [hw']
      _ = (D.U g.1 (basePair E)).1 * (P₀ * star (D.U g.1 (basePair E)).1) := by rw [Matrix.mul_assoc]
  have hχ_inv : ∀ g ∈ AGL1 E, D.act g χ = χ := by
    intro g hg
    funext B
    obtain ⟨g₀, hg₀, rfl⟩ := AGL1_transitive_pairs B
    have hB' : g⁻¹ • (g₀ • basePair E) = (g⁻¹ * g₀) • basePair E := (mul_smul _ _ _).symm
    dsimp [QJData.act]
    rw [hB', hχ_eq ⟨g⁻¹ * g₀, (AGL1 E).mul_mem ((AGL1 E).inv_mem hg) hg₀⟩, hχ_eq ⟨g₀, hg₀⟩]
    have hU : D.U g ((g⁻¹ * g₀) • basePair E) * D.U (g⁻¹ * g₀) (basePair E) = D.U g₀ (basePair E) := by
      rw [← D.U_mul]; congr 1; group
    calc
      (D.U g ((g⁻¹ * g₀) • basePair E)).1 *
          ((D.U (g⁻¹ * g₀) (basePair E)).1 * P₀ * star (D.U (g⁻¹ * g₀) (basePair E)).1) *
          star (D.U g ((g⁻¹ * g₀) • basePair E)).1
          = (D.U g ((g⁻¹ * g₀) • basePair E) * D.U (g⁻¹ * g₀) (basePair E)).1 * P₀ *
              star (D.U g ((g⁻¹ * g₀) • basePair E) * D.U (g⁻¹ * g₀) (basePair E)).1 := by
            simp only [Submonoid.coe_mul, star_mul, Matrix.mul_assoc]
      _ = (D.U g₀ (basePair E)).1 * P₀ * star (D.U g₀ (basePair E)).1 := by rw [hU]
  have hP₀_pos : P₀.PosSemidef := stdCompProj_posSemidef hq_le (basePair E) w
  have hP₀_ne : P₀ ≠ 0 := stdCompProj_ne_zero hq_le (basePair E) hw_ne
  have hP₀_rank : P₀.rank = 1 := stdCompProj_rank hq_le (basePair E) hw_ne
  have hP₀_trpos : 0 < P₀.trace.re := (posSemidef_trace_re_pos_iff hP₀_pos).mpr hP₀_ne
  have hχ_pos : D.IsPosNonzero χ := by
    refine ⟨fun B => ?_, ?_⟩
    · obtain ⟨g, hg, rfl⟩ := AGL1_transitive_pairs B
      rw [hχ_eq ⟨g, hg⟩]; exact posSemidef_conj_unitary hP₀_pos _
    · intro h0
      have h1 : χ (basePair E) = P₀ := by simpa [D.U_one] using hχ_eq 1
      exact hP₀_ne (h1.symm.trans (congrFun h0 (basePair E)))
  have hχ_str : D.HasStrength 2 χ :=
    D.hasStrength_of_pointTransitive le_rfl (isPointTransitive_AGL1_two E) hχ_pos hχ_inv
  have hχ_supp : support χ = Finset.univ := by
    ext B
    simp only [mem_support, Finset.mem_univ, iff_true]
    obtain ⟨g, hg, rfl⟩ := AGL1_transitive_pairs B
    rw [hχ_eq ⟨g, hg⟩]
    intro h0
    have htr : P₀.trace = 0 := by
      rw [← trace_conj_unitary (D.U g (basePair E)) P₀, h0, Matrix.trace_zero]
    exact hP₀_ne ((posSemidef_eq_zero_iff_trace_re_eq_zero hP₀_pos).mpr (by simp [htr]))
  have hχ_rank_all : ∀ B : Block E 2, (χ B).rank = 1 := fun B => by
    obtain ⟨g, hg, rfl⟩ := AGL1_transitive_pairs B
    rw [hχ_eq ⟨g, hg⟩, rank_conj_unitary, hP₀_rank]
  have hχ_trace : ∀ B ∈ support χ, (χ B).trace.re = P₀.trace.re := fun B _ => by
    obtain ⟨g, hg, rfl⟩ := AGL1_transitive_pairs B
    rw [hχ_eq ⟨g, hg⟩, trace_conj_unitary]
  have hχ_esize : D.esize χ = minVal := by
    rw [← hmin_eq, trace_bound_general_eq_iff D (by omega : 1 ≤ 2) hχ_str]
    exact ⟨⟨P₀.trace.re, hP₀_trpos, hχ_trace⟩, fun B _ => hχ_rank_all B, hχ_supp ▸ hsteiner_univ⟩
  have hχ_noncent : ¬ IsCentral χ := by
    intro hc
    obtain ⟨c, hcb⟩ := hc (basePair E)
    have hB0_ne : χ (basePair E) ≠ 0 := mem_support.mp (by rw [hχ_supp]; exact Finset.mem_univ _)
    have hc0 : c ≠ 0 := fun h0 => hB0_ne (by simp [hcb, h0])
    have hunit : IsUnit (c • (1 : Matrix (Fin (q - 2 - 1)) (Fin (q - 2 - 1)) ℂ)).det := by
      rw [Matrix.det_smul, Matrix.det_one, mul_one]
      exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ hc0)
    have hfull : (χ (basePair E)).rank = q - 2 - 1 := by
      rw [hcb]
      have h1 := Matrix.rank_mul_eq_right_of_isUnit_det
        (c • (1 : Matrix (Fin (q - 2 - 1)) (Fin (q - 2 - 1)) ℂ))
        (1 : Matrix (Fin (q - 2 - 1)) (Fin (q - 2 - 1)) ℂ) hunit
      rw [Matrix.mul_one] at h1
      have h2 : (1 : Matrix (Fin (q - 2 - 1)) (Fin (q - 2 - 1)) ℂ).rank = q - 2 - 1 := by
        rw [Matrix.rank]
        have hr : LinearMap.range (Matrix.mulVecLin (1 : Matrix (Fin (q - 2 - 1)) (Fin (q - 2 - 1)) ℂ)) = ⊤ :=
          LinearMap.range_eq_top.mpr fun v => ⟨v, Matrix.one_mulVec v⟩
        rw [hr, finrank_top, Module.finrank_pi, Fintype.card_fin]
      omega
    have hr1 := hχ_rank_all (basePair E)
    omega
  exact ⟨hpart1, ⟨χ, hχ_inv, hχ_str, hχ_rank_all, hχ_esize, hχ_noncent⟩, hpart3, hpart4⟩

end AffineTwoPoint

end QuantumJohnson
