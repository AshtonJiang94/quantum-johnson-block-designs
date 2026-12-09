import QuantumJohnson.Defs

open scoped Matrix BigOperators ComplexOrder

namespace QuantumJohnson

/-!
# §3. General Trace Bound and Steiner Equality Supports (Theorem 3)

Formalizes §3 of the paper:
- `R_t v k t = \binom{v}{t} / \binom{k}{t}`
- `SteinerSystem X t k S`: every `t`-element subset of `X` lies in a unique block `B ∈ S`.
- Incidence sum identity (eq. 5): `∑_{B ⊇ C} Tr(χ_B) = S / R_t`.
- **Theorem 3 (general)**: `esize(χ) ≥ d R_t`, with equality iff all nonzero blocks have
  a common trace, rank one, and Steiner `t-(v,k,1)` support.
- **Theorem 3 (central)** + **converse (Misawa Prop. 7.4)**: `esize(χ) ≥ d² R_t` for central
  strength-`t` elements, with equality iff constant positive scalar identity blocks on a
  Steiner `t-(v,k,1)` support, and conversely every such element has strength `t`.
-/

section Combinatorics

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The Steiner ratio `R_t = \binom{v}{t} / \binom{k}{t}` (paper §3, line 61). -/
noncomputable def R_t (v k t : ℕ) : ℝ :=
  (v.choose t : ℝ) / (k.choose t : ℝ)

lemma R_t_pos {v k t : ℕ} (htk : t ≤ k) (hkv : k ≤ v) : 0 < R_t v k t := by
  unfold R_t
  exact div_pos (Nat.cast_pos.mpr (Nat.choose_pos (htk.trans hkv)))
    (Nat.cast_pos.mpr (Nat.choose_pos htk))

/-- A Steiner `t-(v, k, 1)` system on `X`: a family `S` of `k`-element blocks such that every
`t`-element subset `C ⊆ X` is contained in a unique block `B ∈ S`. -/
def SteinerSystem (X : Type*) [Fintype X] [DecidableEq X] (t k : ℕ)
    (S : Finset (Block X k)) : Prop :=
  ∀ C : Block X t, (S.filter (fun B => C.1 ⊆ B.1)).card = 1

/-- Number of `k`-element blocks containing a fixed subset `D` (with `|D| ≤ k`) and disjoint
from a disjoint subset `E` is `\binom{v - |D| - |E|}{k - |D|}`. -/
lemma card_blocks_superset_disjoint {k : ℕ} (D E : Finset X) (hDE : Disjoint D E)
    (hDk : D.card ≤ k) :
    (Finset.univ.filter (fun B : Block X k => D ⊆ B.1 ∧ Disjoint B.1 E)).card =
      (Fintype.card X - D.card - E.card).choose (k - D.card) := by
  let rest : Finset X := Finset.univ \ (D ∪ E)
  have hrest_card : rest.card = Fintype.card X - D.card - E.card := by
    rw [Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ,
      Finset.card_union_of_disjoint hDE, Nat.sub_sub]
  let e : { B : Block X k // D ⊆ B.1 ∧ Disjoint B.1 E } ≃
      Finset.powersetCard (k - D.card) rest :=
    { toFun := fun ⟨B, hDB, hBE⟩ =>
        ⟨B.1 \ D, Finset.mem_powersetCard.mpr ⟨by
          intro x hx
          rw [Finset.mem_sdiff] at hx
          rw [Finset.mem_sdiff, Finset.mem_union]
          refine ⟨Finset.mem_univ x, ?_⟩
          rintro (hxD | hxE)
          · exact hx.2 hxD
          · exact Finset.disjoint_left.mp hBE hx.1 hxE,
          by rw [Finset.card_sdiff hDB, B.2]⟩⟩
      invFun := fun ⟨A, hA⟩ => by
        have hAsub : A ⊆ rest := (Finset.mem_powersetCard.mp hA).1
        have hAcard : A.card = k - D.card := (Finset.mem_powersetCard.mp hA).2
        have hdisjD : Disjoint A D := Finset.disjoint_left.mpr fun x hxA hxD => by
          have hx := hAsub hxA
          simp [rest, hxD] at hx
        have hdisjE : Disjoint A E := Finset.disjoint_left.mpr fun x hxA hxE => by
          have hx := hAsub hxA
          simp [rest, hxE] at hx
        refine ⟨⟨A ∪ D, ?_⟩, Finset.subset_union_right, Finset.disjoint_union_left.mpr ⟨hdisjE, hDE⟩⟩
        rw [Finset.card_union_of_disjoint hdisjD, hAcard]
        omega
      left_inv := fun ⟨B, hDB, _⟩ => by
        apply Subtype.ext
        apply Subtype.ext
        exact Finset.sdiff_union_of_subset hDB
      right_inv := fun ⟨A, hA⟩ => by
        have hAsub : A ⊆ rest := (Finset.mem_powersetCard.mp hA).1
        have hdisjD : Disjoint A D := Finset.disjoint_left.mpr fun x hxA hxD => by
          have hx := hAsub hxA
          simp [rest, hxD] at hx
        apply Subtype.ext
        exact Finset.union_sdiff_cancel_right hdisjD }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_coe,
    Finset.card_powersetCard, hrest_card]

/-- Number of `k`-element blocks containing a fixed `t`-element subset `C` is `\binom{v-t}{k-t}`. -/
lemma card_blocks_containing {t k : ℕ} (C : Block X t) (htk : t ≤ k) :
    (Finset.univ.filter (fun B : Block X k => C.1 ⊆ B.1)).card =
      (Fintype.card X - t).choose (k - t) := by
  have h := card_blocks_superset_disjoint (X := X) (k := k) C.1 ∅ (Finset.disjoint_empty_right _)
    (by rw [C.2]; exact htk)
  simpa [C.2] using h

/-- Double-counting / binomial identity: `\binom{v-t}{k-t} / \binom{v}{k} = 1 / R_t(v, k, t)`. -/
lemma choose_sub_div_choose {v k t : ℕ} (htk : t ≤ k) (hkv : k ≤ v) :
    ((v - t).choose (k - t) : ℝ) / (v.choose k : ℝ) = 1 / R_t v k t := by
  unfold R_t
  have hmul : v.choose k * k.choose t = v.choose t * (v - t).choose (k - t) :=
    Nat.choose_mul hkv htk
  have hmulR : (v.choose k : ℝ) * (k.choose t : ℝ) =
      (v.choose t : ℝ) * ((v - t).choose (k - t) : ℝ) := by
    exact_mod_cast hmul
  have hvk : (v.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos hkv))
  have hkt : (k.choose t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos htk))
  have hvt : (v.choose t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos (htk.trans hkv)))
  field_simp [hvk, hkt, hvt]
  linarith

omit [Fintype X] [DecidableEq X] in
/-- For `B : Block X k` and `t ≤ k`, there exists a `t`-subset `C : Block X t` with `C ⊆ B`. -/
lemma exists_subblock {k t : ℕ} (htk : t ≤ k) (B : Block X k) :
    ∃ C : Block X t, C.1 ⊆ B.1 := by
  have hle : t ≤ B.1.card := by rw [B.2]; exact htk
  obtain ⟨s, hsB, hscard⟩ := Finset.exists_subset_card_eq hle
  exact ⟨⟨s, hscard⟩, hsB⟩

end Combinatorics

section SupportAndCentral

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {k : ℕ}
variable {ι : Type*} [Fintype ι]

/-- Support of `χ ∈ 𝒜`: the blocks `B` where `χ_B ≠ 0`. -/
noncomputable def support {ι : Type*} [Fintype ι] [DecidableEq ι] (χ : QJAlg X k ι) :
    Finset (Block X k) := by
  classical
  exact Finset.univ.filter (fun B => χ B ≠ 0)

lemma mem_support {ι : Type*} [Fintype ι] [DecidableEq ι] {χ : QJAlg X k ι} {B : Block X k} :
    B ∈ support χ ↔ χ B ≠ 0 := by
  classical
  simp [support]

/-- Central elements of `𝒜`: every block is a complex scalar multiple of the identity matrix. -/
def IsCentral {ι : Type*} [Fintype ι] [DecidableEq ι] (χ : QJAlg X k ι) : Prop :=
  ∀ B : Block X k, ∃ c : ℂ, χ B = c • (1 : Matrix ι ι ℂ)

end SupportAndCentral

section Theorem3

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {k : ℕ}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (D : QJData X k ι)

/-- **Incidence sum identity (eq. 5)**: For any strength-`t` element `χ` and `t`-subset `C`,
`∑_{B ⊇ C} Tr(χ_B) = (∑_B Tr(χ_B)) / R_t`. -/
theorem incidence_sum_eq {t : ℕ} {χ : QJAlg X k ι} (hχ : D.HasStrength t χ) (C : Block X t) :
    ∑ B ∈ Finset.univ.filter (fun B : Block X k => C.1 ⊆ B.1), (χ B).trace.re =
      (∑ B : Block X k, (χ B).trace.re) / R_t (Fintype.card X) k t := by
  classical
  have htk : t ≤ k := hχ.2.1
  have hkv : k ≤ Fintype.card X := by have := D.hk_le; omega
  -- Step 1: For `g ∈ H_C`, `C ⊆ g⁻¹ • B ↔ C ⊆ B`.
  have hsub_inv : ∀ (g : pointwiseStab X C.1) (B : Block X k),
      C.1 ⊆ (g.1⁻¹ • B).1 ↔ C.1 ⊆ B.1 := by
    intro g B
    constructor
    · intro h c hc
      have h1 := h hc
      rw [mem_perm_smul_block, inv_inv] at h1
      rwa [g.2 c hc] at h1
    · intro h c hc
      rw [mem_perm_smul_block, inv_inv, g.2 c hc]
      exact h hc
  -- Step 2: Sum of traces over `B ⊇ C` is `H_C`-invariant.
  have hact_sum : ∀ g : pointwiseStab X C.1,
      ∑ B ∈ Finset.univ.filter (fun B : Block X k => C.1 ⊆ B.1), (D.act g.1 χ B).trace =
        ∑ B ∈ Finset.univ.filter (fun B : Block X k => C.1 ⊆ B.1), (χ B).trace := by
    intro g
    simp_rw [QJData.act, trace_conj_unitary]
    refine Finset.sum_bij (fun B _ => g.1⁻¹ • B) ?_ ?_ ?_ ?_
    · intro B hB
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢
      exact (hsub_inv g B).mpr hB
    · intro B₁ _ B₂ _ heq
      exact inv_smul_eq_iff.mp heq ▸ by simp
    · intro B hB
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
      refine ⟨g.1 • B, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hB' : C.1 ⊆ (g.1⁻¹ • (g.1 • B)).1 := by simpa using hB
      exact (hsub_inv g (g.1 • B)).mp hB'
    · intro _ _; rfl
  -- Step 3: Average over `H_C` and apply strength `t`.
  have havg_sum :
      ∑ B ∈ Finset.univ.filter (fun B : Block X k => C.1 ⊆ B.1),
        (D.avg (pointwiseStab X C.1) χ B).trace =
      ∑ B ∈ Finset.univ.filter (fun B : Block X k => C.1 ⊆ B.1), (χ B).trace := by
    simp_rw [D.avg_apply, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [hact_sum]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard0 : (Fintype.card (pointwiseStab X C.1) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hcard0]
  -- Step 4: Evaluate LHS using `P_{H_C} χ = (h χ / h 1) • 1`.
  have hstr := hχ.2.2 C
  rw [hstr] at havg_sum
  have hlhs :
      ∑ B ∈ Finset.univ.filter (fun B : Block X k => C.1 ⊆ B.1),
        (((D.h χ / D.h (1 : QJAlg X k ι)) • (1 : QJAlg X k ι)) B).trace =
      (((Fintype.card X - t).choose (k - t) : ℂ) / ((Fintype.card X).choose k : ℂ)) *
        ∑ B : Block X k, (χ B).trace := by
    have hterm : ∀ B : Block X k,
        (((D.h χ / D.h (1 : QJAlg X k ι)) • (1 : QJAlg X k ι)) B).trace =
        (D.h χ / D.h (1 : QJAlg X k ι)) * (Fintype.card ι : ℂ) := by
      intro B
      change ((D.h χ / D.h (1 : QJAlg X k ι)) • (1 : Matrix ι ι ℂ)).trace = _
      rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
    simp_rw [hterm, Finset.sum_const, card_blocks_containing C htk, nsmul_eq_mul]
    rw [D.h_one, D.numBlocks_eq]
    unfold QJData.h
    have hd0 : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt D.hd_pos)
    have hM0 : ((Fintype.card X).choose k : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos hkv))
    field_simp [hd0, hM0]
    ring
  rw [hlhs] at havg_sum
  -- Step 5: Take real parts and apply `choose_sub_div_choose`.
  have hre := congrArg Complex.re havg_sum.symm
  have hpos_sum : (∑ B : Block X k, (χ B).trace) = ((∑ B : Block X k, (χ B).trace.re : ℝ) : ℂ) := by
    push_cast
    exact Finset.sum_congr rfl fun B _ => posSemidef_trace_eq_ofReal_re (hχ.1.1 B)
  have hpos_sub : (∑ B ∈ Finset.univ.filter (fun B : Block X k => C.1 ⊆ B.1), (χ B).trace) =
      ((∑ B ∈ Finset.univ.filter (fun B : Block X k => C.1 ⊆ B.1), (χ B).trace.re : ℝ) : ℂ) := by
    push_cast
    exact Finset.sum_congr rfl fun B _ => posSemidef_trace_eq_ofReal_re (hχ.1.1 B)
  rw [hpos_sub, hpos_sum] at hre
  have hrat : ((((Fintype.card X - t).choose (k - t) : ℂ) / ((Fintype.card X).choose k : ℂ)) *
      ((∑ B : Block X k, (χ B).trace.re : ℝ) : ℂ)).re =
      (((Fintype.card X - t).choose (k - t) : ℝ) / ((Fintype.card X).choose k : ℝ)) *
        (∑ B : Block X k, (χ B).trace.re) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hrat, Complex.ofReal_re, choose_sub_div_choose htk hkv] at hre
  simpa [div_eq_mul_inv, mul_comm] using hre

/-- Every block trace is bounded by `S / R_t` (paper line 77). -/
lemma block_trace_le_total_div_R_t {t : ℕ} {χ : QJAlg X k ι}
    (hχ : D.HasStrength t χ) (B : Block X k) :
    (χ B).trace.re ≤ (∑ B' : Block X k, (χ B').trace.re) / R_t (Fintype.card X) k t := by
  obtain ⟨C, hCB⟩ := exists_subblock hχ.2.1 B
  rw [← incidence_sum_eq D hχ C]
  exact Finset.single_le_sum (f := fun B' : Block X k => (χ B').trace.re)
    (fun B' _ => posSemidef_trace_re_nonneg (hχ.1.1 B'))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ B, hCB⟩)

lemma sum_trace_re_pos {χ : QJAlg X k ι} (hχ : D.IsPosNonzero χ) :
    0 < ∑ B : Block X k, (χ B).trace.re := by
  obtain ⟨B₀, hB₀⟩ := Function.ne_iff.mp hχ.2
  exact Finset.sum_pos' (fun B _ => posSemidef_trace_re_nonneg (hχ.1 B))
    ⟨B₀, Finset.mem_univ B₀, (posSemidef_trace_re_pos_iff (hχ.1 B₀)).mpr hB₀⟩

lemma sum_trace_sq_re_pos {χ : QJAlg X k ι} (hχ : D.IsPosNonzero χ) :
    0 < ∑ B : Block X k, (χ B * χ B).trace.re := by
  obtain ⟨B₀, hB₀⟩ := Function.ne_iff.mp hχ.2
  exact Finset.sum_pos' (fun B _ => posSemidef_trace_sq_re_nonneg (hχ.1 B))
    ⟨B₀, Finset.mem_univ B₀, (posSemidef_trace_sq_re_pos_iff (hχ.1 B₀)).mpr hB₀⟩

/-- **Theorem 3 (general lower bound, eq. 4)**: Every nonzero positive strength-`t` element
(`1 ≤ t ≤ k`) satisfies `esize(χ) ≥ d R_t`. -/
theorem trace_bound_general {t : ℕ} {χ : QJAlg X k ι}
    (_ht : 1 ≤ t) (hχ : D.HasStrength t χ) :
    (Fintype.card ι : ℝ) * R_t (Fintype.card X) k t ≤ D.esize χ := by
  have htk : t ≤ k := hχ.2.1
  have hkv : k ≤ Fintype.card X := by have := D.hk_le; omega
  have hRpos : 0 < R_t (Fintype.card X) k t := R_t_pos htk hkv
  set S : ℝ := ∑ B : Block X k, (χ B).trace.re
  have hPpos : 0 < ∑ B : Block X k, (χ B * χ B).trace.re := sum_trace_sq_re_pos D hχ.1
  have hsum_sq_le : ∑ B : Block X k, (χ B * χ B).trace.re ≤ S ^ 2 / R_t (Fintype.card X) k t := by
    calc
      ∑ B : Block X k, (χ B * χ B).trace.re
          ≤ ∑ B : Block X k, ((χ B).trace.re) ^ 2 :=
            Finset.sum_le_sum fun B _ => posSemidef_trace_sq_re_le_sq_trace_re (hχ.1.1 B)
      _ ≤ ∑ B : Block X k, (S / R_t (Fintype.card X) k t) * (χ B).trace.re := by
            refine Finset.sum_le_sum fun B _ => ?_
            rw [sq]
            exact mul_le_mul_of_nonneg_right (block_trace_le_total_div_R_t D hχ B)
              (posSemidef_trace_re_nonneg (hχ.1.1 B))
      _ = (S / R_t (Fintype.card X) k t) * S := by rw [← Finset.mul_sum]
      _ = S ^ 2 / R_t (Fintype.card X) k t := by ring
  rw [D.esize_eq_dim_mul, le_div_iff₀ hPpos]
  have hd_nonneg : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have h1 : (Fintype.card ι : ℝ) * R_t (Fintype.card X) k t * ∑ B : Block X k, (χ B * χ B).trace.re ≤
      (Fintype.card ι : ℝ) * R_t (Fintype.card X) k t * (S ^ 2 / R_t (Fintype.card X) k t) :=
    mul_le_mul_of_nonneg_left hsum_sq_le (mul_nonneg hd_nonneg (le_of_lt hRpos))
  have h2 : (Fintype.card ι : ℝ) * R_t (Fintype.card X) k t * (S ^ 2 / R_t (Fintype.card X) k t) =
      (Fintype.card ι : ℝ) * S ^ 2 := by
    have hRne : R_t (Fintype.card X) k t ≠ 0 := ne_of_gt hRpos
    field_simp [hRne]
    ring
  linarith

/-- **Theorem 3 (general equality characterization, paper lines 68 & 84)**:
Within strength-`t` elements (`1 ≤ t ≤ k`), `esize(χ) = d R_t` iff all nonzero blocks have a
common positive trace, have rank one, and their support is a Steiner `t-(v, k, 1)` system. -/
theorem trace_bound_general_eq_iff {t : ℕ} {χ : QJAlg X k ι}
    (_ht : 1 ≤ t) (hχ : D.HasStrength t χ) :
    D.esize χ = (Fintype.card ι : ℝ) * R_t (Fintype.card X) k t ↔
      (∃ c : ℝ, 0 < c ∧ ∀ B ∈ support χ, (χ B).trace.re = c) ∧
      (∀ B ∈ support χ, (χ B).rank = 1) ∧
      SteinerSystem X t k (support χ) := by
  classical
  have htk : t ≤ k := hχ.2.1
  have hkv : k ≤ Fintype.card X := by have := D.hk_le; omega
  have hRpos : 0 < R_t (Fintype.card X) k t := R_t_pos htk hkv
  have hRne : R_t (Fintype.card X) k t ≠ 0 := ne_of_gt hRpos
  have hdpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr D.hd_pos
  set S : ℝ := ∑ B : Block X k, (χ B).trace.re
  have hSpos : 0 < S := sum_trace_re_pos D hχ.1
  have hPpos : 0 < ∑ B : Block X k, (χ B * χ B).trace.re := sum_trace_sq_re_pos D hχ.1
  constructor
  · intro heq
    rw [D.esize_eq_dim_mul, div_eq_iff (ne_of_gt hPpos)] at heq
    have hsum_eq : ∑ B : Block X k, (χ B * χ B).trace.re = S ^ 2 / R_t (Fintype.card X) k t := by
      apply mul_left_cancel₀ (mul_ne_zero (ne_of_gt hdpos) hRne)
      have h1 : (Fintype.card ι : ℝ) * R_t (Fintype.card X) k t * (S ^ 2 / R_t (Fintype.card X) k t) =
          (Fintype.card ι : ℝ) * S ^ 2 := by field_simp [hRne]; ring
      linarith
    have hle1 : ∑ B : Block X k, (χ B * χ B).trace.re ≤ ∑ B : Block X k, ((χ B).trace.re) ^ 2 :=
      Finset.sum_le_sum fun B _ => posSemidef_trace_sq_re_le_sq_trace_re (hχ.1.1 B)
    have hle2 : ∑ B : Block X k, ((χ B).trace.re) ^ 2 ≤
        ∑ B : Block X k, (S / R_t (Fintype.card X) k t) * (χ B).trace.re := by
      refine Finset.sum_le_sum fun B _ => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (block_trace_le_total_div_R_t D hχ B)
        (posSemidef_trace_re_nonneg (hχ.1.1 B))
    have hsum_rhs : ∑ B : Block X k, (S / R_t (Fintype.card X) k t) * (χ B).trace.re =
        S ^ 2 / R_t (Fintype.card X) k t := by
      rw [← Finset.mul_sum]; ring
    have heq1 : ∑ B : Block X k, (χ B * χ B).trace.re = ∑ B : Block X k, ((χ B).trace.re) ^ 2 := by
      linarith
    have heq2 : ∑ B : Block X k, ((χ B).trace.re) ^ 2 =
        ∑ B : Block X k, (S / R_t (Fintype.card X) k t) * (χ B).trace.re := by
      linarith
    have hterm1 : ∀ B : Block X k, (χ B * χ B).trace.re = ((χ B).trace.re) ^ 2 := by
      have h := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
        (f := fun B : Block X k => (χ B * χ B).trace.re)
        (g := fun B : Block X k => ((χ B).trace.re) ^ 2)
        (fun B _ => posSemidef_trace_sq_re_le_sq_trace_re (hχ.1.1 B))).mp heq1
      exact fun B => h B (Finset.mem_univ B)
    have hterm2 : ∀ B : Block X k, ((χ B).trace.re) ^ 2 =
        (S / R_t (Fintype.card X) k t) * (χ B).trace.re := by
      have h := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
        (f := fun B : Block X k => ((χ B).trace.re) ^ 2)
        (g := fun B : Block X k => (S / R_t (Fintype.card X) k t) * (χ B).trace.re)
        (fun B _ => by
          dsimp only
          rw [sq]
          exact mul_le_mul_of_nonneg_right (block_trace_le_total_div_R_t D hχ B)
            (posSemidef_trace_re_nonneg (hχ.1.1 B)))).mp heq2
      exact fun B => h B (Finset.mem_univ B)
    have hcommon : ∀ B ∈ support χ, (χ B).trace.re = S / R_t (Fintype.card X) k t := by
      intro B hB
      have hne : χ B ≠ 0 := mem_support.mp hB
      have htrpos : 0 < (χ B).trace.re := (posSemidef_trace_re_pos_iff (hχ.1.1 B)).mpr hne
      have h := hterm2 B
      rw [sq] at h
      exact mul_right_cancel₀ (ne_of_gt htrpos) h
    refine ⟨⟨S / R_t (Fintype.card X) k t, div_pos hSpos hRpos, hcommon⟩, ?_, ?_⟩
    · intro B hB
      exact (posSemidef_trace_sq_re_eq_sq_trace_re_iff (hχ.1.1 B) (mem_support.mp hB)).mp (hterm1 B)
    · intro C
      have hinc := incidence_sum_eq D hχ C
      have hfilt : ∑ B ∈ Finset.univ.filter (fun B : Block X k => C.1 ⊆ B.1), (χ B).trace.re =
          ∑ B ∈ (support χ).filter (fun B : Block X k => C.1 ⊆ B.1), (χ B).trace.re := by
        symm
        refine Finset.sum_subset ?_ ?_
        · intro B hB
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢
          exact hB.2
        · intro B hB hnot
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
          simp only [Finset.mem_filter, mem_support, not_and] at hnot
          have h0 : χ B = 0 := Classical.not_not.mp fun hne => hnot hne hB
          simp [h0]
      rw [hfilt] at hinc
      have hconst : ∑ B ∈ (support χ).filter (fun B : Block X k => C.1 ⊆ B.1), (χ B).trace.re =
          (((support χ).filter (fun B : Block X k => C.1 ⊆ B.1)).card : ℝ) *
            (S / R_t (Fintype.card X) k t) := by
        calc
          ∑ B ∈ (support χ).filter (fun B : Block X k => C.1 ⊆ B.1), (χ B).trace.re
              = ∑ _B ∈ (support χ).filter (fun B : Block X k => C.1 ⊆ B.1),
                  (S / R_t (Fintype.card X) k t) :=
                Finset.sum_congr rfl fun B hB => hcommon B (Finset.mem_filter.mp hB).1
          _ = (((support χ).filter (fun B : Block X k => C.1 ⊆ B.1)).card : ℝ) *
                (S / R_t (Fintype.card X) k t) := by simp
      rw [hconst] at hinc
      have hc0 : S / R_t (Fintype.card X) k t ≠ 0 := ne_of_gt (div_pos hSpos hRpos)
      have hcardR : (((support χ).filter (fun B : Block X k => C.1 ⊆ B.1)).card : ℝ) = 1 :=
        mul_right_cancel₀ hc0 (by simpa using hinc)
      exact_mod_cast hcardR
  · rintro ⟨⟨c, hcpos, hcommon⟩, hrank, hsteiner⟩
    obtain ⟨B₀⟩ := D.nonempty_block
    obtain ⟨C₀, _⟩ := exists_subblock htk B₀
    have hinc := incidence_sum_eq D hχ C₀
    have hfilt : ∑ B ∈ Finset.univ.filter (fun B : Block X k => C₀.1 ⊆ B.1), (χ B).trace.re =
        ∑ B ∈ (support χ).filter (fun B : Block X k => C₀.1 ⊆ B.1), (χ B).trace.re := by
      symm
      refine Finset.sum_subset ?_ ?_
      · intro B hB; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢; exact hB.2
      · intro B hB hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
        simp only [Finset.mem_filter, mem_support, not_and] at hnot
        have h0 : χ B = 0 := Classical.not_not.mp fun hne => hnot hne hB
        simp [h0]
    rw [hfilt] at hinc
    have hconst : ∑ B ∈ (support χ).filter (fun B : Block X k => C₀.1 ⊆ B.1), (χ B).trace.re = c := by
      calc
        ∑ B ∈ (support χ).filter (fun B : Block X k => C₀.1 ⊆ B.1), (χ B).trace.re
            = ∑ _B ∈ (support χ).filter (fun B : Block X k => C₀.1 ⊆ B.1), c :=
              Finset.sum_congr rfl fun B hB => hcommon B (Finset.mem_filter.mp hB).1
        _ = (((support χ).filter (fun B : Block X k => C₀.1 ⊆ B.1)).card : ℝ) * c := by simp
        _ = c := by rw [hsteiner C₀]; simp
    have hc_eq : c = S / R_t (Fintype.card X) k t := hconst.symm.trans hinc
    have hsum_sq : ∑ B : Block X k, (χ B * χ B).trace.re = S ^ 2 / R_t (Fintype.card X) k t := by
      have hterm : ∀ B : Block X k, (χ B * χ B).trace.re = c * (χ B).trace.re := by
        intro B
        by_cases hB : χ B = 0
        · simp [hB]
        · have hsupp : B ∈ support χ := mem_support.mpr hB
          rw [(posSemidef_trace_sq_re_eq_sq_trace_re_iff (hχ.1.1 B) hB).mpr (hrank B hsupp),
            sq, hcommon B hsupp]
      simp_rw [hterm, ← Finset.mul_sum, hc_eq]
      ring
    rw [D.esize_eq_dim_mul, hsum_sq]
    have hS0 : S ≠ 0 := ne_of_gt hSpos
    field_simp [hS0, hRne]
    ring

/-! ### Central Trace Bound and Weighted-Design-to-Central-Design Converse -/

/-- For a positive central matrix `A = c • 1`, `c` is a nonnegative real and
`Tr(A^2) = Tr(A)^2 / d`. -/
lemma central_posSemidef_trace_sq {A : Matrix ι ι ℂ} (hA : A.PosSemidef)
    (hd : 0 < Fintype.card ι) (hcent : ∃ c : ℂ, A = c • (1 : Matrix ι ι ℂ)) :
    (A * A).trace.re = ((A.trace.re) ^ 2) / (Fintype.card ι : ℝ) := by
  rcases hcent with ⟨c, rfl⟩
  have hd0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hd)
  have htr : ((c • (1 : Matrix ι ι ℂ)).trace) = c * (Fintype.card ι : ℂ) := by
    rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
  have him : c.im = 0 := by
    have h := posSemidef_trace_im_eq_zero hA
    rw [htr] at h
    simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, mul_zero, zero_add] at h
    exact (mul_eq_zero.mp h).resolve_right hd0
  have hc : c = (c.re : ℂ) := Complex.ext rfl (by simp [him])
  rw [hc]
  have h1 : (((c.re : ℂ) • (1 : Matrix ι ι ℂ)).trace.re) = c.re * (Fintype.card ι : ℝ) := by
    rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
    norm_cast
  have h2 : (((c.re : ℂ) • (1 : Matrix ι ι ℂ) * ((c.re : ℂ) • (1 : Matrix ι ι ℂ))).trace.re) =
      c.re ^ 2 * (Fintype.card ι : ℝ) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, Matrix.trace_smul,
      Matrix.trace_one, smul_eq_mul]
    norm_cast
    ring
  rw [h1, h2]
  field_simp [hd0]
  ring

/-- **Theorem 3 (central lower bound, paper line 68 & 86)**: Every central nonzero positive
strength-`t` element (`1 ≤ t ≤ k`) satisfies `esize(χ) ≥ d² R_t`. -/
theorem trace_bound_central {t : ℕ} {χ : QJAlg X k ι}
    (_ht : 1 ≤ t) (hχ : D.HasStrength t χ) (hcent : IsCentral χ) :
    ((Fintype.card ι : ℝ) ^ 2) * R_t (Fintype.card X) k t ≤ D.esize χ := by
  have htk : t ≤ k := hχ.2.1
  have hkv : k ≤ Fintype.card X := by have := D.hk_le; omega
  have hRpos : 0 < R_t (Fintype.card X) k t := R_t_pos htk hkv
  have hdpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr D.hd_pos
  set S : ℝ := ∑ B : Block X k, (χ B).trace.re
  have hPpos : 0 < ∑ B : Block X k, (χ B * χ B).trace.re := sum_trace_sq_re_pos D hχ.1
  have hsum_sq_le : ∑ B : Block X k, (χ B * χ B).trace.re ≤
      S ^ 2 / ((Fintype.card ι : ℝ) * R_t (Fintype.card X) k t) := by
    have hterm : ∀ B : Block X k, (χ B * χ B).trace.re =
        ((χ B).trace.re) ^ 2 / (Fintype.card ι : ℝ) := fun B =>
      central_posSemidef_trace_sq (hχ.1.1 B) D.hd_pos (hcent B)
    simp_rw [hterm, ← Finset.sum_div]
    rw [mul_comm (Fintype.card ι : ℝ), ← div_div, div_le_div_iff_of_pos_right hdpos]
    calc
      ∑ B : Block X k, ((χ B).trace.re) ^ 2
          ≤ ∑ B : Block X k, (S / R_t (Fintype.card X) k t) * (χ B).trace.re := by
            refine Finset.sum_le_sum fun B _ => ?_
            rw [sq]
            exact mul_le_mul_of_nonneg_right (block_trace_le_total_div_R_t D hχ B)
              (posSemidef_trace_re_nonneg (hχ.1.1 B))
      _ = (S / R_t (Fintype.card X) k t) * S := by rw [← Finset.mul_sum]
      _ = S ^ 2 / R_t (Fintype.card X) k t := by ring
  rw [D.esize_eq_dim_mul, le_div_iff₀ hPpos]
  have h1 : (Fintype.card ι : ℝ) ^ 2 * R_t (Fintype.card X) k t *
      ∑ B : Block X k, (χ B * χ B).trace.re ≤
      (Fintype.card ι : ℝ) ^ 2 * R_t (Fintype.card X) k t *
        (S ^ 2 / ((Fintype.card ι : ℝ) * R_t (Fintype.card X) k t)) :=
    mul_le_mul_of_nonneg_left hsum_sq_le (mul_nonneg (sq_nonneg _) (le_of_lt hRpos))
  have h2 : (Fintype.card ι : ℝ) ^ 2 * R_t (Fintype.card X) k t *
      (S ^ 2 / ((Fintype.card ι : ℝ) * R_t (Fintype.card X) k t)) =
      (Fintype.card ι : ℝ) * S ^ 2 := by
    have hd0 : (Fintype.card ι : ℝ) ≠ 0 := ne_of_gt hdpos
    have hR0 : R_t (Fintype.card X) k t ≠ 0 := ne_of_gt hRpos
    field_simp [hd0, hR0]
    ring
  linarith

/-- **Theorem 3 (central equality characterization)**: Within central strength-`t` elements
(`1 ≤ t ≤ k`), `esize(χ) = d² R_t` iff `χ` consists of constant positive scalar identity
blocks on a Steiner `t-(v, k, 1)` support. -/
theorem trace_bound_central_eq_iff {t : ℕ} {χ : QJAlg X k ι}
    (_ht : 1 ≤ t) (hχ : D.HasStrength t χ) (hcent : IsCentral χ) :
    D.esize χ = ((Fintype.card ι : ℝ) ^ 2) * R_t (Fintype.card X) k t ↔
      ∃ c : ℝ, 0 < c ∧ SteinerSystem X t k (support χ) ∧
        ∀ B : Block X k, χ B = if B ∈ support χ then (c : ℂ) • (1 : Matrix ι ι ℂ) else 0 := by
  classical
  have htk : t ≤ k := hχ.2.1
  have hkv : k ≤ Fintype.card X := by have := D.hk_le; omega
  have hRpos : 0 < R_t (Fintype.card X) k t := R_t_pos htk hkv
  have hRne : R_t (Fintype.card X) k t ≠ 0 := ne_of_gt hRpos
  have hdpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr D.hd_pos
  have hdne : (Fintype.card ι : ℝ) ≠ 0 := ne_of_gt hdpos
  set S : ℝ := ∑ B : Block X k, (χ B).trace.re
  have hSpos : 0 < S := sum_trace_re_pos D hχ.1
  have hPpos : 0 < ∑ B : Block X k, (χ B * χ B).trace.re := sum_trace_sq_re_pos D hχ.1
  have hcent_sq : ∀ B : Block X k, (χ B * χ B).trace.re =
      ((χ B).trace.re) ^ 2 / (Fintype.card ι : ℝ) := fun B =>
    central_posSemidef_trace_sq (hχ.1.1 B) D.hd_pos (hcent B)
  constructor
  · intro heq
    rw [D.esize_eq_dim_mul, div_eq_iff (ne_of_gt hPpos)] at heq
    have hsum_eq : ∑ B : Block X k, ((χ B).trace.re) ^ 2 = S ^ 2 / R_t (Fintype.card X) k t := by
      have hP : ∑ B : Block X k, (χ B * χ B).trace.re =
          (∑ B : Block X k, ((χ B).trace.re) ^ 2) / (Fintype.card ι : ℝ) := by
        simp_rw [hcent_sq, ← Finset.sum_div]
      rw [hP] at heq
      apply mul_left_cancel₀ (mul_ne_zero hdne hRne)
      have h1 : (Fintype.card ι : ℝ) * R_t (Fintype.card X) k t *
          (S ^ 2 / R_t (Fintype.card X) k t) = (Fintype.card ι : ℝ) * S ^ 2 := by
        field_simp [hRne]; ring
      have h2 : (Fintype.card ι : ℝ) ^ 2 * R_t (Fintype.card X) k t *
          ((∑ B : Block X k, ((χ B).trace.re) ^ 2) / (Fintype.card ι : ℝ)) =
          (Fintype.card ι : ℝ) * R_t (Fintype.card X) k t *
            ∑ B : Block X k, ((χ B).trace.re) ^ 2 := by
        field_simp [hdne]; ring
      linarith
    have heq2 : ∑ B : Block X k, ((χ B).trace.re) ^ 2 =
        ∑ B : Block X k, (S / R_t (Fintype.card X) k t) * (χ B).trace.re := by
      rw [← Finset.mul_sum, hsum_eq]; ring
    have hterm2 : ∀ B : Block X k, ((χ B).trace.re) ^ 2 =
        (S / R_t (Fintype.card X) k t) * (χ B).trace.re := by
      have h := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
        (f := fun B : Block X k => ((χ B).trace.re) ^ 2)
        (g := fun B : Block X k => (S / R_t (Fintype.card X) k t) * (χ B).trace.re)
        (fun B _ => by
          dsimp only
          rw [sq]
          exact mul_le_mul_of_nonneg_right (block_trace_le_total_div_R_t D hχ B)
            (posSemidef_trace_re_nonneg (hχ.1.1 B)))).mp heq2
      exact fun B => h B (Finset.mem_univ B)
    have hcommon : ∀ B ∈ support χ, (χ B).trace.re = S / R_t (Fintype.card X) k t := by
      intro B hB
      have htrpos : 0 < (χ B).trace.re :=
        (posSemidef_trace_re_pos_iff (hχ.1.1 B)).mpr (mem_support.mp hB)
      have h := hterm2 B
      rw [sq] at h
      exact mul_right_cancel₀ (ne_of_gt htrpos) h
    refine ⟨S / ((Fintype.card ι : ℝ) * R_t (Fintype.card X) k t),
      div_pos hSpos (mul_pos hdpos hRpos), ?_, ?_⟩
    · intro C
      have hinc := incidence_sum_eq D hχ C
      have hfilt : ∑ B ∈ Finset.univ.filter (fun B : Block X k => C.1 ⊆ B.1), (χ B).trace.re =
          ∑ B ∈ (support χ).filter (fun B : Block X k => C.1 ⊆ B.1), (χ B).trace.re := by
        symm
        refine Finset.sum_subset ?_ ?_
        · intro B hB; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢; exact hB.2
        · intro B hB hnot
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
          simp only [Finset.mem_filter, mem_support, not_and] at hnot
          have h0 : χ B = 0 := Classical.not_not.mp fun hne => hnot hne hB
          simp [h0]
      rw [hfilt] at hinc
      have hconst : ∑ B ∈ (support χ).filter (fun B : Block X k => C.1 ⊆ B.1), (χ B).trace.re =
          (((support χ).filter (fun B : Block X k => C.1 ⊆ B.1)).card : ℝ) *
            (S / R_t (Fintype.card X) k t) := by
        calc
          ∑ B ∈ (support χ).filter (fun B : Block X k => C.1 ⊆ B.1), (χ B).trace.re
              = ∑ _B ∈ (support χ).filter (fun B : Block X k => C.1 ⊆ B.1),
                  (S / R_t (Fintype.card X) k t) :=
                Finset.sum_congr rfl fun B hB => hcommon B (Finset.mem_filter.mp hB).1
          _ = _ := by simp
      rw [hconst] at hinc
      have hc0 : S / R_t (Fintype.card X) k t ≠ 0 := ne_of_gt (div_pos hSpos hRpos)
      have hcardR : (((support χ).filter (fun B : Block X k => C.1 ⊆ B.1)).card : ℝ) = 1 :=
        mul_right_cancel₀ hc0 (by simpa using hinc)
      exact_mod_cast hcardR
    · intro B
      split_ifs with hB
      · rcases hcent B with ⟨α, hα⟩
        have htr : (χ B).trace = α * (Fintype.card ι : ℂ) := by
          rw [hα, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
        have htr_real : (χ B).trace = ((S / R_t (Fintype.card X) k t : ℝ) : ℂ) := by
          rw [posSemidef_trace_eq_ofReal_re (hχ.1.1 B), hcommon B hB]
        have hα_val : α = ((S / ((Fintype.card ι : ℝ) * R_t (Fintype.card X) k t) : ℝ) : ℂ) := by
          have hdC : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt D.hd_pos)
          have hRC : (R_t (Fintype.card X) k t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hRne
          apply mul_right_cancel₀ hdC
          rw [← htr, htr_real]
          push_cast
          field_simp [hdC, hRC]
          ring
        rw [hα, hα_val]
      · exact Classical.not_not.mp (mt mem_support.mpr hB)
  · rintro ⟨c, hcpos, hsteiner, hform⟩
    have htr_block : ∀ B : Block X k, (χ B).trace.re =
        if B ∈ support χ then c * (Fintype.card ι : ℝ) else 0 := by
      intro B
      rw [hform B]
      split_ifs
      · rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
        norm_cast
      · simp
    obtain ⟨B₀⟩ := D.nonempty_block
    obtain ⟨C₀, _⟩ := exists_subblock htk B₀
    have hinc := incidence_sum_eq D hχ C₀
    have hsumC : ∑ B ∈ Finset.univ.filter (fun B : Block X k => C₀.1 ⊆ B.1), (χ B).trace.re =
        c * (Fintype.card ι : ℝ) := by
      have hfilt : ∑ B ∈ Finset.univ.filter (fun B : Block X k => C₀.1 ⊆ B.1), (χ B).trace.re =
          ∑ B ∈ (support χ).filter (fun B : Block X k => C₀.1 ⊆ B.1), (χ B).trace.re := by
        symm
        refine Finset.sum_subset ?_ ?_
        · intro B hB; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢; exact hB.2
        · intro B hB hnot
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
          simp only [Finset.mem_filter, not_and] at hnot
          rw [htr_block B, if_neg (fun hs => hnot hs hB)]
      rw [hfilt]
      calc
        ∑ B ∈ (support χ).filter (fun B : Block X k => C₀.1 ⊆ B.1), (χ B).trace.re
            = ∑ _B ∈ (support χ).filter (fun B : Block X k => C₀.1 ⊆ B.1),
                c * (Fintype.card ι : ℝ) :=
              Finset.sum_congr rfl fun B hB => by rw [htr_block B, if_pos (Finset.mem_filter.mp hB).1]
        _ = (((support χ).filter (fun B : Block X k => C₀.1 ⊆ B.1)).card : ℝ) *
              (c * (Fintype.card ι : ℝ)) := by simp
        _ = c * (Fintype.card ι : ℝ) := by rw [hsteiner C₀]; simp
    have hc_eq : c * (Fintype.card ι : ℝ) = S / R_t (Fintype.card X) k t := hsumC.symm.trans hinc
    have hsum_sq : ∑ B : Block X k, (χ B * χ B).trace.re =
        S ^ 2 / ((Fintype.card ι : ℝ) * R_t (Fintype.card X) k t) := by
      have hterm : ∀ B : Block X k, (χ B * χ B).trace.re = c * (χ B).trace.re := by
        intro B
        rw [hcent_sq B, htr_block B]
        split_ifs
        · field_simp [hdne]; ring
        · simp
      simp_rw [hterm, ← Finset.mul_sum]
      have hc' : c = S / ((Fintype.card ι : ℝ) * R_t (Fintype.card X) k t) := by
        apply mul_right_cancel₀ hdne
        rw [hc_eq]
        field_simp [hdne, hRne]
        ring
      rw [hc']
      ring
    rw [D.esize_eq_dim_mul, hsum_sq]
    have hS0 : S ≠ 0 := ne_of_gt hSpos
    field_simp [hS0, hdne, hRne]
    ring

/-! ### Converse for Central Steiner Designs (Misawa Proposition 7.4) -/

/-- Double-counting for a Steiner `t-(v,k,1)` system: for any `s`-subset `I` (`s ≤ t`), the
number of blocks in `S` containing `I` satisfies
`|{B ∈ S | I ⊆ B}| * \binom{v}{k} = |S| * \binom{v - |I|}{k - |I|}`. -/
lemma steiner_card_containing {t : ℕ} {S : Finset (Block X k)}
    (htk : t ≤ k) (hkv : k ≤ Fintype.card X) (hS : SteinerSystem X t k S)
    (I : Finset X) (hIt : I.card ≤ t) :
    ((S.filter (fun B => I ⊆ B.1)).card : ℝ) * ((Fintype.card X).choose k : ℝ) =
      (S.card : ℝ) * ((Fintype.card X - I.card).choose (k - I.card) : ℝ) := by
  have hstep1 : ∀ (J : Finset X), J.card ≤ t →
      (S.filter (fun B => J ⊆ B.1)).card * (k - J.card).choose (t - J.card) =
        (Fintype.card X - J.card).choose (t - J.card) := by
    intro J hJt
    have hbyB :
        ∑ B ∈ S.filter (fun B => J ⊆ B.1),
          ((Finset.powersetCard t B.1).filter (fun C => J ⊆ C)).card =
        ∑ C ∈ (Finset.powersetCard t (Finset.univ : Finset X)).filter (fun C => J ⊆ C),
          (S.filter (fun B => C ⊆ B.1)).card := by
      have hL : ∀ B ∈ S.filter (fun B => J ⊆ B.1),
          ((Finset.powersetCard t B.1).filter (fun C => J ⊆ C)).card =
            ∑ C ∈ (Finset.powersetCard t (Finset.univ : Finset X)).filter (fun C => J ⊆ C),
              if C ⊆ B.1 then 1 else 0 := by
        intro B _
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1
        ext C
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        tauto
      rw [Finset.sum_congr rfl hL, Finset.sum_comm]
      refine Finset.sum_congr rfl fun C hC => ?_
      have hJC : J ⊆ C := (Finset.mem_filter.mp hC).2
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext B
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨hBS, _⟩, hCB⟩ => ⟨hBS, hCB⟩, fun ⟨hBS, hCB⟩ => ⟨⟨hBS, hJC.trans hCB⟩, hCB⟩⟩
    have hcardC : ∀ B ∈ S.filter (fun B => J ⊆ B.1),
        ((Finset.powersetCard t B.1).filter (fun C => J ⊆ C)).card =
          (k - J.card).choose (t - J.card) := by
      intro B hB
      have hJB : J ⊆ B.1 := (Finset.mem_filter.mp hB).2
      let e : { C : Finset X // C ∈ (Finset.powersetCard t B.1).filter (fun C => J ⊆ C) } ≃
          Finset.powersetCard (t - J.card) (B.1 \ J) :=
        { toFun := fun ⟨C, hC⟩ => by
            simp only [Finset.mem_filter, Finset.mem_powersetCard] at hC
            refine ⟨C \ J, Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff hC.1.1 Finset.Subset.rfl, ?_⟩⟩
            rw [Finset.card_sdiff hC.2, hC.1.2]
          invFun := fun ⟨A, hA⟩ => by
            simp only [Finset.mem_powersetCard] at hA
            have hdisj : Disjoint A J := Finset.disjoint_left.mpr fun x hxA hxJ =>
              (Finset.mem_sdiff.mp (hA.1 hxA)).2 hxJ
            refine ⟨A ∪ J, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
              ⟨Finset.union_subset (hA.1.trans Finset.sdiff_subset) hJB, ?_⟩, Finset.subset_union_right⟩⟩
            rw [Finset.card_union_of_disjoint hdisj, hA.2]; omega
          left_inv := fun ⟨C, hC⟩ => Subtype.ext (Finset.sdiff_union_of_subset (Finset.mem_filter.mp hC).2)
          right_inv := fun ⟨A, hA⟩ => by
            have hdisj : Disjoint A J := Finset.disjoint_left.mpr fun x hxA hxJ =>
              (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hA).1 hxA)).2 hxJ
            exact Subtype.ext (Finset.union_sdiff_cancel_right hdisj) }
      rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard,
        Finset.card_sdiff hJB, B.2]
    have hRHS_one : ∀ C ∈ (Finset.powersetCard t (Finset.univ : Finset X)).filter (fun C => J ⊆ C),
        (S.filter (fun B => C ⊆ B.1)).card = 1 := by
      intro C hC
      have hCt : C.card = t := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hC).1).2
      exact hS ⟨C, hCt⟩
    rw [Finset.sum_congr rfl hcardC, Finset.sum_const, smul_eq_mul,
      Finset.sum_congr rfl hRHS_one, Finset.sum_const, smul_eq_mul, mul_one] at hbyB
    have hcountJ : ((Finset.powersetCard t (Finset.univ : Finset X)).filter (fun C => J ⊆ C)).card =
        (Fintype.card X - J.card).choose (t - J.card) := by
      have h := card_blocks_superset_disjoint (X := X) (k := t) J ∅ (Finset.disjoint_empty_right _) hJt
      have heq : (Finset.univ.filter (fun B : Block X t => J ⊆ B.1 ∧ Disjoint B.1 ∅)).card =
          ((Finset.powersetCard t (Finset.univ : Finset X)).filter (fun C => J ⊆ C)).card := by
        refine Finset.card_bij (fun B _ => B.1) ?_ ?_ ?_
        · intro B hB
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.disjoint_empty_right,
            and_true] at hB
          exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, B.2⟩, hB⟩
        · intro B₁ _ B₂ _ h12; exact Subtype.ext h12
        · intro C hC
          simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hC
          exact ⟨⟨C, hC.1⟩, by simp [hC.2], rfl⟩
      rw [← heq, h]
      simp
    rw [hcountJ] at hbyB
    exact hbyB
  have hI := hstep1 I hIt
  have h0 := hstep1 ∅ (Nat.zero_le t)
  have h0' : S.card * k.choose t = (Fintype.card X).choose t := by
    have hf : S.filter (fun B : Block X k => (∅ : Finset X) ⊆ B.1) = S := by
      ext B; simp
    simpa [hf] using h0
  have hI_R : ((S.filter (fun B => I ⊆ B.1)).card : ℝ) * ((k - I.card).choose (t - I.card) : ℝ) =
      ((Fintype.card X - I.card).choose (t - I.card) : ℝ) := by exact_mod_cast hI
  have h0_R : (S.card : ℝ) * (k.choose t : ℝ) = ((Fintype.card X).choose t : ℝ) := by
    exact_mod_cast h0'
  have hbin1 : (Fintype.card X - I.card).choose (k - I.card) * (k - I.card).choose (t - I.card) =
      (Fintype.card X - I.card).choose (t - I.card) * (Fintype.card X - t).choose (k - t) := by
    have h := Nat.choose_mul (n := Fintype.card X - I.card) (k := k - I.card) (s := t - I.card)
      (by omega) (by omega)
    have hsub1 : Fintype.card X - I.card - (t - I.card) = Fintype.card X - t := by omega
    have hsub2 : k - I.card - (t - I.card) = k - t := by omega
    rwa [hsub1, hsub2] at h
  have hbin2 : (Fintype.card X).choose k * k.choose t =
      (Fintype.card X).choose t * (Fintype.card X - t).choose (k - t) :=
    Nat.choose_mul hkv htk
  have hbin1R : ((Fintype.card X - I.card).choose (k - I.card) : ℝ) *
      ((k - I.card).choose (t - I.card) : ℝ) =
      ((Fintype.card X - I.card).choose (t - I.card) : ℝ) *
        ((Fintype.card X - t).choose (k - t) : ℝ) := by exact_mod_cast hbin1
  have hbin2R : ((Fintype.card X).choose k : ℝ) * (k.choose t : ℝ) =
      ((Fintype.card X).choose t : ℝ) * ((Fintype.card X - t).choose (k - t) : ℝ) := by
    exact_mod_cast hbin2
  have hkt0 : (k.choose t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos htk))
  have hki0 : ((k - I.card).choose (t - I.card) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos (by omega)))
  have hvt0 : ((Fintype.card X - t).choose (k - t) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos (by omega)))
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hkt0 hki0) hvt0)
  calc
    ((S.filter (fun B => I ⊆ B.1)).card : ℝ) * ((Fintype.card X).choose k : ℝ) *
        ((k.choose t : ℝ) * ((k - I.card).choose (t - I.card) : ℝ) *
          ((Fintype.card X - t).choose (k - t) : ℝ))
        = (((S.filter (fun B => I ⊆ B.1)).card : ℝ) * ((k - I.card).choose (t - I.card) : ℝ)) *
            (((Fintype.card X).choose k : ℝ) * (k.choose t : ℝ)) *
            ((Fintype.card X - t).choose (k - t) : ℝ) := by ring
    _ = ((Fintype.card X - I.card).choose (t - I.card) : ℝ) *
            (((Fintype.card X).choose t : ℝ) * ((Fintype.card X - t).choose (k - t) : ℝ)) *
            ((Fintype.card X - t).choose (k - t) : ℝ) := by rw [hI_R, hbin2R]
    _ = ((S.card : ℝ) * (k.choose t : ℝ)) *
            (((Fintype.card X - I.card).choose (t - I.card) : ℝ) *
              ((Fintype.card X - t).choose (k - t) : ℝ)) *
            ((Fintype.card X - t).choose (k - t) : ℝ) := by rw [← h0_R]; ring
    _ = ((S.card : ℝ) * (k.choose t : ℝ)) *
            (((Fintype.card X - I.card).choose (k - I.card) : ℝ) *
              ((k - I.card).choose (t - I.card) : ℝ)) *
            ((Fintype.card X - t).choose (k - t) : ℝ) := by rw [← hbin1R]
    _ = (S.card : ℝ) * ((Fintype.card X - I.card).choose (k - I.card) : ℝ) *
        ((k.choose t : ℝ) * ((k - I.card).choose (t - I.card) : ℝ) *
          ((Fintype.card X - t).choose (k - t) : ℝ)) := by ring

/-- Inductive Pascal-identity count of Steiner blocks containing `D` and disjoint from `E`
when `|D| + |E| ≤ t`. -/
lemma steiner_card_superset_disjoint {t : ℕ} {S : Finset (Block X k)}
    (htk : t ≤ k) (hkv : k ≤ Fintype.card X) (hS : SteinerSystem X t k S)
    (E : Finset X) :
    ∀ (D : Finset X), Disjoint D E → D.card + E.card ≤ t →
      ((S.filter (fun B => D ⊆ B.1 ∧ Disjoint B.1 E)).card : ℝ) * ((Fintype.card X).choose k : ℝ) =
        (S.card : ℝ) * ((Fintype.card X - D.card - E.card).choose (k - D.card) : ℝ) := by
  induction E using Finset.induction_on with
  | empty =>
    intro D _ hDt
    simp only [Finset.disjoint_empty_right, and_true, Finset.card_empty, add_zero, Nat.sub_zero] at hDt ⊢
    exact steiner_card_containing htk hkv hS D hDt
  | insert x E hx ih =>
    intro D hDE hDEt
    have hxD : x ∉ D := Finset.disjoint_right.mp hDE (Finset.mem_insert_self x E)
    have hDE' : Disjoint D E := Finset.disjoint_of_subset_right (Finset.subset_insert x E) hDE
    have hDxE : Disjoint (insert x D) E :=
      Finset.disjoint_insert_left.mpr ⟨hx, hDE'⟩
    have hcard_ins : (insert x E).card = E.card + 1 := Finset.card_insert_of_notMem hx
    have hcard_Dins : (insert x D).card = D.card + 1 := Finset.card_insert_of_notMem hxD
    have hsplit : (S.filter (fun B => D ⊆ B.1 ∧ Disjoint B.1 E)).card =
        (S.filter (fun B => D ⊆ B.1 ∧ Disjoint B.1 (insert x E))).card +
        (S.filter (fun B => insert x D ⊆ B.1 ∧ Disjoint B.1 E)).card := by
      have hdisj_f : Disjoint
          (S.filter (fun B => D ⊆ B.1 ∧ Disjoint B.1 (insert x E)))
          (S.filter (fun B => insert x D ⊆ B.1 ∧ Disjoint B.1 E)) := by
        rw [Finset.disjoint_filter]
        intro B _ ⟨_, hBx⟩ ⟨hxB, _⟩
        exact Finset.disjoint_right.mp hBx (Finset.mem_insert_self x E) (hxB (Finset.mem_insert_self x D))
      rw [← Finset.card_union_of_disjoint hdisj_f]
      congr 1
      ext B
      simp only [Finset.mem_union, Finset.mem_filter, Finset.disjoint_insert_right,
        Finset.insert_subset_iff]
      tauto
    have h1 := ih D hDE' (by omega)
    have h2 := ih (insert x D) hDxE (by omega)
    have hsplitR : ((S.filter (fun B => D ⊆ B.1 ∧ Disjoint B.1 E)).card : ℝ) =
        ((S.filter (fun B => D ⊆ B.1 ∧ Disjoint B.1 (insert x E))).card : ℝ) +
        ((S.filter (fun B => insert x D ⊆ B.1 ∧ Disjoint B.1 E)).card : ℝ) := by
      exact_mod_cast hsplit
    have hpascal : (Fintype.card X - D.card - E.card).choose (k - D.card) =
        (Fintype.card X - D.card - (E.card + 1)).choose (k - D.card) +
        (Fintype.card X - (D.card + 1) - E.card).choose (k - (D.card + 1)) := by
      have hN : Fintype.card X - D.card - E.card = (Fintype.card X - D.card - (E.card + 1)) + 1 := by omega
      have hK : k - D.card = (k - (D.card + 1)) + 1 := by omega
      have hN' : Fintype.card X - (D.card + 1) - E.card = Fintype.card X - D.card - (E.card + 1) := by omega
      conv_lhs => rw [hN, hK]
      rw [Nat.choose_succ_succ, hN', add_comm]
      congr 1
      exact congrArg _ hK.symm
    have hpascalR : ((Fintype.card X - D.card - E.card).choose (k - D.card) : ℝ) =
        ((Fintype.card X - D.card - (E.card + 1)).choose (k - D.card) : ℝ) +
        ((Fintype.card X - (D.card + 1) - E.card).choose (k - (D.card + 1)) : ℝ) := by
      exact_mod_cast hpascal
    rw [hcard_ins]
    rw [hcard_Dins] at h2
    linear_combination h1 - h2 - hsplitR * ((Fintype.card X).choose k : ℝ) + (S.card : ℝ) * hpascalR

/-- Helper: positive real scalar multiple of the identity matrix is positive semidefinite. -/
lemma posSemidef_real_smul_one {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef := by
  refine ⟨?_, fun x => ?_⟩
  · change ((c : ℂ) • (1 : Matrix ι ι ℂ))ᴴ = (c : ℂ) • (1 : Matrix ι ι ℂ)
    simp [Matrix.conjTranspose_smul]
  · simp only [Matrix.smul_mulVec_assoc, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    have h1 : (0 : ℂ) ≤ (c : ℂ) := by exact_mod_cast hc
    have h2 : (0 : ℂ) ≤ dotProduct (star x) x := by
      simp only [dotProduct, Pi.star_apply]
      exact Finset.sum_nonneg fun i _ => complex_star_mul_self_nonneg (x i)
    exact mul_nonneg h1 h2

/-- Helper: `H_C` acts transitively on blocks having a prescribed intersection with `C`. -/
lemma pointwiseStab_transitive_inter {t : ℕ} (C : Block X t) (B B' : Block X k)
    (hinter : B'.1 ∩ C.1 = B.1 ∩ C.1) :
    ∃ g : pointwiseStab X C.1, g.1⁻¹ • B = B' := by
  have hcard1 : (B'.1 \ C.1).card = (B.1 \ C.1).card := by
    have h1 : (B'.1 \ C.1).card + (B.1 ∩ C.1).card = k := by
      have := Finset.card_sdiff_add_card_inter B'.1 C.1
      rwa [B'.2, hinter] at this
    have h2 : (B.1 \ C.1).card + (B.1 ∩ C.1).card = k := by
      have := Finset.card_sdiff_add_card_inter B.1 C.1
      rwa [B.2] at this
    omega
  have hcard2 : (Finset.univ \ (B'.1 ∪ C.1)).card = (Finset.univ \ (B.1 ∪ C.1)).card := by
    rw [Finset.card_sdiff (Finset.subset_univ _), Finset.card_sdiff (Finset.subset_univ _),
      Finset.card_union, Finset.card_union, B'.2, B.2, hinter]
  let e₁ := Finset.equivOfCardEq hcard1
  let e₂ := Finset.equivOfCardEq hcard2
  let toFun : X → X := fun x =>
    if hxC : x ∈ C.1 then x
    else if hxB' : x ∈ B'.1 then (e₁ ⟨x, Finset.mem_sdiff.mpr ⟨hxB', hxC⟩⟩).1
    else (e₂ ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [hxC, hxB']⟩⟩).1
  let invFun : X → X := fun y =>
    if hyC : y ∈ C.1 then y
    else if hyB : y ∈ B.1 then (e₁.symm ⟨y, Finset.mem_sdiff.mpr ⟨hyB, hyC⟩⟩).1
    else (e₂.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, by simp [hyC, hyB]⟩⟩).1
  let σ : Equiv.Perm X :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun x => by
        dsimp [toFun, invFun]
        by_cases hxC : x ∈ C.1
        · simp [hxC]
        · by_cases hxB' : x ∈ B'.1
          · have hmem := Finset.mem_sdiff.mp (e₁ ⟨x, Finset.mem_sdiff.mpr ⟨hxB', hxC⟩⟩).2
            simp [hxC, hxB', hmem.1, hmem.2]
          · have hmem := Finset.mem_sdiff.mp
              (e₂ ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [hxC, hxB']⟩⟩).2
            have hnot : (e₂ ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [hxC, hxB']⟩⟩).1 ∉ B.1 ∧
                (e₂ ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [hxC, hxB']⟩⟩).1 ∉ C.1 := by
              simpa [Finset.mem_union, not_or] using hmem.2
            simp [hxC, hxB', hnot.1, hnot.2]
      right_inv := fun y => by
        dsimp [toFun, invFun]
        by_cases hyC : y ∈ C.1
        · simp [hyC]
        · by_cases hyB : y ∈ B.1
          · have hmem := Finset.mem_sdiff.mp (e₁.symm ⟨y, Finset.mem_sdiff.mpr ⟨hyB, hyC⟩⟩).2
            simp [hyC, hyB, hmem.1, hmem.2]
          · have hmem := Finset.mem_sdiff.mp
              (e₂.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, by simp [hyC, hyB]⟩⟩).2
            have hnot : (e₂.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, by simp [hyC, hyB]⟩⟩).1 ∉ B'.1 ∧
                (e₂.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, by simp [hyC, hyB]⟩⟩).1 ∉ C.1 := by
              simpa [Finset.mem_union, not_or] using hmem.2
            simp [hyC, hyB, hnot.1, hnot.2] }
  have hσC : σ ∈ pointwiseStab X C.1 := fun x hx => by simp [σ, toFun, hx]
  refine ⟨⟨σ, hσC⟩, ?_⟩
  apply Subtype.ext
  ext x
  rw [mem_perm_smul_block, inv_inv]
  change toFun x ∈ B.1 ↔ x ∈ B'.1
  dsimp [toFun]
  by_cases hxC : x ∈ C.1
  · simp only [hxC, ↓reduceDIte]
    have h1 : x ∈ B.1 ↔ x ∈ B.1 ∩ C.1 := ⟨fun hxB => Finset.mem_inter.mpr ⟨hxB, hxC⟩,
      fun hxD => (Finset.mem_inter.mp hxD).1⟩
    have h2 : x ∈ B'.1 ↔ x ∈ B.1 ∩ C.1 := ⟨fun hxB' => hinter ▸ Finset.mem_inter.mpr ⟨hxB', hxC⟩,
      fun hxD => (Finset.mem_inter.mp (hinter ▸ hxD)).1⟩
    exact h1.trans h2.symm
  · by_cases hxB' : x ∈ B'.1
    · simp only [hxC, ↓reduceDIte, hxB', iff_true]
      exact (Finset.mem_sdiff.mp (e₁ ⟨x, Finset.mem_sdiff.mpr ⟨hxB', hxC⟩⟩).2).1
    · simp only [hxC, ↓reduceDIte, hxB', iff_false]
      have hmem := Finset.mem_sdiff.mp
        (e₂ ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [hxC, hxB']⟩⟩).2
      exact (not_or.mp (by simpa [Finset.mem_union] using hmem.2)).1

/-- **Converse for central Steiner designs (Misawa Prop. 7.4, paper line 86)**:
Constant positive scalar identity blocks on any Steiner `t-(v, k, 1)` system `S` form a central
strength-`t` element attaining `esize = d² R_t`. -/
theorem central_of_steiner_hasStrength {t : ℕ} {S : Finset (Block X k)}
    (ht : 1 ≤ t) (htk : t ≤ k) (hS : SteinerSystem X t k S)
    {c : ℝ} (hc : 0 < c) :
    let χ : QJAlg X k ι := fun B => if B ∈ S then (c : ℂ) • (1 : Matrix ι ι ℂ) else 0
    IsCentral χ ∧ D.HasStrength t χ ∧ support χ = S ∧
      D.esize χ = ((Fintype.card ι : ℝ) ^ 2) * R_t (Fintype.card X) k t := by
  classical
  intro χ
  have hkv : k ≤ Fintype.card X := by have := D.hk_le; omega
  have hcent : IsCentral χ := fun B => by
    dsimp [χ]; split_ifs
    · exact ⟨(c : ℂ), rfl⟩
    · exact ⟨0, by simp⟩
  have hsupp : support χ = S := by
    ext B
    simp only [mem_support, χ]
    split_ifs with hBS
    · constructor
      · intro _; exact hBS
      · intro _ h0
        have htr := congrArg Matrix.trace h0
        rw [Matrix.trace_smul, Matrix.trace_one, Matrix.trace_zero, smul_eq_mul] at htr
        have hdC : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt D.hd_pos)
        exact Complex.ofReal_ne_zero.mpr (ne_of_gt hc) ((mul_eq_zero.mp htr).resolve_right hdC)
    · simp [hBS]
  have hS_nonempty : S.Nonempty := by
    obtain ⟨B₀⟩ := D.nonempty_block
    obtain ⟨C₀, _⟩ := exists_subblock htk B₀
    have h1 := hS C₀
    have hne : (S.filter (fun B => C₀.1 ⊆ B.1)).Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨B, hB⟩
    exact ⟨B, (Finset.mem_filter.mp hB).1⟩
  have hpos : D.IsPosNonzero χ := by
    refine ⟨fun B => ?_, ?_⟩
    · dsimp [χ]; split_ifs
      · exact posSemidef_real_smul_one (le_of_lt hc)
      · exact Matrix.PosSemidef.zero
    · rcases hS_nonempty with ⟨B, hB⟩
      intro h0
      have hB' : B ∈ support χ := hsupp ▸ hB
      exact (mem_support.mp hB') (congrFun h0 B)
  have hstr : D.HasStrength t χ := by
    refine ⟨hpos, htk, fun C => ?_⟩
    funext B
    have hact_B : ∀ g : pointwiseStab X C.1,
        D.act g.1 χ B = if g.1⁻¹ • B ∈ S then (c : ℂ) • (1 : Matrix ι ι ℂ) else 0 := by
      intro g
      dsimp [QJData.act, χ]
      split_ifs
      · rw [Matrix.mul_smul, Matrix.smul_mul, unitary_conj_one]
      · simp
    rw [D.avg_apply]
    simp_rw [hact_B]
    have hsum_ind : (∑ g : pointwiseStab X C.1,
        if g.1⁻¹ • B ∈ S then (c : ℂ) • (1 : Matrix ι ι ℂ) else 0) =
        (((Finset.univ.filter (fun g : pointwiseStab X C.1 => g.1⁻¹ • B ∈ S)).card : ℂ) * (c : ℂ)) •
          (1 : Matrix ι ι ℂ) := by
      rw [← Finset.sum_filter, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    rw [hsum_ind, smul_smul]
    have htarget : D.h χ / D.h (1 : QJAlg X k ι) =
        ((S.card : ℂ) / ((Fintype.card X).choose k : ℂ)) * (c : ℂ) := by
      rw [D.h_one, D.numBlocks_eq]
      unfold QJData.h
      have htrsum : (∑ B' : Block X k, (χ B').trace) =
          (S.card : ℂ) * (c : ℂ) * (Fintype.card ι : ℂ) := by
        have h1 : ∀ B' : Block X k, (χ B').trace =
            if B' ∈ S then (c : ℂ) * (Fintype.card ι : ℂ) else 0 := fun B' => by
          dsimp [χ]; split_ifs
          · rw [Matrix.trace_smul, Matrix.trace_one, Complex.real_smul]
          · simp
        simp_rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul]
        ring
      rw [htrsum]
      have hdC : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt D.hd_pos)
      have hMC : ((Fintype.card X).choose k : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos hkv))
      field_simp [hdC, hMC]
      ring
    change _ = (D.h χ / D.h (1 : QJAlg X k ι)) • (1 : Matrix ι ι ℂ)
    rw [htarget]
    congr 1
    let D₀ : Finset X := B.1 ∩ C.1
    let E₀ : Finset X := C.1 \ D₀
    have hD₀E₀ : Disjoint D₀ E₀ := Finset.disjoint_sdiff
    have hD₀k : D₀.card ≤ k := (Finset.card_le_card Finset.inter_subset_left).trans_eq B.2
    have hD₀E₀_card : D₀.card + E₀.card = t := by
      rw [← Finset.card_union_of_disjoint hD₀E₀, Finset.union_sdiff_of_subset Finset.inter_subset_right, C.2]
    let O : Finset (Block X k) := Finset.univ.filter (fun B' => D₀ ⊆ B'.1 ∧ Disjoint B'.1 E₀)
    have hB_in_O : B ∈ O := by
      simp only [O, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨Finset.inter_subset_left, Finset.disjoint_left.mpr fun x hxB hxE => ?_⟩
      exact (Finset.mem_sdiff.mp hxE).2 (Finset.mem_inter.mpr ⟨hxB, (Finset.mem_sdiff.mp hxE).1⟩)
    have hmaps : ∀ g : pointwiseStab X C.1, g.1⁻¹ • B ∈ O := by
      intro g
      simp only [O, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun x hx => ?_, Finset.disjoint_left.mpr fun x hxB hxE => ?_⟩
      · rw [mem_perm_smul_block, inv_inv, g.2 x (Finset.mem_inter.mp hx).2]
        exact (Finset.mem_inter.mp hx).1
      · rw [mem_perm_smul_block, inv_inv, g.2 x (Finset.mem_sdiff.mp hxE).1] at hxB
        exact (Finset.mem_sdiff.mp hxE).2 (Finset.mem_inter.mpr ⟨hxB, (Finset.mem_sdiff.mp hxE).1⟩)
    have htrans : ∀ B' ∈ O, ∃ g : pointwiseStab X C.1, g.1⁻¹ • B = B' := by
      intro B' hB'
      simp only [O, Finset.mem_filter, Finset.mem_univ, true_and] at hB'
      have hB'_inter : B'.1 ∩ C.1 = B.1 ∩ C.1 := by
        ext x
        constructor
        · intro hx
          obtain ⟨hxB', hxC⟩ := Finset.mem_inter.mp hx
          exact Classical.byContradiction fun hxD =>
            Finset.disjoint_left.mp hB'.2 hxB' (Finset.mem_sdiff.mpr ⟨hxC, hxD⟩)
        · intro hx
          exact Finset.mem_inter.mpr ⟨hB'.1 hx, (Finset.mem_inter.mp hx).2⟩
      exact pointwiseStab_transitive_inter C B B' hB'_inter
    have hfiber : ∀ B' ∈ O,
        (Finset.univ.filter (fun g : pointwiseStab X C.1 => g.1⁻¹ • B = B')).card =
        (Finset.univ.filter (fun g : pointwiseStab X C.1 => g.1⁻¹ • B = B)).card := by
      intro B' hB'
      obtain ⟨g₀, hg₀⟩ := htrans B' hB'
      refine Finset.card_bij (fun g _ => g * g₀⁻¹) ?_ ?_ ?_
      · intro g hg
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
        change (g.1 * g₀.1⁻¹)⁻¹ • B = B
        rw [mul_inv_rev, inv_inv, mul_smul, hg, ← hg₀, smul_inv_smul]
      · intro g₁ _ g₂ _ heq; exact mul_right_cancel heq
      · intro g hg
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
        refine ⟨g * g₀, ?_, by group⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change (g.1 * g₀.1)⁻¹ • B = B'
        rw [mul_inv_rev, mul_smul, hg, hg₀]
    set stabCard : ℕ := (Finset.univ.filter (fun g : pointwiseStab X C.1 => g.1⁻¹ • B = B)).card
    have hHC_card : Fintype.card (pointwiseStab X C.1) = O.card * stabCard := by
      calc
        Fintype.card (pointwiseStab X C.1)
            = (Finset.univ : Finset (pointwiseStab X C.1)).card := rfl
        _ = ∑ B' ∈ O, (Finset.univ.filter (fun g : pointwiseStab X C.1 => g.1⁻¹ • B = B')).card :=
            Finset.card_eq_sum_card_fiberwise (fun g _ => hmaps g)
        _ = ∑ _B' ∈ O, stabCard := Finset.sum_congr rfl hfiber
        _ = O.card * stabCard := by simp
    have hS_fiber : (Finset.univ.filter (fun g : pointwiseStab X C.1 => g.1⁻¹ • B ∈ S)).card =
        (S ∩ O).card * stabCard := by
      have hmapsS : ∀ g ∈ Finset.univ.filter (fun g : pointwiseStab X C.1 => g.1⁻¹ • B ∈ S),
          g.1⁻¹ • B ∈ S ∩ O := fun g hg =>
        Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hg).2, hmaps g⟩
      calc
        (Finset.univ.filter (fun g : pointwiseStab X C.1 => g.1⁻¹ • B ∈ S)).card
            = ∑ B' ∈ S ∩ O, ((Finset.univ.filter (fun g : pointwiseStab X C.1 => g.1⁻¹ • B ∈ S)).filter
                (fun g => g.1⁻¹ • B = B')).card :=
              Finset.card_eq_sum_card_fiberwise hmapsS
        _ = ∑ B' ∈ S ∩ O, (Finset.univ.filter (fun g : pointwiseStab X C.1 => g.1⁻¹ • B = B')).card := by
              refine Finset.sum_congr rfl fun B' hB' => ?_
              congr 1; ext g
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h ▸ (Finset.mem_inter.mp hB').1, h⟩⟩
        _ = ∑ _B' ∈ S ∩ O, stabCard :=
              Finset.sum_congr rfl fun B' hB' => hfiber B' (Finset.mem_inter.mp hB').2
        _ = (S ∩ O).card * stabCard := by simp
    have hO_card : O.card = (Fintype.card X - D₀.card - E₀.card).choose (k - D₀.card) :=
      card_blocks_superset_disjoint D₀ E₀ hD₀E₀ hD₀k
    have hSO_eq : S ∩ O = S.filter (fun B' => D₀ ⊆ B'.1 ∧ Disjoint B'.1 E₀) := by
      ext B'; simp [O]
    have hSO_card := steiner_card_superset_disjoint htk hkv hS E₀ D₀ hD₀E₀ (le_of_eq hD₀E₀_card)
    rw [← hSO_eq, ← hO_card] at hSO_card
    have hO_pos : 0 < O.card := Finset.card_pos.mpr ⟨B, hB_in_O⟩
    have hstab_pos : 0 < stabCard := Finset.card_pos.mpr ⟨1, by simp⟩
    have hM0 : ((Fintype.card X).choose k : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos hkv))
    have hSO_C : ((S ∩ O).card : ℂ) * ((Fintype.card X).choose k : ℂ) =
        (S.card : ℂ) * (O.card : ℂ) := by
      exact_mod_cast hSO_card
    have hHC_C : (Fintype.card (pointwiseStab X C.1) : ℂ) = (O.card : ℂ) * (stabCard : ℂ) := by
      exact_mod_cast hHC_card
    have hSF_C : ((Finset.univ.filter (fun g : pointwiseStab X C.1 => g.1⁻¹ • B ∈ S)).card : ℂ) =
        ((S ∩ O).card : ℂ) * (stabCard : ℂ) := by
      exact_mod_cast hS_fiber
    rw [hSF_C, hHC_C]
    have hO_C0 : (O.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hO_pos)
    have hst_C0 : (stabCard : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hstab_pos)
    have hratio : ((S ∩ O).card : ℂ) / (O.card : ℂ) =
        (S.card : ℂ) / ((Fintype.card X).choose k : ℂ) := by
      rw [div_eq_div_iff hO_C0 hM0]
      exact hSO_C
    calc
      ((O.card : ℂ) * (stabCard : ℂ))⁻¹ * (((S ∩ O).card : ℂ) * (stabCard : ℂ) * (c : ℂ))
          = ((S ∩ O).card : ℂ) / (O.card : ℂ) * (c : ℂ) := by
            rw [mul_inv, div_eq_mul_inv]
            calc
              (O.card : ℂ)⁻¹ * (stabCard : ℂ)⁻¹ * (((S ∩ O).card : ℂ) * (stabCard : ℂ) * (c : ℂ))
                  = ((S ∩ O).card : ℂ) * (O.card : ℂ)⁻¹ * ((stabCard : ℂ)⁻¹ * (stabCard : ℂ)) * (c : ℂ) := by ring
              _ = ((S ∩ O).card : ℂ) * (O.card : ℂ)⁻¹ * (c : ℂ) := by rw [inv_mul_cancel₀ hst_C0, mul_one]
      _ = (S.card : ℂ) / ((Fintype.card X).choose k : ℂ) * (c : ℂ) := by rw [hratio]
  have hesize : D.esize χ = ((Fintype.card ι : ℝ) ^ 2) * R_t (Fintype.card X) k t := by
    rw [trace_bound_central_eq_iff D ht hstr hcent]
    refine ⟨c, hc, hsupp ▸ hS, fun B => ?_⟩
    change (if B ∈ S then (c : ℂ) • (1 : Matrix ι ι ℂ) else 0) =
      if B ∈ support χ then (c : ℂ) • (1 : Matrix ι ι ℂ) else 0
    rw [hsupp]
  exact ⟨hcent, hstr, hsupp, hesize⟩

end Theorem3

end QuantumJohnson
