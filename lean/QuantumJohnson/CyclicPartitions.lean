import QuantumJohnson.TraceBound
import QuantumJohnson.StandardComplement
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open scoped Matrix BigOperators ComplexOrder

namespace QuantumJohnson

/-!
# §7.1. Cyclic Partitions at Strength One (Theorem 7)

Formalizes §7.1 (paper lines 202–216):
Suppose `1 ≤ k`, `k ∣ v`, and `v - k ≥ 2` (equivalently `v = l * k` with `l ≥ 2`).
In the standard complement representation on `X = ZMod v` (`d = v - k - 1`):
- Full-space strength-1 minimum: `v (v - k - 1) / k`, attained by a rank-one family supported on
  the cyclic partition into residue classes mod `l`, invariant under the regular cyclic group
  `K ≅ ZMod v`.
- Central strength-1 minimum: `v (v - k - 1)² / k`, attained by constant scalar identity blocks
  on the same partition.
- For `d = v - k - 1 > 1`, the rank-one minimizers are noncentral.
-/

section CyclicPartitions

/-- Translation permutation `x ↦ x + a` on `ZMod v`. -/
def zmodTrans {v : ℕ} [NeZero v] (a : ZMod v) : Equiv.Perm (ZMod v) where
  toFun x := x + a
  invFun y := y - a
  left_inv x := by ring
  right_inv y := by ring

@[simp]
lemma zmodTrans_apply {v : ℕ} [NeZero v] (a x : ZMod v) : zmodTrans a x = x + a := rfl

lemma zmodTrans_zero {v : ℕ} [NeZero v] : zmodTrans (0 : ZMod v) = 1 := by
  ext x; simp

lemma zmodTrans_add {v : ℕ} [NeZero v] (a b : ZMod v) :
    zmodTrans (a + b) = zmodTrans a * zmodTrans b := by
  ext x; change x + (a + b) = (x + b) + a; ring

/-- The regular cyclic translation subgroup `K ≅ ZMod v` inside `Perm (ZMod v)`. -/
def cyclicTransGroup (v : ℕ) [NeZero v] : Subgroup (Equiv.Perm (ZMod v)) where
  carrier := { g | ∃ a : ZMod v, g = zmodTrans a }
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, (zmodTrans_add a b).symm⟩
  one_mem' := ⟨0, zmodTrans_zero.symm⟩
  inv_mem' := by
    rintro _ ⟨a, rfl⟩
    refine ⟨-a, ?_⟩
    ext x
    change x - a = x + -a
    ring

/-- The cyclic translation group is point-1-transitive on `ZMod v`. -/
lemma isPointTransitive_cyclicTransGroup_one (v : ℕ) [NeZero v] :
    IsPointTransitive (ZMod v) (cyclicTransGroup v) 1 := by
  intro f₁ f₂
  refine ⟨zmodTrans (f₂ 0 - f₁ 0), ⟨f₂ 0 - f₁ 0, rfl⟩, fun i => ?_⟩
  fin_cases i
  change f₁ 0 + (f₂ 0 - f₁ 0) = f₂ 0
  ring

/-- Helper: a nonzero rank-one matrix of dimension `d > 1` is noncentral. -/
lemma not_isCentral_of_rank_one {X ι : Type*} [Fintype X] [DecidableEq X]
    [Fintype ι] [DecidableEq ι] {k : ℕ} {χ : QJAlg X k ι}
    (hd : 1 < Fintype.card ι) {B : Block X k} (hB : χ B ≠ 0) (hrank : (χ B).rank = 1) :
    ¬ IsCentral χ := by
  intro hcent
  obtain ⟨c, hc⟩ := hcent B
  have hc0 : c ≠ 0 := fun h0 => hB (by simp [hc, h0])
  have hunit : IsUnit (c • (1 : Matrix ι ι ℂ)).det := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ hc0)
  have hfull : (χ B).rank = Fintype.card ι := by
    rw [hc]
    have h1 := Matrix.rank_mul_eq_right_of_isUnit_det (c • (1 : Matrix ι ι ℂ)) (1 : Matrix ι ι ℂ) hunit
    rw [Matrix.mul_one] at h1
    have h2 : (1 : Matrix ι ι ℂ).rank = Fintype.card ι := by
      rw [Matrix.rank]
      have hr : LinearMap.range (Matrix.mulVecLin (1 : Matrix ι ι ℂ)) = ⊤ :=
        LinearMap.range_eq_top.mpr fun v => ⟨v, Matrix.one_mulVec v⟩
      rw [hr, finrank_top, Module.finrank_pi]
    omega
  omega

private lemma stdCompProj_transport_stab {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}
    (h : k + 2 ≤ Fintype.card X) (g : Equiv.Perm X) (B : Block X k)
    (w : stdCompSubmodule B) (c : ℂ) (hc : ‖c‖ = 1)
    (hstab : g • B = B) (hval : (stdCompTransport g B w).1 = (c • w).1) :
    (stdCompU h g B).1 * stdCompProj h B w * star (stdCompU h g B).1 = stdCompProj h B w := by
  rw [stdCompProj_transport]
  have hgen : ∀ (B' : Block X k) (hB : B' = B) (z : stdCompSubmodule B'),
      z.1 = (c • w).1 → stdCompProj h B' z = stdCompProj h B w := by
    rintro _ rfl z hz
    have hzw : z = c • w := Subtype.ext hz
    rw [hzw, stdCompProj_smul, hc]; simp
  exact hgen (g • B) hstab (stdCompTransport g B w) hval

private lemma cyclic_map_inj {v k l : ℕ} [NeZero v] (hvl : v = k * l) (hl_pos : 0 < l) (j : Fin l) :
    Function.Injective (fun m : Fin k => ((j.1 + m.1 * l : ℕ) : ZMod v)) := by
  intro m₁ m₂ heq
  have hmod : (j.1 + m₁.1 * l) % v = (j.1 + m₂.1 * l) % v := by
    have h1 := congrArg ZMod.val heq
    rw [ZMod.val_natCast, ZMod.val_natCast] at h1
    exact h1
  have hlt1 : j.1 + m₁.1 * l < v := by rw [hvl]; nlinarith [j.2, m₁.2]
  have hlt2 : j.1 + m₂.1 * l < v := by rw [hvl]; nlinarith [j.2, m₂.2]
  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
  have hm : m₁.1 * l = m₂.1 * l := by omega
  exact Fin.ext (Nat.eq_of_mul_eq_mul_right hl_pos hm)

/-- The `j`-th cyclic partition block `{ j + m * l mod v | m < k }`. -/
def cyclicPartBlock {v k l : ℕ} [NeZero v] (hvl : v = k * l) (hl_pos : 0 < l) (j : Fin l) :
    Block (ZMod v) k :=
  ⟨Finset.univ.image (fun m : Fin k => ((j.1 + m.1 * l : ℕ) : ZMod v)), by
    rw [Finset.card_image_of_injective _ (cyclic_map_inj hvl hl_pos j), Finset.card_univ, Fintype.card_fin]⟩

lemma mem_cyclicPartBlock {v k l : ℕ} [NeZero v] (hvl : v = k * l) (hl_pos : 0 < l)
    (j : Fin l) (x : ZMod v) :
    x ∈ (cyclicPartBlock hvl hl_pos j).1 ↔ x.val % l = j.1 := by
  simp only [cyclicPartBlock, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨m, rfl⟩
    have hlt : j.1 + m.1 * l < v := by rw [hvl]; nlinarith [j.2, m.2]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
  · intro hmod
    have hdiv : x.val / l < k := by
      have hxlt : x.val < k * l := by have := x.val_lt; omega
      exact (Nat.div_lt_iff_lt_mul hl_pos).mpr (by linarith)
    refine ⟨⟨x.val / l, hdiv⟩, ?_⟩
    have hdecomp : j.1 + (x.val / l) * l = x.val := by
      have := Nat.mod_add_div x.val l
      rw [hmod] at this
      linarith
    rw [hdecomp, ZMod.natCast_zmod_val]

/-- The set of `l` cyclic partition blocks in `ZMod v`. -/
def cyclicPartBlocks {v k l : ℕ} [NeZero v] (hvl : v = k * l) (hl_pos : 0 < l) :
    Finset (Block (ZMod v) k) :=
  Finset.univ.image (cyclicPartBlock hvl hl_pos)

lemma steiner_cyclicPartBlocks {v k l : ℕ} [NeZero v] (hvl : v = k * l) (hl_pos : 0 < l) :
    SteinerSystem (ZMod v) 1 k (cyclicPartBlocks hvl hl_pos) := by
  intro C
  obtain ⟨x, hCeq⟩ := Finset.card_eq_one.mp C.2
  let j₀ : Fin l := ⟨x.val % l, Nat.mod_lt _ hl_pos⟩
  rw [Finset.card_eq_one]
  refine ⟨cyclicPartBlock hvl hl_pos j₀, ?_⟩
  ext B
  simp only [Finset.mem_filter, Finset.mem_singleton, cyclicPartBlocks, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨j, rfl⟩, hCB⟩
    have hxB : x ∈ (cyclicPartBlock hvl hl_pos j).1 := hCB (by rw [hCeq]; simp)
    have hj : j = j₀ := Fin.ext ((mem_cyclicPartBlock hvl hl_pos j x).mp hxB).symm
    rw [hj]
  · rintro rfl
    refine ⟨⟨j₀, rfl⟩, ?_⟩
    rw [hCeq, Finset.singleton_subset_iff, mem_cyclicPartBlock]

lemma zmodTrans_smul_cyclicPartBlock {v k l : ℕ} [NeZero v] (hvl : v = k * l) (hl_pos : 0 < l)
    (a : ZMod v) (j : Fin l) :
    zmodTrans a • cyclicPartBlock hvl hl_pos j =
      cyclicPartBlock hvl hl_pos ⟨(j.1 + a.val) % l, Nat.mod_lt _ hl_pos⟩ := by
  apply Subtype.ext; ext x
  rw [mem_perm_smul_block, mem_cyclicPartBlock, mem_cyclicPartBlock]
  change (x - a).val % l = j.1 ↔ x.val % l = (j.1 + a.val) % l
  have hl_dvd_v : l ∣ v := ⟨k, by rw [hvl]; ring⟩
  have hval_sub : (x - a).val % l = (x.val + (v - a.val)) % l := by
    have h1 : x - a = ((x.val + (v - a.val) : ℕ) : ZMod v) := by
      push_cast
      rw [Nat.cast_sub (le_of_lt a.val_lt), ZMod.natCast_self, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val]
      ring
    rw [h1, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hl_dvd_v]
  have hadd_v_mod : ∀ n : ℕ, (n + v) % l = n % l := fun n => by
    obtain ⟨q, hq⟩ := hl_dvd_v
    rw [hq, Nat.add_mul_mod_self_left]
  rw [hval_sub]
  constructor
  · intro h
    have h1 : (j.1 + a.val) % l = ((x.val + (v - a.val)) + a.val) % l := by
      rw [← h, Nat.mod_add_mod]
    have h2 : (x.val + (v - a.val)) + a.val = x.val + v := by
      have := le_of_lt a.val_lt; omega
    rw [h1, h2, hadd_v_mod]
  · intro h
    have h1 : (x.val + (v - a.val)) % l = ((j.1 + a.val) + (v - a.val)) % l := by
      rw [Nat.add_mod, h, ← Nat.add_mod]
    have h2 : (j.1 + a.val) + (v - a.val) = j.1 + v := by
      have := le_of_lt a.val_lt; omega
    rw [h1, h2, hadd_v_mod, Nat.mod_eq_of_lt j.2]

lemma mem_cyclicPartBlocks_iff_orbit {v k l : ℕ} [NeZero v] (hvl : v = k * l) (hl_pos : 0 < l)
    (B : Block (ZMod v) k) :
    B ∈ cyclicPartBlocks hvl hl_pos ↔
      ∃ g ∈ cyclicTransGroup v, g • cyclicPartBlock hvl hl_pos ⟨0, hl_pos⟩ = B := by
  have hk_pos : 1 ≤ k := by
    have hv : v ≠ 0 := NeZero.ne v
    by_contra h
    have hk0 : k = 0 := by omega
    rw [hk0, zero_mul] at hvl
    exact hv hvl
  simp only [cyclicPartBlocks, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨zmodTrans (j.1 : ZMod v), ⟨(j.1 : ZMod v), rfl⟩, ?_⟩
    rw [zmodTrans_smul_cyclicPartBlock]
    congr 1; apply Fin.ext
    have hjv : j.1 < v := by rw [hvl]; nlinarith [j.2]
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt hjv, Nat.mod_eq_of_lt j.2]
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    refine ⟨⟨(0 + a.val) % l, Nat.mod_lt _ hl_pos⟩, ?_⟩
    exact (zmodTrans_smul_cyclicPartBlock hvl hl_pos a ⟨0, hl_pos⟩).symm

private lemma zmod_sub_mod_eq_of_mod_zero {v k l : ℕ} [NeZero v] (hvl : v = k * l)
    (x a : ZMod v) (ha0 : a.val % l = 0) :
    (x - a).val % l = x.val % l := by
  have hl_dvd_v : l ∣ v := ⟨k, by rw [hvl]; ring⟩
  have h1 : x - a = ((x.val + (v - a.val) : ℕ) : ZMod v) := by
    push_cast
    rw [Nat.cast_sub (le_of_lt a.val_lt), ZMod.natCast_self, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val]
    ring
  rw [h1, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hl_dvd_v]
  have h2 : (x.val + (v - a.val) + a.val) % l = (x.val + (v - a.val)) % l := by
    rw [Nat.add_mod, ha0, add_zero, Nat.mod_mod]
  rw [← h2]
  have h3 : x.val + (v - a.val) + a.val = x.val + v := by
    have := le_of_lt a.val_lt; omega
  have hadd_v_mod : ∀ n : ℕ, (n + v) % l = n % l := fun n => by
    obtain ⟨q, hq⟩ := hl_dvd_v
    rw [hq, Nat.add_mul_mod_self_left]
  rw [h3, hadd_v_mod]

private lemma exists_cyclic_seed {v k l : ℕ} [NeZero v]
    (hvl : v = k * l) (hl2 : 2 ≤ l) (hvk : 2 ≤ v - k)
    (hv_le : k + 2 ≤ Fintype.card (ZMod v)) :
    let B₀ := cyclicPartBlock hvl (by omega : 0 < l) ⟨0, by omega⟩
    ∃ w : stdCompSubmodule B₀, w ≠ 0 ∧
      ∀ a : ZMod v, zmodTrans a • B₀ = B₀ →
        (stdCompU hv_le (zmodTrans a) B₀).1 * stdCompProj hv_le B₀ w *
          star (stdCompU hv_le (zmodTrans a) B₀).1 = stdCompProj hv_le B₀ w := by
  classical
  have hl_pos : 0 < l := by omega
  let j0 : Fin l := ⟨0, hl_pos⟩
  let B₀ : Block (ZMod v) k := cyclicPartBlock hvl hl_pos j0
  have hstab_iff : ∀ a : ZMod v, zmodTrans a • B₀ = B₀ ↔ a.val % l = 0 := by
    intro a
    rw [zmodTrans_smul_cyclicPartBlock]
    constructor
    · intro h
      have h1 : (0 : ZMod v) ∈ (cyclicPartBlock hvl hl_pos ⟨(0 + a.val) % l, Nat.mod_lt _ hl_pos⟩).1 := by
        rw [h, mem_cyclicPartBlock]; simp [j0]
      rw [mem_cyclicPartBlock] at h1
      simpa using h1.symm
    · intro h
      congr 1; apply Fin.ext; simpa [j0] using h
  by_cases hl3 : 3 ≤ l
  · -- Case `l ≥ 3`: difference of indicator functions of `partBlock 1` and `partBlock 2` (paper line 214).
    let j1 : Fin l := ⟨1, by omega⟩
    let j2 : Fin l := ⟨2, by omega⟩
    let wFun : ZMod v → ℂ := fun x =>
      if x.val % l = 1 then 1 else if x.val % l = 2 then -1 else 0
    have hw_zero : ∀ x ∈ B₀.1, wFun x = 0 := by
      intro x hx
      have hx0 : x.val % l = 0 := (mem_cyclicPartBlock hvl hl_pos j0 x).mp hx
      simp [wFun, hx0]
    have hw_sum : ∑ x : ZMod v, wFun x = 0 := by
      have h1 : ∑ x : ZMod v, (if x.val % l = 1 then (1 : ℂ) else 0) = (k : ℂ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hf : Finset.univ.filter (fun x : ZMod v => x.val % l = 1) = (cyclicPartBlock hvl hl_pos j1).1 := by
          ext x; simp [mem_cyclicPartBlock, j1]
        rw [hf, (cyclicPartBlock hvl hl_pos j1).2]
      have h2 : ∑ x : ZMod v, (if x.val % l = 2 then (1 : ℂ) else 0) = (k : ℂ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hf : Finset.univ.filter (fun x : ZMod v => x.val % l = 2) = (cyclicPartBlock hvl hl_pos j2).1 := by
          ext x; simp [mem_cyclicPartBlock, j2]
        rw [hf, (cyclicPartBlock hvl hl_pos j2).2]
      have hsplit : ∀ x : ZMod v, wFun x =
          (if x.val % l = 1 then (1 : ℂ) else 0) - (if x.val % l = 2 then (1 : ℂ) else 0) := fun x => by
        dsimp [wFun]
        by_cases h1' : x.val % l = 1
        · simp [h1']
        · by_cases h2' : x.val % l = 2
          · simp [h1', h2']
          · simp [h1', h2']
      simp_rw [hsplit, Finset.sum_sub_distrib, h1, h2, sub_self]
    let w : stdCompSubmodule B₀ := ⟨(WithLp.equiv 2 (ZMod v → ℂ)).symm wFun, hw_zero, hw_sum⟩
    have hw_ne : w ≠ 0 := by
      intro h0
      have h1 := congrFun (congrArg (fun z : stdCompSubmodule B₀ => (z.1 : ZMod v → ℂ)) h0) (1 : ZMod v)
      have hv2 : 2 ≤ v := by omega
      have hval1 : (1 : ZMod v).val = 1 := ZMod.val_one'' (by omega)
      change wFun 1 = 0 at h1
      have hmod1 : (1 : ZMod v).val % l = 1 := by rw [hval1, Nat.mod_eq_of_lt (by omega)]
      simp [wFun, hmod1] at h1
    refine ⟨w, hw_ne, fun a ha => ?_⟩
    have ha0 : a.val % l = 0 := (hstab_iff a).mp ha
    have hfix : (stdCompTransport (zmodTrans a) B₀ w).1 = ((1 : ℂ) • w).1 := by
      ext x
      change wFun (x - a) = 1 * wFun x
      simp [wFun, zmod_sub_mod_eq_of_mod_zero hvl x a ha0]
    exact stdCompProj_transport_stab hv_le (zmodTrans a) B₀ w 1 (by simp) ha hfix
  · -- Case `l = 2`: `k ≥ 2`, nontrivial character `m ↦ exp(2πi m / k)` on `partBlock 1` (paper line 214).
    have hl_eq : l = 2 := by omega
    have hk2 : 2 ≤ k := by
      have hv : k + 2 ≤ v := by have := hv_le; rw [ZMod.card] at this; omega
      nlinarith
    let ζ : ℂ := Complex.exp ((2 * Real.pi / (k : ℝ) : ℝ) * Complex.I)
    have hζ_norm : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hζ_pow : ∀ m : ℕ, ζ ^ m = Complex.exp ((2 * Real.pi * (m : ℝ) / (k : ℝ) : ℝ) * Complex.I) := by
      intro m
      dsimp [ζ]
      rw [← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    have hζ_k : ζ ^ k = 1 := by
      rw [hζ_pow]
      have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have harg : (2 * Real.pi * (k : ℝ) / (k : ℝ) : ℝ) = 2 * Real.pi := by field_simp [hkR]
      rw [harg]
      simpa [mul_assoc] using Complex.exp_two_pi_mul_I
    have hζ_ne1 : ζ ≠ 1 := by
      dsimp [ζ]
      intro hexp
      rw [Complex.exp_eq_one_iff] at hexp
      rcases hexp with ⟨m, hm⟩
      have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h1 : (2 * Real.pi : ℂ) / (k : ℂ) = (m : ℂ) * (2 * Real.pi : ℂ) := by
        apply mul_right_cancel₀ hI
        simpa [mul_assoc] using hm
      have h2 : (1 : ℂ) = (m : ℂ) * (k : ℂ) := by
        have h3 := (div_eq_iff hkC).mp h1
        apply mul_right_cancel₀ (mul_ne_zero (two_ne_zero (α := ℂ)) hpi)
        linear_combination h3
      have hZ : (1 : ℤ) = m * (k : ℤ) := by exact_mod_cast h2
      have hdvd1 : (k : ℤ) ∣ 1 := ⟨m, by linarith⟩
      have hle1 : k ≤ 1 := by
        have := Int.le_of_dvd (by decide : (0 : ℤ) < 1) hdvd1; omega
      omega
    let j1 : Fin l := ⟨1, by omega⟩
    let wFun : ZMod v → ℂ := fun x =>
      if x.val % l = 1 then ζ ^ (x.val / l) else 0
    have hw_zero : ∀ x ∈ B₀.1, wFun x = 0 := by
      intro x hx
      have hx0 : x.val % l = 0 := (mem_cyclicPartBlock hvl hl_pos j0 x).mp hx
      simp [wFun, hx0]
    have hw_sum : ∑ x : ZMod v, wFun x = 0 := by
      have hsub : ∑ x : ZMod v, wFun x = ∑ x ∈ (cyclicPartBlock hvl hl_pos j1).1, wFun x := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
        have hne : x.val % l ≠ 1 := fun h => hx ((mem_cyclicPartBlock hvl hl_pos j1 x).mpr h)
        simp [wFun, hne]
      rw [hsub]
      dsimp [cyclicPartBlock]
      rw [Finset.sum_image (fun m₁ _ m₂ _ h => cyclic_map_inj hvl hl_pos j1 h)]
      have hterm : ∀ m : Fin k, wFun ((j1.1 + m.1 * l : ℕ) : ZMod v) = ζ ^ m.1 := by
        intro m
        have hlt : j1.1 + m.1 * l < v := by rw [hvl]; nlinarith [j1.2, m.2]
        have hval : (((j1.1 + m.1 * l : ℕ) : ZMod v)).val = 1 + m.1 * l := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        have hmod : (1 + m.1 * l) % l = 1 := by
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        have hdiv : (1 + m.1 * l) / l = m.1 := by
          rw [Nat.add_mul_div_right _ _ hl_pos, Nat.div_eq_of_lt (by omega : 1 < l), zero_add]
        dsimp only [wFun]
        rw [hval, hmod, if_pos rfl, hdiv]
      simp_rw [hterm]
      have hgeom : (ζ - 1) * ∑ m : Fin k, ζ ^ m.1 = 0 := by
        rw [Fin.sum_univ_eq_sum_range (fun m => ζ ^ m), mul_comm, geom_sum_mul, hζ_k, sub_self]
      exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hζ_ne1)
    let w : stdCompSubmodule B₀ := ⟨(WithLp.equiv 2 (ZMod v → ℂ)).symm wFun, hw_zero, hw_sum⟩
    have hw_ne : w ≠ 0 := by
      intro h0
      have h1 := congrFun (congrArg (fun z : stdCompSubmodule B₀ => (z.1 : ZMod v → ℂ)) h0) (1 : ZMod v)
      have hv2 : 2 ≤ v := by omega
      have hval1 : (1 : ZMod v).val = 1 := ZMod.val_one'' (by omega)
      change wFun 1 = 0 at h1
      have hmod1 : (1 : ZMod v).val % l = 1 := by rw [hval1, Nat.mod_eq_of_lt (by omega)]
      have hdiv1 : (1 : ZMod v).val / l = 0 := by rw [hval1, Nat.div_eq_of_lt (by omega)]
      simp [wFun, hmod1, hdiv1] at h1
    refine ⟨w, hw_ne, fun a ha => ?_⟩
    have ha0 : a.val % l = 0 := (hstab_iff a).mp ha
    let t_shift : ℕ := a.val / l
    have ha_eq : a.val = t_shift * l := by
      have := Nat.mod_add_div a.val l
      rw [ha0, zero_add, mul_comm] at this
      exact this.symm
    let phase : ℂ := (ζ ^ t_shift)⁻¹
    have hphase_norm : ‖phase‖ = 1 := by
      simp [phase, hζ_norm]
    have htrans_val : (stdCompTransport (zmodTrans a) B₀ w).1 = (phase • w).1 := by
      ext x
      change wFun (x - a) = phase * wFun x
      have hmod_eq : (x - a).val % l = x.val % l := zmod_sub_mod_eq_of_mod_zero hvl x a ha0
      dsimp [wFun]
      by_cases hx1 : x.val % l = 1
      · rw [if_pos (hmod_eq.trans hx1), if_pos hx1]
        have hadd_mod : ((x - a).val / l + t_shift) % k = x.val / l := by
          have h1 : (x - a).val + a.val = x.val ∨ (x - a).val + a.val = x.val + v := by
            have hval_add : ((x - a) + a).val = x.val := by simp
            rw [ZMod.val_add] at hval_add
            have hlt : (x - a).val + a.val < 2 * v := by
              have := (x - a).val_lt; have := a.val_lt; omega
            by_cases hltv : (x - a).val + a.val < v
            · left; rwa [Nat.mod_eq_of_lt hltv] at hval_add
            · right
              have hmodv : ((x - a).val + a.val) % v = (x - a).val + a.val - v := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [hmodv] at hval_add; omega
          have hxl : x.val = 1 + (x.val / l) * l := by
            have := Nat.mod_add_div x.val l; rw [hx1] at this; linarith
          have hxal : (x - a).val = 1 + ((x - a).val / l) * l := by
            have := Nat.mod_add_div (x - a).val l; rw [hmod_eq, hx1] at this; linarith
          have hxdiv_lt : x.val / l < k := by
            have hxlt : x.val < k * l := by have := x.val_lt; omega
            exact (Nat.div_lt_iff_lt_mul hl_pos).mpr (by linarith)
          rcases h1 with h1 | h1
          · have heq : ((x - a).val / l + t_shift) * l = (x.val / l) * l := by
              rw [add_mul]; linarith [h1, hxl, hxal, ha_eq]
            have hq := Nat.eq_of_mul_eq_mul_right hl_pos heq
            rw [hq, Nat.mod_eq_of_lt hxdiv_lt]
          · have heq : ((x - a).val / l + t_shift) * l = (x.val / l + k) * l := by
              have h1' : (x - a).val + a.val = x.val + k * l := by rw [← hvl]; exact h1
              rw [add_mul, add_mul]; linarith [h1', hxl, hxal, ha_eq]
            have hq := Nat.eq_of_mul_eq_mul_right hl_pos heq
            rw [hq, Nat.add_mod_right, Nat.mod_eq_of_lt hxdiv_lt]
        have hpow_mod : ∀ n : ℕ, ζ ^ n = ζ ^ (n % k) := fun n => by
          conv_lhs => rw [← Nat.div_add_mod n k]
          rw [pow_add, pow_mul, hζ_k, one_pow, one_mul]
        have hmul_eq : ζ ^ ((x - a).val / l) * ζ ^ t_shift = ζ ^ (x.val / l) := by
          rw [← pow_add, hpow_mod, hadd_mod]
        have hne0 : ζ ^ t_shift ≠ 0 := by
          intro h0
          have : ζ = 0 := pow_eq_zero h0
          rw [this] at hζ_norm; norm_num at hζ_norm
        dsimp [phase]
        rw [← hmul_eq, mul_comm (ζ ^ ((x - a).val / l)), inv_mul_cancel_left₀ hne0]
      · rw [if_neg (by rwa [hmod_eq]), if_neg hx1, mul_zero]
    exact stdCompProj_transport_stab hv_le (zmodTrans a) B₀ w phase hphase_norm ha htrans_val

/-- **Theorem 7 (paper line 203)**:
Suppose `1 ≤ k`, `k ∣ v`, and `v - k ≥ 2`. In the standard complement representation on
`X = ZMod v` (`d = v - k - 1`):
1. Every strength-1 element satisfies `esize(χ) ≥ v (v - k - 1) / k`.
2. There exists a `cyclicTransGroup v`-invariant rank-one strength-1 element supported on a
   Steiner `1-(v, k, 1)` partition attaining `v (v - k - 1) / k` (noncentral whenever `d > 1`).
3. Every central strength-1 element satisfies `esize(χ) ≥ v (v - k - 1)² / k`.
4. There exists a central strength-1 element supported on the same partition attaining
   `v (v - k - 1)² / k`. -/
theorem theorem7_cyclic_partitions {v k : ℕ} (hk_pos : 1 ≤ k) (hdvd : k ∣ v)
    (hvk : 2 ≤ v - k) :
    haveI : NeZero v := ⟨by omega⟩
    let hv_le : k + 2 ≤ Fintype.card (ZMod v) := by rw [ZMod.card]; omega
    let D := stdCompData (X := ZMod v) (k := k) hk_pos hv_le
    let minVal : ℝ := ((v : ℝ) * ((v : ℝ) - (k : ℝ) - 1)) / (k : ℝ)
    let centMinVal : ℝ := ((v : ℝ) * ((v : ℝ) - (k : ℝ) - 1) ^ 2) / (k : ℝ)
    (∀ χ : QJAlg (ZMod v) k (Fin (Fintype.card (ZMod v) - k - 1)),
      D.HasStrength 1 χ → minVal ≤ D.esize χ) ∧
    (∃ χ : QJAlg (ZMod v) k (Fin (Fintype.card (ZMod v) - k - 1)),
      (∀ g ∈ cyclicTransGroup v, D.act g χ = χ) ∧
      D.HasStrength 1 χ ∧
      SteinerSystem (ZMod v) 1 k (support χ) ∧
      (∀ B ∈ support χ, (χ B).rank = 1) ∧
      D.esize χ = minVal ∧
      (1 < v - k - 1 → ¬ IsCentral χ)) ∧
    (∀ χ : QJAlg (ZMod v) k (Fin (Fintype.card (ZMod v) - k - 1)),
      D.HasStrength 1 χ → IsCentral χ → centMinVal ≤ D.esize χ) ∧
    (∃ χ : QJAlg (ZMod v) k (Fin (Fintype.card (ZMod v) - k - 1)),
      IsCentral χ ∧
      D.HasStrength 1 χ ∧
      SteinerSystem (ZMod v) 1 k (support χ) ∧
      D.esize χ = centMinVal) := by
  classical
  haveI : NeZero v := ⟨by omega⟩
  intro hv_le D minVal centMinVal
  obtain ⟨l, hvl⟩ := hdvd
  have hl2 : 2 ≤ l := by
    by_contra hlt
    have hl1 : l ≤ 1 := by omega
    have hvge : k + 2 ≤ v := by omega
    nlinarith
  have hl_pos : 0 < l := by omega
  have hcardX : Fintype.card (ZMod v) = v := ZMod.card v
  have hdim_cast : (Fintype.card (Fin (Fintype.card (ZMod v) - k - 1)) : ℝ) =
      (v : ℝ) - (k : ℝ) - 1 := by
    rw [Fintype.card_fin, hcardX, Nat.cast_sub (by omega : 1 ≤ v - k),
      Nat.cast_sub (by omega : k ≤ v), Nat.cast_one]
  have hRt1 : R_t (Fintype.card (ZMod v)) k 1 = (v : ℝ) / (k : ℝ) := by
    unfold R_t
    rw [hcardX, Nat.choose_one_right, Nat.choose_one_right]
  have hmin_eq : (Fintype.card (Fin (Fintype.card (ZMod v) - k - 1)) : ℝ) *
      R_t (Fintype.card (ZMod v)) k 1 = minVal := by
    rw [hdim_cast, hRt1]; dsimp [minVal]; ring
  have hcent_eq : ((Fintype.card (Fin (Fintype.card (ZMod v) - k - 1)) : ℝ) ^ 2) *
      R_t (Fintype.card (ZMod v)) k 1 = centMinVal := by
    rw [hdim_cast, hRt1]; dsimp [centMinVal]; ring
  have hpart1 : ∀ χ, D.HasStrength 1 χ → minVal ≤ D.esize χ := fun χ hχ => by
    rw [← hmin_eq]
    exact trace_bound_general D le_rfl hχ
  have hpart3 : ∀ χ, D.HasStrength 1 χ → IsCentral χ → centMinVal ≤ D.esize χ := fun χ hχ hcent => by
    rw [← hcent_eq]
    exact trace_bound_central D le_rfl hχ hcent
  let partBlocks := cyclicPartBlocks hvl hl_pos
  have hsteiner : SteinerSystem (ZMod v) 1 k partBlocks := steiner_cyclicPartBlocks hvl hl_pos
  let B₀ := cyclicPartBlock hvl hl_pos ⟨0, hl_pos⟩
  have horbit_eq := mem_cyclicPartBlocks_iff_orbit hvl hl_pos
  have hpart4 : ∃ χ, IsCentral χ ∧ D.HasStrength 1 χ ∧ SteinerSystem (ZMod v) 1 k (support χ) ∧
      D.esize χ = centMinVal := by
    have hc := central_of_steiner_hasStrength D (t := 1) (S := partBlocks) le_rfl hk_pos hsteiner
      (c := 1) zero_lt_one
    refine ⟨_, hc.1, hc.2.1, ?_, ?_⟩
    · rw [hc.2.2.1]; exact hsteiner
    · rw [hc.2.2.2, hcent_eq]
  obtain ⟨w, hw_ne, hw_stab⟩ := exists_cyclic_seed hvl hl2 hvk hv_le
  let P₀ := stdCompProj hv_le B₀ w
  let χ : QJAlg (ZMod v) k (Fin (Fintype.card (ZMod v) - k - 1)) := fun B =>
    if hB : B ∈ partBlocks then
      let g := Classical.choose ((horbit_eq B).mp hB)
      (D.U g B₀).1 * P₀ * star (D.U g B₀).1
    else 0
  have hχ_eq : ∀ a : ZMod v,
      χ (zmodTrans a • B₀) = (D.U (zmodTrans a) B₀).1 * P₀ * star (D.U (zmodTrans a) B₀).1 := by
    intro a
    have hmem : zmodTrans a • B₀ ∈ partBlocks := (horbit_eq _).mpr ⟨zmodTrans a, ⟨a, rfl⟩, rfl⟩
    dsimp [χ]; rw [dif_pos hmem]
    set g₁ := Classical.choose ((horbit_eq _).mp hmem)
    have hg₁ := Classical.choose_spec ((horbit_eq _).mp hmem)
    obtain ⟨a₁, ha₁⟩ := hg₁.1
    change g₁ = zmodTrans a₁ at ha₁
    have hdiff : zmodTrans (a₁ - a) • B₀ = B₀ := by
      have h1 : zmodTrans a * zmodTrans (a₁ - a) = zmodTrans a₁ := by
        rw [← zmodTrans_add]; congr 1; ring
      have h2 : zmodTrans a • (zmodTrans (a₁ - a) • B₀) = zmodTrans a • B₀ := by
        rw [← mul_smul, h1, ← ha₁, hg₁.2]
      exact (MulAction.toPerm (zmodTrans a)).injective h2
    have hg₁_eq : g₁ = zmodTrans a * zmodTrans (a₁ - a) := by
      rw [ha₁, ← zmodTrans_add]; congr 1; ring
    rw [hg₁_eq, D.U_mul, hdiff]
    simp only [Submonoid.coe_mul, star_mul, Matrix.mul_assoc]
    have hw' : (D.U (zmodTrans (a₁ - a)) B₀).1 * P₀ * star (D.U (zmodTrans (a₁ - a)) B₀).1 = P₀ :=
      hw_stab (a₁ - a) hdiff
    calc
      (D.U (zmodTrans a) B₀).1 * ((D.U (zmodTrans (a₁ - a)) B₀).1 *
          (P₀ * (star (D.U (zmodTrans (a₁ - a)) B₀).1 * star (D.U (zmodTrans a) B₀).1)))
          = (D.U (zmodTrans a) B₀).1 *
              ((D.U (zmodTrans (a₁ - a)) B₀).1 * P₀ * star (D.U (zmodTrans (a₁ - a)) B₀).1) *
              star (D.U (zmodTrans a) B₀).1 := by simp only [Matrix.mul_assoc]
      _ = (D.U (zmodTrans a) B₀).1 * P₀ * star (D.U (zmodTrans a) B₀).1 := by rw [hw']
      _ = (D.U (zmodTrans a) B₀).1 * (P₀ * star (D.U (zmodTrans a) B₀).1) := by rw [Matrix.mul_assoc]
  have hχ_inv : ∀ g ∈ cyclicTransGroup v, D.act g χ = χ := by
    rintro _ ⟨a, rfl⟩
    funext B
    by_cases hB : B ∈ partBlocks
    · obtain ⟨_, ⟨b, rfl⟩, rfl⟩ := (horbit_eq B).mp hB
      have hinv_smul : (zmodTrans a)⁻¹ • (zmodTrans b • B₀) = zmodTrans (b - a) • B₀ := by
        rw [← mul_smul]
        congr 1; ext x; change (x + b) - a = x + (b - a); ring
      dsimp [QJData.act]
      rw [hinv_smul, hχ_eq (b - a), hχ_eq b]
      have hU : D.U (zmodTrans a) (zmodTrans (b - a) • B₀) * D.U (zmodTrans (b - a)) B₀ =
          D.U (zmodTrans b) B₀ := by
        rw [← D.U_mul, ← zmodTrans_add]; congr 2; ring
      calc
        (D.U (zmodTrans a) (zmodTrans (b - a) • B₀)).1 *
            ((D.U (zmodTrans (b - a)) B₀).1 * P₀ * star (D.U (zmodTrans (b - a)) B₀).1) *
            star (D.U (zmodTrans a) (zmodTrans (b - a) • B₀)).1
            = (D.U (zmodTrans a) (zmodTrans (b - a) • B₀) * D.U (zmodTrans (b - a)) B₀).1 * P₀ *
                star (D.U (zmodTrans a) (zmodTrans (b - a) • B₀) * D.U (zmodTrans (b - a)) B₀).1 := by
              simp only [Submonoid.coe_mul, star_mul, Matrix.mul_assoc]
        _ = (D.U (zmodTrans b) B₀).1 * P₀ * star (D.U (zmodTrans b) B₀).1 := by rw [hU]
    · have hBnot : (zmodTrans a)⁻¹ • B ∉ partBlocks := by
        intro hmem
        obtain ⟨_, ⟨b, rfl⟩, heq⟩ := (horbit_eq _).mp hmem
        apply hB
        rw [horbit_eq]
        refine ⟨zmodTrans (a + b), ⟨a + b, rfl⟩, ?_⟩
        rw [zmodTrans_add, mul_smul, heq, smul_inv_smul]
      dsimp [QJData.act, χ]
      rw [dif_neg hB, dif_neg hBnot]; simp
  have hP₀_pos : P₀.PosSemidef := stdCompProj_posSemidef hv_le B₀ w
  have hP₀_ne : P₀ ≠ 0 := stdCompProj_ne_zero hv_le B₀ hw_ne
  have hP₀_rank : P₀.rank = 1 := stdCompProj_rank hv_le B₀ hw_ne
  have hP₀_trpos : 0 < P₀.trace.re := (posSemidef_trace_re_pos_iff hP₀_pos).mpr hP₀_ne
  have hχ_pos : D.IsPosNonzero χ := by
    refine ⟨fun B => ?_, ?_⟩
    · by_cases hB : B ∈ partBlocks
      · obtain ⟨_, ⟨a, rfl⟩, rfl⟩ := (horbit_eq B).mp hB
        rw [hχ_eq a]; exact posSemidef_conj_unitary hP₀_pos _
      · dsimp [χ]; rw [dif_neg hB]; exact Matrix.PosSemidef.zero
    · intro h0
      have h1 : χ B₀ = P₀ := by
        have := hχ_eq 0
        simpa [zmodTrans_zero, D.U_one] using this
      exact hP₀_ne (h1.symm.trans (congrFun h0 B₀))
  have hχ_str : D.HasStrength 1 χ :=
    D.hasStrength_of_pointTransitive hk_pos (isPointTransitive_cyclicTransGroup_one v) hχ_pos hχ_inv
  have hχ_supp : support χ = partBlocks := by
    ext B
    rw [mem_support]
    by_cases hB : B ∈ partBlocks
    · simp only [hB, iff_true]
      obtain ⟨_, ⟨a, rfl⟩, rfl⟩ := (horbit_eq B).mp hB
      rw [hχ_eq a]
      intro h0
      have htr : P₀.trace = 0 := by
        rw [← trace_conj_unitary (D.U (zmodTrans a) B₀) P₀, h0, Matrix.trace_zero]
      exact hP₀_ne ((posSemidef_eq_zero_iff_trace_re_eq_zero hP₀_pos).mpr (by simp [htr]))
    · simp only [hB, iff_false, not_not]; dsimp [χ]; rw [dif_neg hB]
  have hχ_trace : ∀ B ∈ support χ, (χ B).trace.re = P₀.trace.re := by
    intro B hB
    rw [hχ_supp] at hB
    obtain ⟨_, ⟨a, rfl⟩, rfl⟩ := (horbit_eq B).mp hB
    rw [hχ_eq a, trace_conj_unitary]
  have hχ_rank : ∀ B ∈ support χ, (χ B).rank = 1 := by
    intro B hB
    rw [hχ_supp] at hB
    obtain ⟨_, ⟨a, rfl⟩, rfl⟩ := (horbit_eq B).mp hB
    rw [hχ_eq a, rank_conj_unitary, hP₀_rank]
  have hχ_esize : D.esize χ = minVal := by
    rw [← hmin_eq, trace_bound_general_eq_iff D le_rfl hχ_str]
    exact ⟨⟨P₀.trace.re, hP₀_trpos, hχ_trace⟩, hχ_rank, hχ_supp ▸ hsteiner⟩
  have hχ_noncent : 1 < v - k - 1 → ¬ IsCentral χ := fun hd => by
    have hB₀_supp : B₀ ∈ support χ := hχ_supp ▸ (horbit_eq B₀).mpr ⟨1, (cyclicTransGroup v).one_mem, one_smul _ _⟩
    exact not_isCentral_of_rank_one (by rw [Fintype.card_fin, hcardX]; exact hd)
      (mem_support.mp hB₀_supp) (hχ_rank B₀ hB₀_supp)
  exact ⟨hpart1, ⟨χ, hχ_inv, hχ_str, hχ_supp ▸ hsteiner, hχ_rank, hχ_esize, hχ_noncent⟩, hpart3, hpart4⟩

end CyclicPartitions

end QuantumJohnson
