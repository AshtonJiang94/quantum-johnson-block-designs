import QuantumJohnson.MatrixPurity
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Basic

open scoped Matrix BigOperators ComplexOrder

namespace QuantumJohnson

/-!
# §2. Definitions and Group Averaging

Formalizes the quantum Johnson block-design framework of Misawa as presented in §2 of
*Optimal Quantum Johnson Block Designs: Orbit Decomposition, Steiner Supports, and Stability*:
- `Block X k`: k-element subsets of a finite v-point set `X`.
- `QJData X k ι`: induced unitary block bundle with d-dimensional fibers (`d = Fintype.card ι`)
  and irreducible G-action (`A^G = ℂ · 1`).
- `h`, `hReal`, `IsPos`, `IsPosNonzero`, `esize`, `avgOp`, `HasStrength`.
- **Lemma 1** (`avgOp_comp_eq_top`): `H * K = G → P_H ∘ P_K = P_G` on any linear `G`-representation.
- **Lemma 2** (`hasStrength_of_pointTransitive`): point-t-transitivity of `K` implies every
  `K`-invariant nonzero positive element has strength `t`.
-/

section Blocks

/-- The set of `k`-element blocks `ℬ = \binom{X}{k}`. -/
abbrev Block (X : Type*) (k : ℕ) := { B : Finset X // B.card = k }

instance instFintypeBlock (X : Type*) [Fintype X] [DecidableEq X] (k : ℕ) :
    Fintype (Block X k) :=
  Fintype.ofEquiv (Finset.powersetCard k (Finset.univ : Finset X))
    { toFun := fun B => ⟨B.1, (Finset.mem_powersetCard.mp B.2).2⟩
      invFun := fun B => ⟨B.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, B.2⟩⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

lemma card_block (X : Type*) [Fintype X] [DecidableEq X] (k : ℕ) :
    Fintype.card (Block X k) = (Fintype.card X).choose k := by
  have e : Block X k ≃ Finset.powersetCard k (Finset.univ : Finset X) :=
    { toFun := fun B => ⟨B.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, B.2⟩⟩
      invFun := fun B => ⟨B.1, (Finset.mem_powersetCard.mp B.2).2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]

/-- The symmetric group `S_v = Equiv.Perm X` acts on `k`-element blocks by image. -/
instance instMulActionPermBlock (X : Type*) (k : ℕ) :
    MulAction (Equiv.Perm X) (Block X k) where
  smul g B := ⟨B.1.map g.toEmbedding, by simp [B.2]⟩
  one_smul B := by
    apply Subtype.ext
    ext x
    change x ∈ B.1.map (1 : Equiv.Perm X).toEmbedding ↔ x ∈ B.1
    simp [Finset.mem_map]
  mul_smul g₁ g₂ B := by
    apply Subtype.ext
    ext x
    change x ∈ B.1.map (g₁ * g₂).toEmbedding ↔ x ∈ (B.1.map g₂.toEmbedding).map g₁.toEmbedding
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨g₂ y, ⟨y, hy, rfl⟩, rfl⟩
    · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨y, hy, rfl⟩

@[simp]
lemma perm_smul_block_val {X : Type*} {k : ℕ} (g : Equiv.Perm X) (B : Block X k) :
    (g • B).1 = B.1.map g.toEmbedding := rfl

lemma mem_perm_smul_block {X : Type*} {k : ℕ} (g : Equiv.Perm X) (B : Block X k) (x : X) :
    x ∈ (g • B).1 ↔ g⁻¹ x ∈ B.1 := by
  simp only [perm_smul_block_val, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro hx
    exact ⟨g⁻¹ x, hx, by simp⟩

/-- Pointwise stabilizer `H_C = { g ∈ S_v | ∀ c ∈ C, g c = c }`. -/
def pointwiseStab (X : Type*) (C : Finset X) : Subgroup (Equiv.Perm X) where
  carrier := { g | ∀ c ∈ C, g c = c }
  mul_mem' {g₁ g₂} h₁ h₂ c hc := by
    change g₁ (g₂ c) = c
    rw [h₂ c hc, h₁ c hc]
  one_mem' c _ := rfl
  inv_mem' {g} hg c hc := by
    change g⁻¹ c = c
    exact (g.symm_apply_eq).mpr (hg c hc).symm

lemma mem_pointwiseStab {X : Type*} {C : Finset X} {g : Equiv.Perm X} :
    g ∈ pointwiseStab X C ↔ ∀ c ∈ C, g c = c := Iff.rfl

/-- Set stabilizer of a block `B` in `S_v`. -/
def blockStab (X : Type*) {k : ℕ} (B : Block X k) : Subgroup (Equiv.Perm X) :=
  MulAction.stabilizer (Equiv.Perm X) B

lemma mem_blockStab {X : Type*} {k : ℕ} {B : Block X k} {g : Equiv.Perm X} :
    g ∈ blockStab X B ↔ g • B = B := Iff.rfl

/-- `K ≤ S_v` is transitive on ordered distinct `t`-tuples of points. -/
def IsPointTransitive (X : Type*) (K : Subgroup (Equiv.Perm X)) (t : ℕ) : Prop :=
  ∀ f₁ f₂ : Fin t ↪ X, ∃ g ∈ K, ∀ i : Fin t, g (f₁ i) = f₂ i

/-- Every subgroup is vacuously 0-transitive on points. -/
lemma isPointTransitive_zero (X : Type*) (K : Subgroup (Equiv.Perm X)) :
    IsPointTransitive X K 0 := by
  intro f₁ f₂
  exact ⟨1, K.one_mem, fun i => Fin.elim0 i⟩

/-- The full symmetric group acts transitively on `k`-element blocks. -/
lemma perm_transitive_block (X : Type*) [Fintype X] [DecidableEq X] {k : ℕ}
    (B₁ B₂ : Block X k) :
    ∃ g : Equiv.Perm X, g • B₁ = B₂ := by
  have hcard : B₁.1.card = B₂.1.card := B₁.2.trans B₂.2.symm
  have hcompl : (Finset.univ \ B₁.1).card = (Finset.univ \ B₂.1).card := by
    rw [Finset.card_sdiff (Finset.subset_univ _), Finset.card_sdiff (Finset.subset_univ _), hcard]
  let e₁ := Finset.equivOfCardEq hcard
  let e₂ := Finset.equivOfCardEq hcompl
  have hmem : ∀ x : X, x ∉ B₁.1 ↔ x ∈ Finset.univ \ B₁.1 := by simp
  have hmem₂ : ∀ x : X, x ∉ B₂.1 ↔ x ∈ Finset.univ \ B₂.1 := by simp
  let toFun : X → X := fun x =>
    if hx : x ∈ B₁.1 then (e₁ ⟨x, hx⟩).1
    else (e₂ ⟨x, (hmem x).mp hx⟩).1
  let invFun : X → X := fun y =>
    if hy : y ∈ B₂.1 then (e₁.symm ⟨y, hy⟩).1
    else (e₂.symm ⟨y, (hmem₂ y).mp hy⟩).1
  let g : Equiv.Perm X :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun x => by
        dsimp [toFun, invFun]
        by_cases hx : x ∈ B₁.1
        · simp [hx, (e₁ ⟨x, hx⟩).2]
        · have hnot : (e₂ ⟨x, (hmem x).mp hx⟩).1 ∉ B₂.1 := by
            have := (e₂ ⟨x, (hmem x).mp hx⟩).2
            exact (hmem₂ _).mpr this
          simp [hx, hnot]
      right_inv := fun y => by
        dsimp [toFun, invFun]
        by_cases hy : y ∈ B₂.1
        · simp [hy, (e₁.symm ⟨y, hy⟩).2]
        · have hnot : (e₂.symm ⟨y, (hmem₂ y).mp hy⟩).1 ∉ B₁.1 := by
            have := (e₂.symm ⟨y, (hmem₂ y).mp hy⟩).2
            exact (hmem _).mpr this
          simp [hy, hnot] }
  refine ⟨g, ?_⟩
  apply Subtype.ext
  ext y
  simp only [perm_smul_block_val, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change toFun x ∈ B₂.1
    simp [toFun, hx, (e₁ ⟨x, hx⟩).2]
  · intro hy
    refine ⟨(e₁.symm ⟨y, hy⟩).1, (e₁.symm ⟨y, hy⟩).2, ?_⟩
    change toFun (e₁.symm ⟨y, hy⟩).1 = y
    simp [toFun, (e₁.symm ⟨y, hy⟩).2]

end Blocks

/-! ### Uniform Group Averaging and Lemma 1 -/

section GroupAveraging

/-- Uniform averaging operator `P_L v = |L|⁻¹ ∑_{g ∈ L} g • v` for a subgroup `L` of a finite group
`G` acting linearly on a `ℂ`-module `V`. -/
noncomputable def avgOp {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [DistribMulAction G V]
    (L : Subgroup G) (v : V) : V := by
  classical
  exact ((Fintype.card L : ℂ)⁻¹) • ∑ g : L, g.1 • v

lemma avgOp_eq_sum {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [DistribMulAction G V]
    (L : Subgroup G) [inst : Fintype L] (v : V) :
    avgOp L v = ((@Fintype.card L inst : ℂ)⁻¹) • ∑ g : L, g.1 • v := by
  unfold avgOp
  convert rfl

lemma avgOp_smul_invariant {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [DistribMulAction G V] [SMulCommClass G ℂ V]
    (L : Subgroup G) (v : V) (h : L) :
    h.1 • avgOp L v = avgOp L v := by
  classical
  rw [avgOp_eq_sum, smul_comm, Finset.smul_sum]
  congr 1
  simp_rw [← mul_smul]
  exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun _ => rfl

lemma avgOp_eq_self_of_invariant {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [DistribMulAction G V]
    (L : Subgroup G) {v : V} (hv : ∀ g ∈ L, g • v = v) :
    avgOp L v = v := by
  classical
  rw [avgOp_eq_sum]
  have hsum : (∑ g : L, g.1 • v) = (Fintype.card L : ℂ) • v := by
    calc
      ∑ g : L, g.1 • v = ∑ _g : L, v := Finset.sum_congr rfl fun g _ => hv g.1 g.2
      _ = (Fintype.card L) • v := by simp
      _ = (Fintype.card L : ℂ) • v := by rw [Nat.cast_smul_eq_nsmul]
  rw [hsum, smul_smul]
  have hpos : (Fintype.card L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [inv_mul_cancel₀ hpos, one_smul]

lemma avgOp_top_eq {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [DistribMulAction G V] (v : V) :
    avgOp (⊤ : Subgroup G) v = ((Fintype.card G : ℂ)⁻¹) • ∑ g : G, g • v := by
  classical
  rw [avgOp_eq_sum]
  let e : (⊤ : Subgroup G) ≃ G := Subgroup.topEquiv.toEquiv
  rw [Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv e _ _ fun _ => rfl

/-- **Lemma 1** (paper line 45): If `H` and `K` are subgroups of a finite group `G` with `HK = G`,
then `P_H P_K = P_G` on every linear `G`-representation. -/
theorem avgOp_comp_eq_top {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [DistribMulAction G V] [SMulCommClass G ℂ V]
    (H K : Subgroup G)
    (hHK : ∀ g : G, ∃ h ∈ H, ∃ k ∈ K, h * k = g) (v : V) :
    avgOp H (avgOp K v) = avgOp (⊤ : Subgroup G) v := by
  classical
  have hfiber_card : ∀ g : G,
      (Finset.univ.filter (fun p : H × K => p.1.1 * p.2.1 = g)).card = Fintype.card ↥(H ⊓ K) := by
    intro g
    obtain ⟨h₀, hh₀, k₀, hk₀, hmul⟩ := hHK g
    let toFun : ↥(H ⊓ K) → { p : H × K // p.1.1 * p.2.1 = g } := fun a =>
      ⟨(⟨h₀ * a.1, H.mul_mem hh₀ a.2.1⟩, ⟨a.1⁻¹ * k₀, K.mul_mem (K.inv_mem a.2.2) hk₀⟩),
        by simp [mul_assoc, hmul]⟩
    let invFun : { p : H × K // p.1.1 * p.2.1 = g } → ↥(H ⊓ K) := fun p =>
      ⟨h₀⁻¹ * p.1.1.1,
        ⟨H.mul_mem (H.inv_mem hh₀) p.1.1.2, by
          have heq : h₀⁻¹ * p.1.1.1 = k₀ * p.1.2.1⁻¹ := by
            have h1 : p.1.1.1 * p.1.2.1 = h₀ * k₀ := p.2.trans hmul.symm
            calc
              h₀⁻¹ * p.1.1.1 = h₀⁻¹ * (p.1.1.1 * p.1.2.1) * p.1.2.1⁻¹ := by group
              _ = h₀⁻¹ * (h₀ * k₀) * p.1.2.1⁻¹ := by rw [h1]
              _ = k₀ * p.1.2.1⁻¹ := by group
          rw [heq]
          exact K.mul_mem hk₀ (K.inv_mem p.1.2.2)⟩⟩
    let e : ↥(H ⊓ K) ≃ { p : H × K // p.1.1 * p.2.1 = g } :=
      { toFun := toFun
        invFun := invFun
        left_inv := fun a => by ext; simp [toFun, invFun]
        right_inv := fun ⟨⟨⟨h, hh⟩, ⟨k, hk⟩⟩, hpg⟩ => by
          apply Subtype.ext
          apply Prod.ext
          · apply Subtype.ext; simp [toFun, invFun]
          · apply Subtype.ext
            simp only [toFun, invFun, mul_inv_rev, inv_inv]
            have h1 : h * k = h₀ * k₀ := hpg.trans hmul.symm
            calc
              h⁻¹ * h₀ * k₀ = h⁻¹ * (h₀ * k₀) := by rw [mul_assoc]
              _ = h⁻¹ * (h * k) := by rw [← h1]
              _ = k := by group }
    rw [← Fintype.card_subtype, ← Fintype.card_congr e]
  have hcard_mul : Fintype.card H * Fintype.card K = Fintype.card G * Fintype.card ↥(H ⊓ K) := by
    calc
      Fintype.card H * Fintype.card K = (Finset.univ : Finset (H × K)).card := by
        simp [Fintype.card_prod]
      _ = ∑ g : G, (Finset.univ.filter (fun p : H × K => p.1.1 * p.2.1 = g)).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := fun p : H × K => p.1.1 * p.2.1)
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      _ = ∑ _g : G, Fintype.card ↥(H ⊓ K) := Finset.sum_congr rfl fun g _ => hfiber_card g
      _ = Fintype.card G * Fintype.card ↥(H ⊓ K) := by simp
  have hsum : (∑ h : H, ∑ k : K, (h.1 * k.1) • v) =
      (Fintype.card ↥(H ⊓ K) : ℂ) • ∑ g : G, g • v := by
    calc
      (∑ h : H, ∑ k : K, (h.1 * k.1) • v)
          = ∑ p : H × K, (p.1.1 * p.2.1) • v := by rw [Fintype.sum_prod_type]
      _ = ∑ g : G, ∑ p ∈ Finset.univ.filter (fun p : H × K => p.1.1 * p.2.1 = g),
            (p.1.1 * p.2.1) • v := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : H × K => p.1.1 * p.2.1)
            (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      _ = ∑ g : G, (Fintype.card ↥(H ⊓ K) : ℂ) • (g • v) := by
          refine Finset.sum_congr rfl fun g _ => ?_
          calc
            ∑ p ∈ Finset.univ.filter (fun p : H × K => p.1.1 * p.2.1 = g), (p.1.1 * p.2.1) • v
                = ∑ _p ∈ Finset.univ.filter (fun p : H × K => p.1.1 * p.2.1 = g), g • v :=
                  Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
            _ = (Finset.univ.filter (fun p : H × K => p.1.1 * p.2.1 = g)).card • (g • v) := by simp
            _ = (Fintype.card ↥(H ⊓ K) : ℂ) • (g • v) := by
                  rw [hfiber_card g, Nat.cast_smul_eq_nsmul]
      _ = (Fintype.card ↥(H ⊓ K) : ℂ) • ∑ g : G, g • v := by rw [← Finset.smul_sum]
  rw [avgOp_top_eq, avgOp_eq_sum H, avgOp_eq_sum K]
  have hpush : ∑ h : H, h.1 • (((Fintype.card K : ℂ)⁻¹) • ∑ k : K, k.1 • v) =
      ((Fintype.card K : ℂ)⁻¹) • ∑ h : H, ∑ k : K, (h.1 * k.1) • v := by
    symm
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [smul_comm h.1 ((Fintype.card K : ℂ)⁻¹)]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => mul_smul h.1 k.1 v
  rw [hpush, smul_smul, hsum, smul_smul]
  congr 1
  have hG0 : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hHK0 : (Fintype.card ↥(H ⊓ K) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcardC : (Fintype.card H : ℂ) * (Fintype.card K : ℂ) =
      (Fintype.card G : ℂ) * (Fintype.card ↥(H ⊓ K) : ℂ) := by
    exact_mod_cast hcard_mul
  calc
    (Fintype.card H : ℂ)⁻¹ * (Fintype.card K : ℂ)⁻¹ * (Fintype.card ↥(H ⊓ K) : ℂ)
        = ((Fintype.card H : ℂ) * (Fintype.card K : ℂ))⁻¹ * (Fintype.card ↥(H ⊓ K) : ℂ) := by
          rw [mul_inv]
    _ = ((Fintype.card G : ℂ) * (Fintype.card ↥(H ⊓ K) : ℂ))⁻¹ * (Fintype.card ↥(H ⊓ K) : ℂ) := by
          rw [hcardC]
    _ = (Fintype.card G : ℂ)⁻¹ * ((Fintype.card ↥(H ⊓ K) : ℂ)⁻¹ * (Fintype.card ↥(H ⊓ K) : ℂ)) := by
          rw [mul_inv, mul_assoc]
    _ = (Fintype.card G : ℂ)⁻¹ := by rw [inv_mul_cancel₀ hHK0, mul_one]

end GroupAveraging

/-! ### Quantum Johnson Algebra, Trace, Positivity, Strength, and Effective Size -/

section QuantumJohnsonAlgebra

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {k : ℕ}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The block algebra `𝒜 = ⨁_{B ∈ ℬ} End(V_B)`, represented in fiber coordinates as
`Block X k → Matrix ι ι ℂ`. -/
abbrev QJAlg (X : Type*) (k : ℕ) (ι : Type*) :=
  Block X k → Matrix ι ι ℂ

/-- Data defining a quantum Johnson block bundle over `X` with `k`-element blocks and
`d = Fintype.card ι`-dimensional fibers:
- `1 ≤ k ≤ v - 2` (paper §2, line 27),
- `d > 0`,
- unitary transport cocycle `U : S_v → ℬ → U(d)` satisfying `U(1, B) = I` and
  `U(g₁ g₂, B) = U(g₁, g₂ • B) U(g₂, B)`,
- irreducibility of the local representation expressed by `𝒜^G = ℂ · 1`. -/
structure QJData (X : Type*) [Fintype X] [DecidableEq X] (k : ℕ)
    (ι : Type*) [Fintype ι] [DecidableEq ι] where
  hk_pos : 1 ≤ k
  hk_le : k + 2 ≤ Fintype.card X
  hd_pos : 0 < Fintype.card ι
  U : Equiv.Perm X → Block X k → Matrix.unitaryGroup ι ℂ
  U_one : ∀ B, U 1 B = 1
  U_mul : ∀ g₁ g₂ B, U (g₁ * g₂) B = U g₁ (g₂ • B) * U g₂ B
  irred : ∀ (χ : QJAlg X k ι),
    (∀ (g : Equiv.Perm X) (B : Block X k),
      (U g (g⁻¹ • B)).1 * χ (g⁻¹ • B) * star (U g (g⁻¹ • B)).1 = χ B) →
    ∃ c : ℂ, χ = fun _ => c • (1 : Matrix ι ι ℂ)

namespace QJData

/-- Fiber dimension `d = dim V_B`. -/
def dim (_D : QJData X k ι) : ℕ := Fintype.card ι

/-- Number of blocks `M = \binom{v}{k}`. -/
def numBlocks (_D : QJData X k ι) : ℕ := Fintype.card (Block X k)

lemma numBlocks_eq (D : QJData X k ι) : D.numBlocks = (Fintype.card X).choose k := card_block X k

lemma numBlocks_pos (D : QJData X k ι) : 0 < D.numBlocks := by
  rw [D.numBlocks_eq]
  exact Nat.choose_pos (by have := D.hk_le; omega)

lemma nonempty_block (D : QJData X k ι) : Nonempty (Block X k) :=
  Fintype.card_pos_iff.mp D.numBlocks_pos

/-- The induced `S_v`-action on `𝒜 = ⨁_B End(V_B)` transporting fibers and conjugating
unitarily. -/
noncomputable def act (D : QJData X k ι) (g : Equiv.Perm X) (χ : QJAlg X k ι) : QJAlg X k ι :=
  fun B => (D.U g (g⁻¹ • B)).1 * χ (g⁻¹ • B) * star (D.U g (g⁻¹ • B)).1

lemma act_one (D : QJData X k ι) (χ : QJAlg X k ι) : D.act 1 χ = χ := by
  funext B
  simp [act, D.U_one]

lemma act_mul (D : QJData X k ι) (g₁ g₂ : Equiv.Perm X) (χ : QJAlg X k ι) :
    D.act (g₁ * g₂) χ = D.act g₁ (D.act g₂ χ) := by
  funext B
  simp only [act, mul_inv_rev, mul_smul]
  have hB : g₂ • (g₂⁻¹ • (g₁⁻¹ • B)) = g₁⁻¹ • B := by simp [← mul_smul]
  have hU : D.U (g₁ * g₂) (g₂⁻¹ • (g₁⁻¹ • B)) =
      D.U g₁ (g₁⁻¹ • B) * D.U g₂ (g₂⁻¹ • (g₁⁻¹ • B)) := by
    rw [D.U_mul, hB]
  rw [hU]
  simp only [Submonoid.coe_mul, star_mul, Matrix.mul_assoc]

lemma act_add (D : QJData X k ι) (g : Equiv.Perm X) (χ₁ χ₂ : QJAlg X k ι) :
    D.act g (χ₁ + χ₂) = D.act g χ₁ + D.act g χ₂ := by
  funext B
  simp [act, Matrix.mul_add, Matrix.add_mul]

lemma act_zero (D : QJData X k ι) (g : Equiv.Perm X) : D.act g 0 = 0 := by
  funext B
  simp [act]

lemma act_smul (D : QJData X k ι) (g : Equiv.Perm X) (c : ℂ) (χ : QJAlg X k ι) :
    D.act g (c • χ) = c • D.act g χ := by
  funext B
  simp [act, Matrix.mul_smul, Matrix.smul_mul]

lemma act_one_alg (D : QJData X k ι) (g : Equiv.Perm X) : D.act g (1 : QJAlg X k ι) = 1 := by
  funext B
  exact unitary_conj_one (D.U g (g⁻¹ • B))

lemma act_mul_alg (D : QJData X k ι) (g : Equiv.Perm X) (χ₁ χ₂ : QJAlg X k ι) :
    D.act g (χ₁ * χ₂) = D.act g χ₁ * D.act g χ₂ := by
  funext B
  exact (unitary_conj_mul (D.U g (g⁻¹ • B)) _ _).symm

/-- Wrapper type carrying the `DistribMulAction (Equiv.Perm X)` induced by `D`. -/
def Rep (_D : QJData X k ι) := QJAlg X k ι

noncomputable instance (D : QJData X k ι) : AddCommGroup D.Rep :=
  inferInstanceAs (AddCommGroup (QJAlg X k ι))

noncomputable instance (D : QJData X k ι) : Module ℂ D.Rep :=
  inferInstanceAs (Module ℂ (QJAlg X k ι))

noncomputable instance (D : QJData X k ι) : DistribMulAction (Equiv.Perm X) D.Rep where
  smul := D.act
  one_smul := D.act_one
  mul_smul := D.act_mul
  smul_zero := D.act_zero
  smul_add := D.act_add

noncomputable instance (D : QJData X k ι) : SMulCommClass (Equiv.Perm X) ℂ D.Rep where
  smul_comm := D.act_smul

/-- Uniform averaging on `𝒜` over a subgroup `L ≤ S_v`. -/
noncomputable def avg (D : QJData X k ι) (L : Subgroup (Equiv.Perm X))
    (χ : QJAlg X k ι) : QJAlg X k ι :=
  @avgOp (Equiv.Perm X) D.Rep _ _ _ _ _ L χ

lemma avg_apply (D : QJData X k ι) (L : Subgroup (Equiv.Perm X)) [Fintype L]
    (χ : QJAlg X k ι) (B : Block X k) :
    D.avg L χ B = ((Fintype.card L : ℂ)⁻¹) • ∑ g : L, D.act g.1 χ B := by
  have hEq : D.avg L χ = ((Fintype.card L : ℂ)⁻¹) • (∑ g : L, D.act g.1 χ : QJAlg X k ι) :=
    avgOp_eq_sum (V := D.Rep) L χ
  rw [hEq, Pi.smul_apply, Finset.sum_apply]

/-- Unnormalized trace functional `h(χ) = d ∑_B Tr(χ_B)` (eq. 1). -/
noncomputable def h (_D : QJData X k ι) (χ : QJAlg X k ι) : ℂ :=
  (Fintype.card ι : ℂ) * ∑ B : Block X k, (χ B).trace

/-- Real-valued trace functional `hReal(χ) = d ∑_B Re Tr(χ_B)`. -/
noncomputable def hReal (_D : QJData X k ι) (χ : QJAlg X k ι) : ℝ :=
  (Fintype.card ι : ℝ) * ∑ B : Block X k, (χ B).trace.re

lemma h_one (D : QJData X k ι) :
    D.h (1 : QJAlg X k ι) = (D.numBlocks : ℂ) * (Fintype.card ι : ℂ) ^ 2 := by
  unfold h numBlocks
  simp only [Pi.one_apply, Matrix.trace_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sq]
  ring

lemma h_one_ne_zero (D : QJData X k ι) : D.h (1 : QJAlg X k ι) ≠ 0 := by
  rw [D.h_one]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (ne_of_gt D.numBlocks_pos))
    (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (ne_of_gt D.hd_pos)))

lemma h_add (D : QJData X k ι) (χ₁ χ₂ : QJAlg X k ι) : D.h (χ₁ + χ₂) = D.h χ₁ + D.h χ₂ := by
  unfold h
  simp [Matrix.trace_add, Finset.sum_add_distrib, mul_add]

lemma h_smul (D : QJData X k ι) (c : ℂ) (χ : QJAlg X k ι) : D.h (c • χ) = c * D.h χ := by
  unfold h
  simp only [Pi.smul_apply, Matrix.trace_smul, smul_eq_mul, ← Finset.mul_sum]
  ring

lemma h_sum (D : QJData X k ι) {α : Type*} (s : Finset α) (f : α → QJAlg X k ι) :
    D.h (∑ a ∈ s, f a) = ∑ a ∈ s, D.h (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h, Pi.zero_apply]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, D.h_add, ih, Finset.sum_insert ha]

lemma h_act (D : QJData X k ι) (g : Equiv.Perm X) (χ : QJAlg X k ι) :
    D.h (D.act g χ) = D.h χ := by
  unfold h act
  congr 1
  simp_rw [trace_conj_unitary]
  exact Fintype.sum_equiv (MulAction.toPerm g⁻¹) _ _ fun _ => rfl

lemma h_avg (D : QJData X k ι) (L : Subgroup (Equiv.Perm X)) (χ : QJAlg X k ι) :
    D.h (D.avg L χ) = D.h χ := by
  classical
  have hEq : D.avg L χ = ((Fintype.card L : ℂ)⁻¹) • ∑ g : L, D.act g.1 χ :=
    avgOp_eq_sum (V := D.Rep) L χ
  rw [hEq, D.h_smul, D.h_sum]
  simp_rw [D.h_act]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hL0 : (Fintype.card L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hL0]

/-- Blockwise positivity of an element of `𝒜`. -/
def IsPos (_D : QJData X k ι) (χ : QJAlg X k ι) : Prop :=
  ∀ B : Block X k, (χ B).PosSemidef

/-- Nonzero positive element of `𝒜`. -/
def IsPosNonzero (D : QJData X k ι) (χ : QJAlg X k ι) : Prop :=
  D.IsPos χ ∧ χ ≠ 0

lemma IsPos.act {D : QJData X k ι} {χ : QJAlg X k ι} (hχ : D.IsPos χ) (g : Equiv.Perm X) :
    D.IsPos (D.act g χ) := fun B =>
  posSemidef_conj_unitary (hχ (g⁻¹ • B)) (D.U g (g⁻¹ • B))

lemma IsPos.h_eq_ofReal {D : QJData X k ι} {χ : QJAlg X k ι} (hχ : D.IsPos χ) :
    D.h χ = (D.hReal χ : ℂ) := by
  unfold h hReal
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun B _ => posSemidef_trace_eq_ofReal_re (hχ B)

lemma IsPos.h_sq_eq_ofReal {D : QJData X k ι} {χ : QJAlg X k ι} (hχ : D.IsPos χ) :
    D.h (χ * χ) = (D.hReal (χ * χ) : ℂ) := by
  unfold h hReal
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun B _ => posSemidef_trace_sq_eq_ofReal_re (hχ B)

lemma IsPosNonzero.hReal_pos {D : QJData X k ι} {χ : QJAlg X k ι} (hχ : D.IsPosNonzero χ) :
    0 < D.hReal χ := by
  unfold hReal
  apply mul_pos (Nat.cast_pos.mpr D.hd_pos)
  have hex : ∃ B : Block X k, χ B ≠ 0 := Function.ne_iff.mp hχ.2
  rcases hex with ⟨B₀, hB₀⟩
  exact Finset.sum_pos' (fun B _ => posSemidef_trace_re_nonneg (hχ.1 B))
    ⟨B₀, Finset.mem_univ B₀, (posSemidef_trace_re_pos_iff (hχ.1 B₀)).mpr hB₀⟩

lemma IsPosNonzero.hReal_sq_pos {D : QJData X k ι} {χ : QJAlg X k ι} (hχ : D.IsPosNonzero χ) :
    0 < D.hReal (χ * χ) := by
  unfold hReal
  apply mul_pos (Nat.cast_pos.mpr D.hd_pos)
  have hex : ∃ B : Block X k, χ B ≠ 0 := Function.ne_iff.mp hχ.2
  rcases hex with ⟨B₀, hB₀⟩
  exact Finset.sum_pos' (fun B _ => posSemidef_trace_sq_re_nonneg (hχ.1 B))
    ⟨B₀, Finset.mem_univ B₀, (posSemidef_trace_sq_re_pos_iff (hχ.1 B₀)).mpr hB₀⟩

/-- Effective size `esize(χ) = h(χ)^2 / h(χ^2)` (eq. 3), valued in `ℝ`. -/
noncomputable def esize (D : QJData X k ι) (χ : QJAlg X k ι) : ℝ :=
  (D.hReal χ) ^ 2 / D.hReal (χ * χ)

/-- Consistency of the real-valued `esize` with the complex formula `h(χ)^2 / h(χ^2)`. -/
lemma esize_eq_complex (D : QJData X k ι) {χ : QJAlg X k ι} (hχ : D.IsPos χ) :
    ((D.esize χ : ℝ) : ℂ) = (D.h χ) ^ 2 / D.h (χ * χ) := by
  unfold esize
  rw [hχ.h_eq_ofReal, hχ.h_sq_eq_ofReal]
  push_cast
  rfl

/-- Simplified formula `esize(χ) = d (∑_B Tr χ_B)^2 / (∑_B Tr(χ_B^2))`. -/
lemma esize_eq_dim_mul (D : QJData X k ι) (χ : QJAlg X k ι) :
    D.esize χ =
      (Fintype.card ι : ℝ) * (∑ B : Block X k, (χ B).trace.re) ^ 2 /
        ∑ B : Block X k, (χ B * χ B).trace.re := by
  unfold esize hReal
  have hd0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt D.hd_pos)
  change ((Fintype.card ι : ℝ) * ∑ B, (χ B).trace.re) ^ 2 /
      ((Fintype.card ι : ℝ) * ∑ B, (χ B * χ B).trace.re) = _
  rw [mul_pow, sq (Fintype.card ι : ℝ), mul_assoc, mul_div_mul_left _ _ hd0]

/-- Positive scalar multiplication preserves `esize`. -/
lemma esize_smul_pos (D : QJData X k ι) {χ : QJAlg X k ι} {c : ℝ} (hc : 0 < c) :
    D.esize ((c : ℂ) • χ) = D.esize χ := by
  unfold esize hReal
  have hc0 : c ≠ 0 := ne_of_gt hc
  have h1 : (∑ B : Block X k, (((c : ℂ) • χ) B).trace.re) = c * ∑ B, (χ B).trace.re := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    simp [Matrix.trace_smul]
  have h2 : (∑ B : Block X k, ((((c : ℂ) • χ) * ((c : ℂ) • χ)) B).trace.re) =
      c ^ 2 * ∑ B, ((χ * χ) B).trace.re := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    change ((c : ℂ) • χ B * ((c : ℂ) • χ B)).trace.re = c ^ 2 * (χ B * χ B).trace.re
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul]
    simp [sq]
  rw [h1, h2]
  have hnum : ((Fintype.card ι : ℝ) * (c * ∑ B, (χ B).trace.re)) ^ 2 =
      c ^ 2 * ((Fintype.card ι : ℝ) * ∑ B, (χ B).trace.re) ^ 2 := by ring
  have hden : (Fintype.card ι : ℝ) * (c ^ 2 * ∑ B, ((χ * χ) B).trace.re) =
      c ^ 2 * ((Fintype.card ι : ℝ) * ∑ B, ((χ * χ) B).trace.re) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero 2 hc0)]

/-- Strength `t` condition (eq. 2, Misawa Def. 7.2):
nonzero positive `χ` with `t ≤ k` such that `P_{H_C} χ = (h(χ) / h(1)) • 1` for every
`t`-element subset `C ⊆ X`. -/
def HasStrength (D : QJData X k ι) (t : ℕ) (χ : QJAlg X k ι) : Prop :=
  D.IsPosNonzero χ ∧ t ≤ k ∧
    ∀ C : Block X t,
      D.avg (pointwiseStab X C.1) χ = (D.h χ / D.h (1 : QJAlg X k ι)) • (1 : QJAlg X k ι)

/-- Positive scalar multiplication preserves strength `t`. -/
lemma HasStrength.smul_pos {D : QJData X k ι} {t : ℕ} {χ : QJAlg X k ι} (hχ : D.HasStrength t χ)
    {c : ℝ} (hc : 0 < c) :
    D.HasStrength t ((c : ℂ) • χ) := by
  classical
  refine ⟨⟨fun B => ?_, ?_⟩, hχ.2.1, fun C => ?_⟩
  · change ((c : ℂ) • χ B).PosSemidef
    refine ⟨?_, fun x => ?_⟩
    · change ((c : ℂ) • χ B)ᴴ = (c : ℂ) • χ B
      rw [Matrix.conjTranspose_smul, (hχ.1.1 B).1.eq]
      simp
    · rw [Matrix.smul_mulVec_assoc, dotProduct_smul, smul_eq_mul]
      exact mul_nonneg (by exact_mod_cast le_of_lt hc) ((hχ.1.1 B).2 x)
  · intro h0
    apply hχ.1.2
    funext B
    have hB := congrFun h0 B
    simp only [Pi.smul_apply, Pi.zero_apply] at hB
    exact (smul_eq_zero.mp hB).resolve_left (Complex.ofReal_ne_zero.mpr (ne_of_gt hc))
  · have hlin : D.avg (pointwiseStab X C.1) ((c : ℂ) • χ) =
        (c : ℂ) • D.avg (pointwiseStab X C.1) χ := by
      let v : D.Rep := χ
      change avgOp (V := D.Rep) (pointwiseStab X C.1) ((c : ℂ) • v) =
        (c : ℂ) • avgOp (V := D.Rep) (pointwiseStab X C.1) v
      rw [avgOp_eq_sum, avgOp_eq_sum]
      have hsum : ∑ g : pointwiseStab X C.1, g.1 • ((c : ℂ) • v) =
          (c : ℂ) • ∑ g : pointwiseStab X C.1, g.1 • v := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun g _ => smul_comm g.1 (c : ℂ) v
      rw [hsum, smul_comm]
    rw [hlin, hχ.2.2 C, D.h_smul, smul_smul, mul_div_assoc]

/-- The full `G`-average of any element `χ` is `(h(χ) / h(1)) • 1`. -/
lemma avg_top_eq_scalar (D : QJData X k ι) (χ : QJAlg X k ι) :
    D.avg (⊤ : Subgroup (Equiv.Perm X)) χ =
      (D.h χ / D.h (1 : QJAlg X k ι)) • (1 : QJAlg X k ι) := by
  have hinv : ∀ (g : Equiv.Perm X) (B : Block X k),
      (D.U g (g⁻¹ • B)).1 * (D.avg ⊤ χ (g⁻¹ • B)) * star (D.U g (g⁻¹ • B)).1 =
        D.avg ⊤ χ B := by
    intro g B
    have := avgOp_smul_invariant (V := D.Rep) (⊤ : Subgroup (Equiv.Perm X)) χ ⟨g, trivial⟩
    exact congrFun this B
  obtain ⟨c, hc⟩ := D.irred (D.avg ⊤ χ) hinv
  have h1 : D.h (D.avg ⊤ χ) = c * D.h (1 : QJAlg X k ι) := by
    have hEq : D.avg ⊤ χ = c • (1 : QJAlg X k ι) := by
      funext B
      exact congrFun hc B
    rw [hEq, D.h_smul]
  rw [D.h_avg] at h1
  have hc_val : c = D.h χ / D.h (1 : QJAlg X k ι) :=
    (eq_div_iff D.h_one_ne_zero).mpr h1.symm
  rw [hc, hc_val]
  rfl

/-- Strength 0 holds automatically for every nonzero positive element (paper line 58). -/
lemma hasStrength_zero (D : QJData X k ι) {χ : QJAlg X k ι} (hχ : D.IsPosNonzero χ) :
    D.HasStrength 0 χ := by
  refine ⟨hχ, Nat.zero_le k, fun C => ?_⟩
  have hC : C.1 = ∅ := Finset.card_eq_zero.mp C.2
  have htop : pointwiseStab X C.1 = ⊤ := by
    ext g
    simp [mem_pointwiseStab, hC]
  rw [htop, D.avg_top_eq_scalar]

/-- **Lemma 2** (paper line 52): If `K ≤ S_v` is transitive on ordered distinct `t`-tuples
of points (`t ≤ k`), then every `K`-invariant nonzero positive element of `𝒜` has strength `t`. -/
theorem hasStrength_of_pointTransitive (D : QJData X k ι) {K : Subgroup (Equiv.Perm X)} {t : ℕ}
    (ht : t ≤ k) (hK : IsPointTransitive X K t)
    {χ : QJAlg X k ι} (hpos : D.IsPosNonzero χ)
    (hinv : ∀ g ∈ K, D.act g χ = χ) :
    D.HasStrength t χ := by
  classical
  refine ⟨hpos, ht, fun C => ?_⟩
  have hHK : ∀ g : Equiv.Perm X, ∃ h ∈ pointwiseStab X C.1, ∃ k ∈ K, h * k = g := by
    intro g
    let e : Fin t ≃ C.1 := (Finset.equivFinOfCardEq C.2).symm
    let f₂ : Fin t ↪ X := ⟨fun i => (e i).1, fun i j hij => e.injective (Subtype.ext hij)⟩
    let f₁ : Fin t ↪ X := f₂.trans g⁻¹.toEmbedding
    obtain ⟨k, hk, hkf⟩ := hK f₁ f₂
    refine ⟨g * k⁻¹, ?_, k, hk, by group⟩
    intro c hc
    let i := e.symm ⟨c, hc⟩
    have hci : f₂ i = c := by simp [f₂, i]
    have hki : k (g⁻¹ c) = c := by
      have := hkf i
      simpa [f₁, hci] using this
    change g (k⁻¹ c) = c
    have hk_inv : k⁻¹ c = g⁻¹ c := (k.symm_apply_eq).mpr hki.symm
    rw [hk_inv]
    simp
  have hKavg : D.avg K χ = χ :=
    avgOp_eq_self_of_invariant (V := D.Rep) K hinv
  have hcomp : D.avg (pointwiseStab X C.1) (D.avg K χ) = D.avg (⊤ : Subgroup (Equiv.Perm X)) χ :=
    avgOp_comp_eq_top (V := D.Rep) (pointwiseStab X C.1) K hHK χ
  calc
    D.avg (pointwiseStab X C.1) χ = D.avg (pointwiseStab X C.1) (D.avg K χ) := by rw [hKavg]
    _ = D.avg (⊤ : Subgroup (Equiv.Perm X)) χ := hcomp
    _ = (D.h χ / D.h (1 : QJAlg X k ι)) • (1 : QJAlg X k ι) := D.avg_top_eq_scalar χ

end QJData

end QuantumJohnsonAlgebra

/-! ### Constructing `QJData` from an Irreducible Local Representation -/

section InducedConstruction

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {k : ℕ}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Schur's lemma over `ℂ`: a matrix commuting with an irreducible unitary representation
is a scalar multiple of the identity. -/
lemma schur_scalar_of_irreducible {G : Type*} [Group G]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hd : 0 < Fintype.card ι)
    (hirred : ∀ W : Submodule ℂ (ι → ℂ),
      (∀ g : G, ∀ v ∈ W, (ρ g).1 *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    {M : Matrix ι ι ℂ} (hcomm : ∀ g : G, (ρ g).1 * M * star (ρ g).1 = M) :
    ∃ c : ℂ, M = c • (1 : Matrix ι ι ℂ) := by
  have hnt : Nontrivial (ι → ℂ) := by
    haveI : Nonempty ι := Fintype.card_pos_iff.mp hd
    infer_instance
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.toLin' M)
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  refine ⟨μ, ?_⟩
  let W : Submodule ℂ (ι → ℂ) := LinearMap.ker (Matrix.toLin' (M - μ • 1))
  have hW_ne : W ≠ ⊥ := by
    intro hbot
    have hvW : v ∈ W := by
      simp only [W, LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec,
        Matrix.smul_mulVec_assoc, Matrix.one_mulVec]
      have hmv : M *ᵥ v = μ • v := hv.apply_eq_smul
      rw [hmv, sub_self]
    rw [hbot, Submodule.mem_bot] at hvW
    exact hv.2 hvW
  have hW_inv : ∀ g : G, ∀ w ∈ W, (ρ g).1 *ᵥ w ∈ W := by
    intro g w hw
    simp only [W, LinearMap.mem_ker, Matrix.toLin'_apply] at hw ⊢
    have hMg : M * (ρ g).1 = (ρ g).1 * M := by
      have hc := hcomm g
      calc
        M * (ρ g).1 = ((ρ g).1 * M * star (ρ g).1) * (ρ g).1 := by rw [hc]
        _ = (ρ g).1 * M * (star (ρ g).1 * (ρ g).1) := by simp [Matrix.mul_assoc]
        _ = (ρ g).1 * M := by rw [unitary_coe_star_mul, Matrix.mul_one]
    calc
      (M - μ • 1) *ᵥ ((ρ g).1 *ᵥ w)
          = ((M - μ • 1) * (ρ g).1) *ᵥ w := by rw [Matrix.mulVec_mulVec]
      _ = ((ρ g).1 * (M - μ • 1)) *ᵥ w := by
          rw [Matrix.sub_mul, Matrix.mul_sub, hMg, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.one_mul, Matrix.mul_one]
      _ = (ρ g).1 *ᵥ ((M - μ • 1) *ᵥ w) := by rw [← Matrix.mulVec_mulVec]
      _ = 0 := by rw [hw, Matrix.mulVec_zero]
  have hW_top : W = ⊤ := (hirred W hW_inv).resolve_left hW_ne
  have hsub : M - μ • 1 = 0 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro w
    have hw : w ∈ W := hW_top ▸ Submodule.mem_top
    simpa [W] using hw
  exact sub_eq_zero.mp hsub

/-- Construct `QJData` from an irreducible unitary representation `ρ` of the base block stabilizer
`blockStab X B₀` (matching paper §2, lines 27–33). -/
noncomputable def QJData.ofIrreducibleLocalRep
    (hk_pos : 1 ≤ k) (hk_le : k + 2 ≤ Fintype.card X) (hd_pos : 0 < Fintype.card ι)
    (B₀ : Block X k)
    (ρ : blockStab X B₀ →* Matrix.unitaryGroup ι ℂ)
    (hirred : ∀ W : Submodule ℂ (ι → ℂ),
      (∀ g : blockStab X B₀, ∀ v ∈ W, (ρ g).1 *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) :
    QJData X k ι := by
  classical
  let s : Block X k → Equiv.Perm X := fun B =>
    if h : B = B₀ then 1 else Classical.choose (perm_transitive_block X B₀ B)
  have hs : ∀ B : Block X k, s B • B₀ = B := fun B => by
    dsimp [s]
    split_ifs with h
    · subst h; simp
    · exact Classical.choose_spec (perm_transitive_block X B₀ B)
  have hs₀ : s B₀ = 1 := by simp [s]
  have hmem : ∀ (g : Equiv.Perm X) (B : Block X k),
      (s (g • B))⁻¹ * g * s B ∈ blockStab X B₀ := fun g B => by
    rw [mem_blockStab, mul_smul, mul_smul, hs B, inv_smul_eq_iff, hs (g • B)]
  let U : Equiv.Perm X → Block X k → Matrix.unitaryGroup ι ℂ :=
    fun g B => ρ ⟨(s (g • B))⁻¹ * g * s B, hmem g B⟩
  refine
    { hk_pos := hk_pos
      hk_le := hk_le
      hd_pos := hd_pos
      U := U
      U_one := fun B => by
        dsimp [U]
        have : (⟨(s ((1 : Equiv.Perm X) • B))⁻¹ * 1 * s B, hmem 1 B⟩ : blockStab X B₀) = 1 := by
          ext; simp
        rw [this, map_one]
      U_mul := fun g₁ g₂ B => by
        dsimp [U]
        rw [← map_mul]
        congr 1
        apply Subtype.ext
        change (s ((g₁ * g₂) • B))⁻¹ * (g₁ * g₂) * s B =
          ((s (g₁ • (g₂ • B)))⁻¹ * g₁ * s (g₂ • B)) * ((s (g₂ • B))⁻¹ * g₂ * s B)
        rw [mul_smul]
        group
      irred := fun χ hinv => ?_ }
  have hcomm : ∀ g : blockStab X B₀, (ρ g).1 * χ B₀ * star (ρ g).1 = χ B₀ := by
    intro g
    have hg : g.1⁻¹ • B₀ = B₀ := inv_smul_eq_iff.mpr (mem_blockStab.mp g.2).symm
    have hU : U g.1 (g.1⁻¹ • B₀) = ρ g := by
      dsimp [U]
      congr 1
      apply Subtype.ext
      change (s (g.1 • (g.1⁻¹ • B₀)))⁻¹ * g.1 * s (g.1⁻¹ • B₀) = g.1
      rw [hg, mem_blockStab.mp g.2, hs₀]
      simp
    have h := hinv g.1 B₀
    rw [hU, hg] at h
    exact h
  obtain ⟨c, hc⟩ := schur_scalar_of_irreducible ρ hd_pos hirred hcomm
  refine ⟨c, ?_⟩
  funext B
  have hB : (s B)⁻¹ • B = B₀ := inv_smul_eq_iff.mpr (hs B).symm
  have h := hinv (s B) B
  rw [hB, hc] at h
  rw [← h, Matrix.mul_smul, Matrix.smul_mul, unitary_conj_one]

end InducedConstruction

end QuantumJohnson
