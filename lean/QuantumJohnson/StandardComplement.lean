import QuantumJohnson.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2

open scoped Matrix BigOperators ComplexOrder

namespace QuantumJohnson

/-!
# §5. Standard Complement Fibers

Formalizes the standard complement representation (paper §5, lines 129–135):
- `stdCompSubmodule B`: `{ z ∈ ℂ^X | (∀ x ∈ B, z x = 0) ∧ ∑ x, z x = 0 }`
  inside `EuclideanSpace ℂ X`.
- `finrank_stdCompSubmodule`: `dim V_B = v - k - 1`.
- Elementary irreducibility proof (`stdComp_irreducible`) matching paper line 135.
- `stdCompData`: the resulting `QJData X k (Fin (v - k - 1))` satisfying `𝒜^G = ℂ · 1`.
- `stdCompProj`: coordinate-free rank-one outer product `w w^*` on `V_B`, with exact unitary
  transport equivariance for constructing explicit designs in §5 and §7.
-/

section StandardComplement

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Permutation unitary operator on `EuclideanSpace ℂ X`: `(permIso g z) x = z (g⁻¹ x)`. -/
noncomputable def permIso (g : Equiv.Perm X) :
    EuclideanSpace ℂ X ≃ₗᵢ[ℂ] EuclideanSpace ℂ X where
  toFun z := (WithLp.equiv 2 (X → ℂ)).symm (fun x => z (g⁻¹ x))
  invFun z := (WithLp.equiv 2 (X → ℂ)).symm (fun x => z (g x))
  left_inv z := by
    ext x
    change z (g⁻¹ (g x)) = z x
    exact congrArg z (g.symm_apply_apply x)
  right_inv z := by
    ext x
    change z (g (g⁻¹ x)) = z x
    exact congrArg z (g.apply_symm_apply x)
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl
  norm_map' z := by
    simp only [EuclideanSpace.norm_eq]
    congr 1
    exact Fintype.sum_equiv g⁻¹ _ _ fun _ => rfl

omit [DecidableEq X] in
@[simp]
lemma permIso_apply (g : Equiv.Perm X) (z : EuclideanSpace ℂ X) (x : X) :
    permIso g z x = z (g⁻¹ x) := rfl

omit [DecidableEq X] in
lemma permIso_one (z : EuclideanSpace ℂ X) : permIso (1 : Equiv.Perm X) z = z := by
  ext x; rfl

omit [DecidableEq X] in
lemma permIso_mul (g₁ g₂ : Equiv.Perm X) (z : EuclideanSpace ℂ X) :
    permIso (g₁ * g₂) z = permIso g₁ (permIso g₂ z) := by
  ext x
  change z ((g₁ * g₂)⁻¹ x) = z (g₂⁻¹ (g₁⁻¹ x))
  rw [mul_inv_rev]
  rfl

/-- The standard complement fiber `V_B = { z ∈ ℂ^{X \ B} | ∑ z_x = 0 }`, embedded in
`EuclideanSpace ℂ X` as vectors supported on `X \ B` with zero sum. -/
noncomputable def stdCompSubmodule {k : ℕ} (B : Block X k) : Submodule ℂ (EuclideanSpace ℂ X) where
  carrier := { z | (∀ x ∈ B.1, z x = 0) ∧ ∑ x : X, z x = 0 }
  add_mem' {u v} hu hv := by
    refine ⟨fun x hx => by simp [hu.1 x hx, hv.1 x hx], ?_⟩
    simp [Finset.sum_add_distrib, hu.2, hv.2]
  zero_mem' := ⟨fun _ _ => rfl, by simp⟩
  smul_mem' c {u} hu := by
    refine ⟨fun x hx => by simp [hu.1 x hx], ?_⟩
    change ∑ x : X, c * u x = 0
    rw [← Finset.mul_sum, hu.2, mul_zero]

omit [DecidableEq X] in
lemma mem_stdCompSubmodule {k : ℕ} {B : Block X k} {z : EuclideanSpace ℂ X} :
    z ∈ stdCompSubmodule B ↔ (∀ x ∈ B.1, z x = 0) ∧ ∑ x : X, z x = 0 := Iff.rfl

/-- Dimension of `stdCompSubmodule B` is `d = v - k - 1` (eq. 11). -/
lemma finrank_stdCompSubmodule {k : ℕ} (hk : k + 2 ≤ Fintype.card X) (B : Block X k) :
    Module.finrank ℂ (stdCompSubmodule B) = Fintype.card X - k - 1 := by
  let W : Submodule ℂ (EuclideanSpace ℂ X) :=
    { carrier := { z | ∀ x ∈ B.1, z x = 0 }
      add_mem' := fun {u v} hu hv x hx => by simp [hu x hx, hv x hx]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun c {u} hu x hx => by simp [hu x hx] }
  let eW : W ≃ₗ[ℂ] ({ x : X // x ∉ B.1 } → ℂ) :=
    { toFun := fun z x => z.1 x.1
      invFun := fun f => ⟨(WithLp.equiv 2 (X → ℂ)).symm (fun x =>
        if hx : x ∈ B.1 then 0 else f ⟨x, hx⟩), fun x hx => by simp [hx]⟩
      left_inv := fun z => by
        apply Subtype.ext
        ext x
        change (if hx : x ∈ B.1 then 0 else z.1 x) = z.1 x
        split_ifs with hx
        · exact (z.2 x hx).symm
        · rfl
      right_inv := fun f => by
        funext x
        change (if hx : x.1 ∈ B.1 then 0 else f ⟨x.1, hx⟩) = f x
        simp [x.2]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hdimW : Module.finrank ℂ W = Fintype.card X - k := by
    rw [eW.finrank_eq, Module.finrank_pi, Fintype.card_subtype_compl, Fintype.card_coe, B.2]
  let sumLin : W →ₗ[ℂ] ℂ :=
    { toFun := fun z => ∑ x : X, z.1 x
      map_add' := fun u v => by simp [Finset.sum_add_distrib]
      map_smul' := fun c u => by
        change ∑ x : X, c * u.1 x = c * ∑ x : X, u.1 x
        rw [← Finset.mul_sum] }
  have hcompl_nonempty : ∃ x₀ : X, x₀ ∉ B.1 := by
    by_contra hall
    push_neg at hall
    have hsub : (Finset.univ : Finset X) ⊆ B.1 := fun x _ => hall x
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_univ, B.2] at hcard
    omega
  obtain ⟨x₀, hx₀⟩ := hcompl_nonempty
  have hsurj : LinearMap.range sumLin = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro c
    let v : W := ⟨(WithLp.equiv 2 (X → ℂ)).symm (fun x => if x = x₀ then c else 0),
      fun x hx => by
        change (if x = x₀ then c else 0) = 0
        have hne : x ≠ x₀ := fun h => hx₀ (h ▸ hx)
        simp [hne]⟩
    refine ⟨v, ?_⟩
    change ∑ x : X, (if x = x₀ then c else 0) = c
    simp
  let eKer : LinearMap.ker sumLin ≃ₗ[ℂ] stdCompSubmodule B :=
    { toFun := fun z => ⟨z.1.1, z.1.2, z.2⟩
      invFun := fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hrank := LinearMap.finrank_range_add_finrank_ker sumLin
  rw [hsurj, finrank_top, Module.finrank_self, eKer.finrank_eq, hdimW] at hrank
  omega

/-- Fiber transport linear isometry `V_B ≃ₗᵢ[ℂ] V_{g • B}` induced by `permIso g`. -/
noncomputable def stdCompTransport {k : ℕ} (g : Equiv.Perm X) (B : Block X k) :
    stdCompSubmodule B ≃ₗᵢ[ℂ] stdCompSubmodule (g • B) where
  toFun z := ⟨permIso g z.1, by
    refine ⟨fun x hx => ?_, ?_⟩
    · rw [mem_perm_smul_block] at hx
      exact z.2.1 (g⁻¹ x) hx
    · change ∑ x : X, z.1 (g⁻¹ x) = 0
      rw [Fintype.sum_equiv g⁻¹ _ _ (fun _ => rfl), z.2.2]⟩
  invFun z := ⟨permIso g⁻¹ z.1, by
    refine ⟨fun x hx => ?_, ?_⟩
    · have hxg : g x ∈ (g • B).1 := by
        rw [mem_perm_smul_block]; simpa using hx
      have h0 := z.2.1 (g x) hxg
      simpa using h0
    · change ∑ x : X, z.1 (g x) = 0
      rw [Fintype.sum_equiv g _ _ (fun _ => rfl), z.2.2]⟩
  left_inv z := by
    apply Subtype.ext
    ext x
    change z.1 (g⁻¹ (g x)) = z.1 x
    exact congrArg z.1 (g.symm_apply_apply x)
  right_inv z := by
    apply Subtype.ext
    ext x
    change z.1 (g (g⁻¹ x)) = z.1 x
    exact congrArg z.1 (g.apply_symm_apply x)
  map_add' _ _ := by apply Subtype.ext; ext x; rfl
  map_smul' _ _ := by apply Subtype.ext; ext x; rfl
  norm_map' z := (permIso g).norm_map z.1

/-- Action of a stabilizer element `g ∈ blockStab X B` on `stdCompSubmodule B`. -/
noncomputable def stdCompStabAct {k : ℕ} (B : Block X k) (g : blockStab X B)
    (z : stdCompSubmodule B) : stdCompSubmodule B :=
  ⟨permIso g.1 z.1, by
    have h : permIso g.1 z.1 ∈ stdCompSubmodule (g.1 • B) := (stdCompTransport g.1 B z).2
    have hB : g.1 • B = B := mem_blockStab.mp g.2
    rw [hB] at h
    exact h⟩

/-- Indicator difference `e_a - e_b ∈ V_B` for `a, b ∉ B`. -/
noncomputable def diffVec {k : ℕ} (B : Block X k) {a b : X} (ha : a ∉ B.1) (hb : b ∉ B.1) :
    stdCompSubmodule B :=
  ⟨(WithLp.equiv 2 (X → ℂ)).symm (fun x => (if x = a then (1 : ℂ) else 0) - (if x = b then 1 else 0)),
    by
      refine ⟨fun x hx => ?_, ?_⟩
      · change (if x = a then (1 : ℂ) else 0) - (if x = b then 1 else 0) = 0
        have hxa : x ≠ a := fun h => ha (h ▸ hx)
        have hxb : x ≠ b := fun h => hb (h ▸ hx)
        simp [hxa, hxb]
      · change ∑ x : X, ((if x = a then (1 : ℂ) else 0) - (if x = b then 1 else 0)) = 0
        simp [Finset.sum_sub_distrib]⟩

/-- Elementary irreducibility of `blockStab X B` acting on `V_B` (paper §5, line 135). -/
theorem stdComp_irreducible {k : ℕ} (hk : k + 2 ≤ Fintype.card X) (B : Block X k)
    (W : Submodule ℂ (stdCompSubmodule B))
    (hinv : ∀ (g : blockStab X B) (z : stdCompSubmodule B), z ∈ W →
      stdCompStabAct B g z ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    have hex : ∃ z ∈ W, z ≠ 0 :=
      Classical.byContradiction fun h => by
        push_neg at h
        exact hbot ((Submodule.eq_bot_iff _).mpr h)
    obtain ⟨z, hzW, hz0⟩ := hex
    have hnonconst : ∃ a b : X, a ∉ B.1 ∧ b ∉ B.1 ∧ z.1 a ≠ z.1 b :=
      Classical.byContradiction fun h => by
        push_neg at h
        have hcompl_card : (Finset.univ \ B.1).card = Fintype.card X - k := by
          rw [Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ, B.2]
        have hex0 : ∃ x₀ : X, x₀ ∉ B.1 := by
          have hpos : 0 < (Finset.univ \ B.1).card := by omega
          obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hpos
          exact ⟨x₀, (Finset.mem_sdiff.mp hx₀).2⟩
        obtain ⟨x₀, hx₀⟩ := hex0
        have hsum : ∑ x : X, z.1 x = ((Fintype.card X - k : ℕ) : ℂ) * z.1 x₀ := by
          have hsplit : ∑ x : X, z.1 x = ∑ x ∈ Finset.univ \ B.1, z.1 x := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
            have hxB : x ∈ B.1 :=
              Classical.byContradiction fun hnot =>
                hx (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnot⟩)
            exact z.2.1 x hxB
          rw [hsplit]
          calc
            ∑ x ∈ Finset.univ \ B.1, z.1 x = ∑ _x ∈ Finset.univ \ B.1, z.1 x₀ :=
              Finset.sum_congr rfl fun x hx => h x x₀ (Finset.mem_sdiff.mp hx).2 hx₀
            _ = ((Finset.univ \ B.1).card : ℂ) * z.1 x₀ := by simp
            _ = ((Fintype.card X - k : ℕ) : ℂ) * z.1 x₀ := by rw [hcompl_card]
        rw [z.2.2] at hsum
        have hne0 : ((Fintype.card X - k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hzx₀ : z.1 x₀ = 0 := (mul_eq_zero.mp hsum.symm).resolve_left hne0
        apply hz0
        apply Subtype.ext
        ext x
        by_cases hx : x ∈ B.1
        · exact z.2.1 x hx
        · rw [h x x₀ hx hx₀, hzx₀]; rfl
    obtain ⟨a, b, ha, hb, hab⟩ := hnonconst
    have hab_ne : a ≠ b := fun h => hab (by rw [h])
    let τ : Equiv.Perm X := Equiv.swap a b
    have hτ : τ ∈ blockStab X B := by
      rw [mem_blockStab]
      apply Subtype.ext
      ext x
      rw [mem_perm_smul_block]
      change τ.symm x ∈ B.1 ↔ x ∈ B.1
      rw [Equiv.symm_swap]
      by_cases hxa : x = a
      · subst hxa; simp [τ, ha, hb]
      · by_cases hxb : x = b
        · subst hxb; simp [τ, ha, hb]
        · simp [τ, Equiv.swap_apply_of_ne_of_ne hxa hxb]
    have hτzW : stdCompStabAct B ⟨τ, hτ⟩ z ∈ W := hinv ⟨τ, hτ⟩ z hzW
    have hsubW : z - stdCompStabAct B ⟨τ, hτ⟩ z ∈ W := W.sub_mem hzW hτzW
    have hdiff_ab : diffVec B ha hb ∈ W := by
      have hscal : (z.1 a - z.1 b)⁻¹ • (z - stdCompStabAct B ⟨τ, hτ⟩ z) = diffVec B ha hb := by
        apply Subtype.ext
        ext x
        change (z.1 a - z.1 b)⁻¹ * (z.1 x - z.1 ((Equiv.swap a b).symm x)) =
          (if x = a then (1 : ℂ) else 0) - (if x = b then 1 else 0)
        rw [Equiv.symm_swap]
        have hne : z.1 a - z.1 b ≠ 0 := sub_ne_zero.mpr hab
        by_cases hxa : x = a
        · rw [hxa, Equiv.swap_apply_left, if_pos rfl, if_neg hab_ne, sub_zero]
          exact inv_mul_cancel₀ hne
        · by_cases hxb : x = b
          · rw [hxb, Equiv.swap_apply_right, if_neg (Ne.symm hab_ne), if_pos rfl, zero_sub]
            have : z.1 b - z.1 a = -(z.1 a - z.1 b) := by ring
            rw [this, mul_neg, inv_mul_cancel₀ hne]
          · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb, if_neg hxa, if_neg hxb, sub_self, mul_zero, sub_self]
      rw [← hscal]
      exact W.smul_mem _ hsubW
    have hdiff_all : ∀ (x y : X) (hx : x ∉ B.1) (hy : y ∉ B.1), diffVec B hx hy ∈ W := by
      intro x y hx hy
      by_cases hxy : x = y
      · subst hxy
        have h0 : diffVec B hx hy = 0 := by
          apply Subtype.ext; ext u
          change (if u = x then (1 : ℂ) else 0) - (if u = x then 1 else 0) = 0; ring
        rw [h0]; exact W.zero_mem
      · have hperm_pair : ∃ σ : Equiv.Perm X, σ ∈ blockStab X B ∧ σ a = x ∧ σ b = y := by
          let σ₁ : Equiv.Perm X := Equiv.swap a x
          have hσ₁ : σ₁ ∈ blockStab X B := by
            rw [mem_blockStab]; apply Subtype.ext; ext u
            rw [mem_perm_smul_block]; change σ₁.symm u ∈ B.1 ↔ u ∈ B.1
            rw [Equiv.symm_swap]
            by_cases hua : u = a
            · subst hua; simp [σ₁, ha, hx]
            · by_cases hux : u = x
              · subst hux; simp [σ₁, ha, hx]
              · simp [σ₁, Equiv.swap_apply_of_ne_of_ne hua hux]
          let b' : X := σ₁ b
          have hb' : b' ∉ B.1 := by
            intro hb'B
            have h1 : σ₁⁻¹ b' ∈ B.1 :=
              (mem_perm_smul_block (X := X) σ₁ B b').mp (by rwa [mem_blockStab.mp hσ₁])
            have h2 : σ₁⁻¹ b' = b := σ₁.symm_apply_apply b
            exact hb (h2 ▸ h1)
          have hb'x : b' ≠ x := by
            intro h
            have : σ₁ b = σ₁ a := h.trans (Equiv.swap_apply_left a x).symm
            exact hab_ne (σ₁.injective this).symm
          let σ₂ : Equiv.Perm X := Equiv.swap b' y
          have hσ₂ : σ₂ ∈ blockStab X B := by
            rw [mem_blockStab]; apply Subtype.ext; ext u
            rw [mem_perm_smul_block]; change σ₂.symm u ∈ B.1 ↔ u ∈ B.1
            rw [Equiv.symm_swap]
            by_cases hub : u = b'
            · subst hub; simp [σ₂, hb', hy]
            · by_cases huy : u = y
              · subst huy; simp [σ₂, hb', hy]
              · simp [σ₂, Equiv.swap_apply_of_ne_of_ne hub huy]
          refine ⟨σ₂ * σ₁, (blockStab X B).mul_mem hσ₂ hσ₁, ?_, ?_⟩
          · change σ₂ (σ₁ a) = x
            rw [Equiv.swap_apply_left]
            exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hb'x) hxy
          · change σ₂ (σ₁ b) = y
            exact Equiv.swap_apply_left b' y
        obtain ⟨σ, hσ, hσa, hσb⟩ := hperm_pair
        have htrans : stdCompStabAct B ⟨σ, hσ⟩ (diffVec B ha hb) = diffVec B hx hy := by
          apply Subtype.ext; ext u
          change (if σ.symm u = a then (1 : ℂ) else 0) - (if σ.symm u = b then 1 else 0) =
            (if u = x then (1 : ℂ) else 0) - (if u = y then 1 else 0)
          have h1 : (σ.symm u = a) ↔ (u = x) := by rw [Equiv.symm_apply_eq, hσa]
          have h2 : (σ.symm u = b) ↔ (u = y) := by rw [Equiv.symm_apply_eq, hσb]
          simp [h1, h2]
        rw [← htrans]
        exact hinv ⟨σ, hσ⟩ (diffVec B ha hb) hdiff_ab
    rw [Submodule.eq_top_iff']
    intro w
    have hsum_eval : ∀ (s : Finset {x : X // x ∈ Finset.univ \ B.1})
        (f : {x : X // x ∈ Finset.univ \ B.1} → EuclideanSpace ℂ X) (u : X),
        (∑ x ∈ s, f x) u = ∑ x ∈ s, f x u := by
      intro s f u
      induction s using Finset.induction_on with
      | empty => simp
      | insert x s hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx]
        change f x u + (∑ y ∈ s, f y) u = f x u + ∑ y ∈ s, f y u
        rw [ih]
    have hw_decomp : w = ∑ x ∈ (Finset.univ \ B.1).attach,
        w.1 x.1 • diffVec B (Finset.mem_sdiff.mp x.2).2 ha := by
      apply Subtype.ext
      ext u
      rw [AddSubmonoidClass.coe_finset_sum, hsum_eval]
      change w.1 u = ∑ x ∈ (Finset.univ \ B.1).attach,
        w.1 x.1 * ((if u = x.1 then (1 : ℂ) else 0) - (if u = a then 1 else 0))
      have hsum_split :
          ∑ x ∈ (Finset.univ \ B.1).attach,
            w.1 x.1 * ((if u = x.1 then (1 : ℂ) else 0) - (if u = a then 1 else 0)) =
          (∑ x ∈ Finset.univ \ B.1, w.1 x * (if u = x then (1 : ℂ) else 0)) -
          (∑ x ∈ Finset.univ \ B.1, w.1 x * (if u = a then (1 : ℂ) else 0)) := by
        rw [Finset.sum_attach (Finset.univ \ B.1)
          (fun x => w.1 x * ((if u = x then (1 : ℂ) else 0) - (if u = a then 1 else 0)))]
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [hsum_split]
      have hsum_zero : ∑ x ∈ Finset.univ \ B.1, w.1 x = 0 := by
        have h := w.2.2
        have hsplit : ∑ x : X, w.1 x = ∑ x ∈ Finset.univ \ B.1, w.1 x := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
          have hxB : x ∈ B.1 :=
            Classical.byContradiction fun hnot =>
              hx (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnot⟩)
          exact w.2.1 x hxB
        exact hsplit.symm.trans h
      have hsecond : ∑ x ∈ Finset.univ \ B.1, w.1 x * (if u = a then (1 : ℂ) else 0) = 0 := by
        rw [← Finset.sum_mul, hsum_zero, zero_mul]
      rw [hsecond, sub_zero]
      by_cases huB : u ∈ B.1
      · rw [w.2.1 u huB]
        symm
        refine Finset.sum_eq_zero fun x hx => ?_
        have hne : u ≠ x := fun h => (Finset.mem_sdiff.mp hx).2 (h ▸ huB)
        simp [hne]
      · have huS : u ∈ Finset.univ \ B.1 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huB⟩
        rw [Finset.sum_eq_single u]
        · simp
        · intro x _ hxu; simp [Ne.symm hxu]
        · intro h; exact absurd huS h
    rw [hw_decomp]
    exact W.sum_mem fun x _ => W.smul_mem _ (hdiff_all x.1 a (Finset.mem_sdiff.mp x.2).2 ha)

/-- Choice of orthonormal basis of `stdCompSubmodule B` indexed by `Fin (v - k - 1)`. -/
noncomputable def stdCompBasis {k : ℕ} (hk : k + 2 ≤ Fintype.card X) (B : Block X k) :
    OrthonormalBasis (Fin (Fintype.card X - k - 1)) ℂ (stdCompSubmodule B) :=
  (stdOrthonormalBasis ℂ (stdCompSubmodule B)).reindex
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_fin, finrank_stdCompSubmodule hk B]))

/-- The unitary matrix representing a linear isometry equivalence
`EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d)`. -/
noncomputable def linearIsometryEquivToUnitary {d : ℕ}
    (T : EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d)) :
    Matrix.unitaryGroup (Fin d) ℂ := by
  let e : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)) :=
    EuclideanSpace.basisFun (Fin d) ℂ
  let M : Matrix (Fin d) (Fin d) ℂ := LinearMap.toMatrix e.toBasis e.toBasis T.toLinearMap
  refine ⟨M, ?_⟩
  rw [Matrix.mem_unitaryGroup_iff]
  have hM : ∀ i j, M i j = (T (e j)) i := fun i j => by
    simp [M, LinearMap.toMatrix_apply, e]
  have hinner : ∀ j₁ j₂ : Fin d, ∑ i : Fin d, star (M i j₁) * M i j₂ = if j₁ = j₂ then 1 else 0 := by
    intro j₁ j₂
    have h1 := T.inner_map_map (e j₁) (e j₂)
    rw [orthonormal_iff_ite.mp e.orthonormal j₁ j₂] at h1
    have h2 : inner ℂ (T (e j₁)) (T (e j₂)) = ∑ i : Fin d, star (M i j₁) * M i j₂ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, Pi.star_apply, hM]
      refine Finset.sum_congr rfl fun i _ => by rw [mul_comm]; rfl
    rw [← h2, h1]
  have hleft : star M * M = 1 := by
    ext j₁ j₂
    simp only [Matrix.mul_apply, Matrix.one_apply]
    have hs : ∀ i, (star M) j₁ i = star (M i j₁) := fun _ => rfl
    simp_rw [hs]
    exact hinner j₁ j₂
  exact Matrix.mul_eq_one_comm.mp hleft

lemma linearIsometryEquivToUnitary_mulVec {d : ℕ}
    (T : EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d))
    (v : EuclideanSpace ℂ (Fin d)) :
    (linearIsometryEquivToUnitary T).1 *ᵥ (WithLp.equiv 2 (Fin d → ℂ) v) =
      WithLp.equiv 2 (Fin d → ℂ) (T v) := by
  let e : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)) :=
    EuclideanSpace.basisFun (Fin d) ℂ
  have h := LinearMap.toMatrix_mulVec_repr e.toBasis e.toBasis T.toLinearMap v
  simpa [linearIsometryEquivToUnitary, e] using h

lemma linearIsometryEquivToUnitary_refl (d : ℕ) :
    linearIsometryEquivToUnitary (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (Fin d))) = 1 := by
  apply Subtype.ext
  ext i j
  simp [linearIsometryEquivToUnitary, LinearMap.toMatrix_apply, Matrix.one_apply]

lemma linearIsometryEquivToUnitary_trans {d : ℕ}
    (T₁ T₂ : EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d)) :
    linearIsometryEquivToUnitary (T₁.trans T₂) =
      linearIsometryEquivToUnitary T₂ * linearIsometryEquivToUnitary T₁ := by
  apply Subtype.ext
  change LinearMap.toMatrix _ _ (T₂.toLinearMap.comp T₁.toLinearMap) =
    LinearMap.toMatrix _ _ T₂.toLinearMap * LinearMap.toMatrix _ _ T₁.toLinearMap
  exact LinearMap.toMatrix_comp _ _ _ _ _

lemma stdCompBasis_repr_eq_of_eq {k : ℕ} (hk : k + 2 ≤ Fintype.card X)
    {B₁ B₂ : Block X k} (hB : B₁ = B₂)
    (z₁ : stdCompSubmodule B₁) (z₂ : stdCompSubmodule B₂) (hz : z₁.1 = z₂.1) :
    (stdCompBasis hk B₁).repr z₁ = (stdCompBasis hk B₂).repr z₂ := by
  subst hB
  congr 1
  exact Subtype.ext hz

/-- Transition unitary matrix `U(g, B)` for the standard complement representation. -/
noncomputable def stdCompU {k : ℕ} (hk : k + 2 ≤ Fintype.card X)
    (g : Equiv.Perm X) (B : Block X k) :
    Matrix.unitaryGroup (Fin (Fintype.card X - k - 1)) ℂ :=
  linearIsometryEquivToUnitary
    (((stdCompBasis hk B).repr.symm.trans (stdCompTransport g B)).trans
      (stdCompBasis hk (g • B)).repr)

lemma stdCompU_mulVec {k : ℕ} (hk : k + 2 ≤ Fintype.card X)
    (g : Equiv.Perm X) (B : Block X k) (w : stdCompSubmodule B) :
    (stdCompU hk g B).1 *ᵥ WithLp.equiv 2 _ ((stdCompBasis hk B).repr w) =
      WithLp.equiv 2 _ ((stdCompBasis hk (g • B)).repr (stdCompTransport g B w)) := by
  unfold stdCompU
  rw [linearIsometryEquivToUnitary_mulVec]
  simp

lemma stdCompU_one {k : ℕ} (hk : k + 2 ≤ Fintype.card X) (B : Block X k) :
    stdCompU hk 1 B = 1 := by
  unfold stdCompU
  have hT : (((stdCompBasis hk B).repr.symm.trans (stdCompTransport 1 B)).trans
      (stdCompBasis hk ((1 : Equiv.Perm X) • B)).repr) =
      LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (Fin (Fintype.card X - k - 1))) := by
    ext v i
    have htr : (stdCompBasis hk ((1 : Equiv.Perm X) • B)).repr
        (stdCompTransport 1 B ((stdCompBasis hk B).repr.symm v)) =
        (stdCompBasis hk B).repr ((stdCompBasis hk B).repr.symm v) :=
      stdCompBasis_repr_eq_of_eq hk (one_smul _ _) _ _ (permIso_one _)
    change ((stdCompBasis hk ((1 : Equiv.Perm X) • B)).repr
      (stdCompTransport 1 B ((stdCompBasis hk B).repr.symm v))) i = v i
    rw [htr]
    simp
  rw [hT, linearIsometryEquivToUnitary_refl]

lemma stdCompU_mul {k : ℕ} (hk : k + 2 ≤ Fintype.card X)
    (g₁ g₂ : Equiv.Perm X) (B : Block X k) :
    stdCompU hk (g₁ * g₂) B = stdCompU hk g₁ (g₂ • B) * stdCompU hk g₂ B := by
  unfold stdCompU
  rw [← linearIsometryEquivToUnitary_trans]
  congr 1
  ext v i
  let z := (stdCompBasis hk B).repr.symm v
  have htr : (stdCompBasis hk ((g₁ * g₂) • B)).repr (stdCompTransport (g₁ * g₂) B z) =
      (stdCompBasis hk (g₁ • (g₂ • B))).repr
        (stdCompTransport g₁ (g₂ • B) (stdCompTransport g₂ B z)) :=
    stdCompBasis_repr_eq_of_eq hk (mul_smul g₁ g₂ B) _ _ (permIso_mul g₁ g₂ z.1)
  change ((stdCompBasis hk ((g₁ * g₂) • B)).repr (stdCompTransport (g₁ * g₂) B z)) i =
    ((stdCompBasis hk (g₁ • (g₂ • B))).repr
      (stdCompTransport g₁ (g₂ • B) ((stdCompBasis hk (g₂ • B)).repr.symm
        ((stdCompBasis hk (g₂ • B)).repr (stdCompTransport g₂ B z))))) i
  rw [LinearIsometryEquiv.symm_apply_apply, htr]

/-- **The standard complement quantum Johnson data** `QJData X k (Fin (v - k - 1))`
(paper §5, lines 129–135). -/
noncomputable def stdCompData {k : ℕ} (hk_pos : 1 ≤ k) (hk_le : k + 2 ≤ Fintype.card X) :
    QJData X k (Fin (Fintype.card X - k - 1)) where
  hk_pos := hk_pos
  hk_le := hk_le
  hd_pos := by rw [Fintype.card_fin]; omega
  U := stdCompU hk_le
  U_one := stdCompU_one hk_le
  U_mul := stdCompU_mul hk_le
  irred := fun χ hinv => by
    have hMpos : 0 < Fintype.card (Block X k) := by
      rw [card_block]; exact Nat.choose_pos (by omega)
    obtain ⟨B₀⟩ := Fintype.card_pos_iff.mp hMpos
    let ρ : blockStab X B₀ →* Matrix.unitaryGroup (Fin (Fintype.card X - k - 1)) ℂ :=
      { toFun := fun g => stdCompU hk_le g.1 B₀
        map_one' := stdCompU_one hk_le B₀
        map_mul' := fun g₁ g₂ => by
          change stdCompU hk_le (g₁.1 * g₂.1) B₀ = _
          rw [stdCompU_mul, mem_blockStab.mp g₂.2] }
    have hirred : ∀ W : Submodule ℂ (Fin (Fintype.card X - k - 1) → ℂ),
        (∀ g : blockStab X B₀, ∀ v ∈ W, (ρ g).1 *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤ := by
      intro W hWinv
      let eB : (Fin (Fintype.card X - k - 1) → ℂ) ≃ₗ[ℂ] stdCompSubmodule B₀ :=
        ((WithLp.linearEquiv 2 ℂ (Fin (Fintype.card X - k - 1) → ℂ)).symm).trans
          (stdCompBasis hk_le B₀).repr.symm.toLinearEquiv
      let W' : Submodule ℂ (stdCompSubmodule B₀) := W.map eB.toLinearMap
      have hW'inv : ∀ (g : blockStab X B₀) (z : stdCompSubmodule B₀), z ∈ W' →
          stdCompStabAct B₀ g z ∈ W' := by
        intro g z hz
        rcases Submodule.mem_map.mp hz with ⟨v, hvW, rfl⟩
        rw [Submodule.mem_map]
        refine ⟨(ρ g).1 *ᵥ v, hWinv g v hvW, ?_⟩
        have hv_eq : WithLp.equiv 2 _ ((stdCompBasis hk_le B₀).repr (eB v)) = v := by
          ext i; simp [eB]
        have hmul := stdCompU_mulVec hk_le g.1 B₀ (eB v)
        rw [hv_eq] at hmul
        have hrepr : (stdCompBasis hk_le (g.1 • B₀)).repr (stdCompTransport g.1 B₀ (eB v)) =
            (stdCompBasis hk_le B₀).repr (stdCompStabAct B₀ g (eB v)) :=
          stdCompBasis_repr_eq_of_eq hk_le (mem_blockStab.mp g.2) _ _ rfl
        rw [hrepr] at hmul
        apply (stdCompBasis hk_le B₀).repr.injective
        ext i
        have h1 : ((stdCompBasis hk_le B₀).repr (eB ((ρ g).1 *ᵥ v))) i = ((ρ g).1 *ᵥ v) i := by
          simp [eB]
        change ((stdCompBasis hk_le B₀).repr (eB ((ρ g).1 *ᵥ v))) i = _
        rw [h1]
        exact congrFun hmul i
      rcases stdComp_irreducible hk_le B₀ W' hW'inv with hbot | htop
      · left
        rw [Submodule.eq_bot_iff]
        intro v hv
        have : eB v ∈ W' := Submodule.mem_map_of_mem hv
        rw [hbot, Submodule.mem_bot] at this
        exact eB.injective (this.trans (map_zero eB).symm)
      · right
        rw [Submodule.eq_top_iff']
        intro v
        have : eB v ∈ W' := htop ▸ Submodule.mem_top
        rcases Submodule.mem_map.mp this with ⟨u, huW, huv⟩
        rwa [← eB.injective huv]
    have hcomm : ∀ g : blockStab X B₀, (ρ g).1 * χ B₀ * star (ρ g).1 = χ B₀ := by
      intro g
      have hgb : g.1⁻¹ • B₀ = B₀ := inv_smul_eq_iff.mpr (mem_blockStab.mp g.2).symm
      have h := hinv g.1 B₀
      rwa [hgb] at h
    have hdpos : 0 < Fintype.card (Fin (Fintype.card X - k - 1)) := by
      rw [Fintype.card_fin]; omega
    obtain ⟨c, hc⟩ := schur_scalar_of_irreducible ρ hdpos hirred hcomm
    refine ⟨c, ?_⟩
    funext B
    obtain ⟨g, hg⟩ := perm_transitive_block X B₀ B
    have hgb : g⁻¹ • B = B₀ := inv_smul_eq_iff.mpr hg.symm
    have h := hinv g B
    rw [hgb, hc, Matrix.mul_smul, Matrix.smul_mul, unitary_conj_one] at h
    exact h.symm

/-! ### Coordinate-free Rank-One Outer Product on Standard Complement Fibers -/

/-- Rank-one positive matrix `w w^*` in fiber coordinates on `stdCompSubmodule B`. -/
noncomputable def stdCompProj {k : ℕ} (hk : k + 2 ≤ Fintype.card X)
    (B : Block X k) (w : stdCompSubmodule B) :
    Matrix (Fin (Fintype.card X - k - 1)) (Fin (Fintype.card X - k - 1)) ℂ :=
  outerProj (WithLp.equiv 2 _ ((stdCompBasis hk B).repr w))

lemma stdCompProj_posSemidef {k : ℕ} (hk : k + 2 ≤ Fintype.card X)
    (B : Block X k) (w : stdCompSubmodule B) :
    (stdCompProj hk B w).PosSemidef :=
  outerProj_posSemidef _

lemma stdCompProj_trace_re {k : ℕ} (hk : k + 2 ≤ Fintype.card X)
    (B : Block X k) (w : stdCompSubmodule B) :
    (stdCompProj hk B w).trace.re = ∑ x : X, ‖w.1 x‖ ^ 2 := by
  unfold stdCompProj
  rw [trace_re_outerProj]
  have hnorm : ‖(stdCompBasis hk B).repr w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [(stdCompBasis hk B).repr.norm_map]
  have h1 : ‖(stdCompBasis hk B).repr w‖ ^ 2 =
      ∑ i : Fin (Fintype.card X - k - 1),
        ‖(WithLp.equiv 2 _ ((stdCompBasis hk B).repr w)) i‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    rfl
  have h2 : ‖w‖ ^ 2 = ∑ x : X, ‖w.1 x‖ ^ 2 := by
    change ‖w.1‖ ^ 2 = _
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  linarith

lemma stdCompProj_ne_zero {k : ℕ} (hk : k + 2 ≤ Fintype.card X)
    (B : Block X k) {w : stdCompSubmodule B} (hw : w ≠ 0) :
    stdCompProj hk B w ≠ 0 := by
  unfold stdCompProj
  rw [ne_eq, outerProj_eq_zero_iff]
  intro h0
  apply hw
  apply (stdCompBasis hk B).repr.injective
  rw [map_zero]
  exact (WithLp.equiv 2 _).injective h0

lemma stdCompProj_rank {k : ℕ} (hk : k + 2 ≤ Fintype.card X)
    (B : Block X k) {w : stdCompSubmodule B} (hw : w ≠ 0) :
    (stdCompProj hk B w).rank = 1 := by
  apply rank_outerProj_of_ne_zero
  intro h0
  exact stdCompProj_ne_zero hk B hw ((outerProj_eq_zero_iff _).mpr h0)

lemma stdCompProj_transport {k : ℕ} (hk : k + 2 ≤ Fintype.card X)
    (g : Equiv.Perm X) (B : Block X k) (w : stdCompSubmodule B) :
    (stdCompU hk g B).1 * stdCompProj hk B w * star (stdCompU hk g B).1 =
      stdCompProj hk (g • B) (stdCompTransport g B w) := by
  unfold stdCompProj
  rw [outerProj_conj_unitary, stdCompU_mulVec]

lemma stdCompProj_smul {k : ℕ} (hk : k + 2 ≤ Fintype.card X)
    (B : Block X k) (c : ℂ) (w : stdCompSubmodule B) :
    stdCompProj hk B (c • w) = ((‖c‖ ^ 2 : ℝ) : ℂ) • stdCompProj hk B w := by
  unfold stdCompProj
  have h : WithLp.equiv 2 _ ((stdCompBasis hk B).repr (c • w)) =
      c • WithLp.equiv 2 _ ((stdCompBasis hk B).repr w) := by
    rw [map_smul]; rfl
  rw [h, outerProj_smul]

end StandardComplement

end QuantumJohnson
