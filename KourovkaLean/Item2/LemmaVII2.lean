import KourovkaLean.Item2.Weil
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Vol. II, Part VII, Lemma VII.2

The structure of steps 1 to 5 is the source's. Steps 6 and 7, at the end of `Main.lean`, are replaced: see
`DECISIONS.md`.
-/

universe u

namespace Kourovka

open Module
open scoped commutatorElement IsMulCommutative

/-- The situation after the choice of `H` in the source: `G` is a finite group acting faithfully
on `V`, `dim V = d`, with a surjection `φ : G → T`, and no proper subgroup maps onto `T`. -/
structure MinPair {T : Type u} [Group T] (d : ℕ) {G V : Type} [Group G] [AddCommGroup V]
    [Module F2bar V] (φ : G →* T) (ρ : G →* Module.End F2bar V) : Prop where
  least : IsLeast {d | IsQuotientOfFiniteLinear T d} d
  surj : Function.Surjective φ
  dim : finrank F2bar V = d
  faithful : Function.Injective ρ
  min : ∀ X : Subgroup G, X.map φ = ⊤ → X = ⊤

theorem commutator_eq_top_of_simple {T : Type u} [Group T] [IsSimpleGroup T]
    (hT : ∃ x y : T, x * y ≠ y * x) : ⁅(⊤ : Subgroup T), (⊤ : Subgroup T)⁆ = ⊤ := by
  have hn : (⁅(⊤ : Subgroup T), (⊤ : Subgroup T)⁆).Normal := inferInstance
  refine hn.eq_bot_or_eq_top.resolve_left fun h ↦ ?_
  obtain ⟨x, y, hxy⟩ := hT
  have h1 : ⁅x, y⁆ ∈ ⁅(⊤ : Subgroup T), (⊤ : Subgroup T)⁆ :=
    Subgroup.commutator_mem_commutator trivial trivial
  rw [h, Subgroup.mem_bot] at h1
  exact hxy (commutatorElement_eq_one_iff_mul_comm.1 h1)

namespace MinPair

variable {T : Type u} [Group T] [IsSimpleGroup T] {d : ℕ} {G V : Type} [Group G] [Finite G]
  [AddCommGroup V] [Module F2bar V] [FiniteDimensional F2bar V] {φ : G →* T}
  {ρ : G →* Module.End F2bar V}

omit [Finite G] [FiniteDimensional F2bar V] in
/-- Step 1: a proper normal subgroup lies in `N₀ = ker φ`. -/
theorem le_ker (h : MinPair d φ ρ) (Y : Subgroup G) [Y.Normal] (hY : Y ≠ ⊤) : Y ≤ φ.ker := by
  have hn : (Y.map φ).Normal := Subgroup.Normal.map inferInstance φ h.surj
  rcases hn.eq_bot_or_eq_top with h1 | h1
  · exact (Subgroup.map_eq_bot_iff _).1 h1
  · exact absurd (h.min Y h1) hY

omit [Finite G] [FiniteDimensional F2bar V] in
/-- Step 1: `G` is perfect. -/
theorem perfect (h : MinPair d φ ρ) (hT : ∃ x y : T, x * y ≠ y * x) :
    ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ = ⊤ := by
  refine h.min _ ?_
  rw [Subgroup.map_commutator, Subgroup.map_top_of_surjective φ h.surj,
    commutator_eq_top_of_simple hT]

omit [Finite G] [FiniteDimensional F2bar V] in
theorem trivial_of_commute (h : MinPair d φ ρ) (hT : ∃ x y : T, x * y ≠ y * x) {C : Type*}
    [Group C] (f : G →* C) (hf : ∀ x y, f x * f y = f y * f x) (x : G) : f x = 1 := by
  have h1 : ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ ≤ f.ker := by
    rw [Subgroup.commutator_le]
    intro a _ b _
    rw [MonoidHom.mem_ker, map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.2 (hf a b)
  rw [h.perfect hT] at h1
  exact h1 trivial

omit [Finite G] [FiniteDimensional F2bar V] in
theorem exists_ne_one (h : MinPair d φ ρ) : ∃ g : G, ρ g ≠ 1 := by
  obtain ⟨t, ht⟩ := exists_ne (1 : T)
  obtain ⟨g, rfl⟩ := h.surj t
  refine ⟨g, fun hg ↦ ht ?_⟩
  rw [h.faithful (hg.trans (map_one ρ).symm), map_one]

omit [FiniteDimensional F2bar V] in
/-- A representation of `G` of degree `< d` is trivial. -/
theorem small_trivial (h : MinPair d φ ρ) {U : Type*} [AddCommGroup U] [Module F2bar U]
    [FiniteDimensional F2bar U] (σ : G →* Module.End F2bar U) (hU : finrank F2bar U < d) (g : G) :
    σ g = 1 := by
  have h1 := h.min _ (map_ker_eq_top_of_finrank_lt h.least φ h.surj σ hU)
  exact MonoidHom.mem_ker.1 (h1 ▸ Subgroup.mem_top g)

/-- Step 2: `G` is irreducible on `V`. -/
theorem irreducible (h : MinPair d φ ρ) (hT : ∃ x y : T, x * y ≠ y * x)
    (W : Submodule F2bar V) (hW : ∀ g, ∀ x ∈ W, ρ g x ∈ W) (h0 : W ≠ ⊥) : W = ⊤ := by
  by_contra h1
  have hlt : finrank F2bar W < d := h.dim ▸ Submodule.finrank_lt h1
  have hlt' : finrank F2bar (V ⧸ W) < d := by
    have h2 := W.finrank_quotient_add_finrank
    have h3 : 0 < finrank F2bar W := Submodule.one_le_finrank_iff.2 h0
    have := h.dim
    omega
  have h2 : ∀ g, g ∈ (subRep ρ W hW).ker := fun g ↦ h.small_trivial (subRep ρ W hW) hlt g
  have h3 : ∀ g, g ∈ (quotRep ρ W hW).ker := fun g ↦ h.small_trivial (quotRep ρ W hW) hlt' g
  obtain ⟨g, hg⟩ := h.exists_ne_one
  refine hg ?_
  have h4 := h.trivial_of_commute hT (MonoidHom.id G) (fun x y ↦ h.faithful ?_) g
  · rw [show g = 1 from h4, map_one]
  · simpa using commute_of_mem_ker ρ W hW (h2 x) (h3 x) (h2 y) (h3 y)

theorem nontrivial_V (h : MinPair d φ ρ) : Nontrivial V := by
  obtain ⟨g, hg⟩ := h.exists_ne_one
  by_contra h1
  rw [not_nontrivial_iff_subsingleton] at h1
  exact hg (LinearMap.ext fun x ↦ Subsingleton.elim _ _)

/-- Schur: an operator commuting with `G` is a scalar. -/
theorem schur (h : MinPair d φ ρ) (hT : ∃ x y : T, x * y ≠ y * x) (m : Module.End F2bar V)
    (hm : ∀ g, ρ g * m = m * ρ g) : ∃ c : F2bar, m = c • 1 := by
  have := h.nontrivial_V
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue m
  refine ⟨c, ?_⟩
  have h1 : Module.End.eigenspace m c = ⊤ := by
    refine h.irreducible hT _ (fun g x hx ↦ ?_) hc
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    have h2 := LinearMap.congr_fun (hm g) x
    simp only [mul_apply_eq_comp, hx, map_smul] at h2
    exact h2.symm
  ext x
  exact Module.End.mem_eigenspace_iff.1 (h1 ▸ Submodule.mem_top (x := x))

omit [IsSimpleGroup T] [Finite G] [FiniteDimensional F2bar V] in
theorem mem_center_of_scalar (h : MinPair d φ ρ) {g : G} {c : F2bar} (hg : ρ g = c • 1) :
    g ∈ Subgroup.center G := by
  rw [Subgroup.mem_center_iff]
  intro x
  apply h.faithful
  rw [map_mul, map_mul, hg]
  simp

/-- Step 3: an abelian normal subgroup is central. -/
theorem abelian_normal_le_center (h : MinPair d φ ρ) (hT : ∃ x y : T, x * y ≠ y * x)
    (N : Subgroup G) [N.Normal] (hN : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a) :
    N ≤ Subgroup.center G := by
  classical
  have := h.nontrivial_V
  -- the weights of `N` on `V`
  let Ω := {χ : N → F2bar // ∃ v : V, v ≠ 0 ∧ ∀ a : N, ρ a v = χ a • v}
  -- there is a weight
  obtain ⟨χ₀⟩ : Nonempty Ω := by
    obtain ⟨X, hX, hinv, hmin⟩ := exists_min_invariant (fun a : N ↦ ρ a)
    have hXn : Nontrivial X := Submodule.nontrivial_iff_ne_bot.2 hX
    have key : ∀ a : N, ∃ c : F2bar, ∀ x ∈ X, ρ a x = c • x := by
      intro a
      obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue ((ρ a).restrict (hinv a))
      obtain ⟨x, hx, hx0⟩ := hc.exists_hasEigenvector
      refine ⟨c, ?_⟩
      have h1 : X ⊓ Module.End.eigenspace (ρ a) c = X := by
        refine hmin _ inf_le_left (fun h0 ↦ hx0 ?_) (fun b y hy ↦ ⟨hinv b y hy.1, ?_⟩)
        · have h2 : (x : V) ∈ X ⊓ Module.End.eigenspace (ρ a) c :=
            ⟨x.property, Module.End.mem_eigenspace_iff.2
              (congrArg Subtype.val (Module.End.mem_eigenspace_iff.1 hx))⟩
          rw [h0, Submodule.mem_bot] at h2
          exact Subtype.ext h2
        · have h2 := Module.End.mem_eigenspace_iff.1 hy.2
          have h3 : ρ a (ρ b y) = ρ b (ρ a y) := by
            rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul,
              hN a a.property b b.property]
          exact Module.End.mem_eigenspace_iff.2 (by rw [h3, h2, map_smul])
      intro x hx
      rw [← h1] at hx
      exact Module.End.mem_eigenspace_iff.1 hx.2
    choose c hc using key
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff X).1 hX
    exact ⟨⟨c, x, hx0, fun a ↦ hc a x hx⟩⟩
  -- there are at most `d` weights
  choose v hv0 hv using fun χ : Ω ↦ χ.property
  have hli : LinearIndependent F2bar v := linearIndependent_of_eigen (fun a : N ↦ ρ a)
    (fun χ : Ω ↦ χ.val) v hv0 hv Subtype.val_injective
  have : Finite Ω := hli.finite
  have := Fintype.ofFinite Ω
  have hcard : Fintype.card Ω ≤ d := h.dim ▸ hli.fintype_card_le_finrank
  -- `G` permutes the weights
  have hconj : ∀ (g : G) (a : N) (x : V),
      ρ a (ρ g x) = ρ g (ρ (MulAut.conjNormal g⁻¹ a : N) x) := by
    intro g a x
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul]
    congr 2
    simp [mul_assoc]
  have hinj : ∀ g x, ρ g x = 0 → x = 0 := by
    intro g x hx
    have : ρ g⁻¹ (ρ g x) = x := by
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
    rw [← this, hx, map_zero]
  let act : MulAction G Ω :=
    { smul := fun g χ ↦ ⟨fun a ↦ χ.val (MulAut.conjNormal g⁻¹ a), by
        obtain ⟨x, hx, hx'⟩ := χ.property
        exact ⟨ρ g x, fun h0 ↦ hx (hinj g x h0), fun a ↦ by rw [hconj, hx', map_smul]⟩⟩
      one_smul := fun χ ↦ Subtype.ext <| funext fun a ↦ by
        change χ.val _ = χ.val a
        simp
      mul_smul := fun g g' χ ↦ Subtype.ext <| funext fun a ↦ by
        change χ.val _ = χ.val _
        rw [mul_inv_rev, map_mul]
        rfl }
  have hsmul : ∀ (g : G) (χ : Ω) (a : N), (g • χ).val a = χ.val (MulAut.conjNormal g⁻¹ a) :=
    fun _ _ _ ↦ rfl
  -- the permutation representation on functions with sum zero has degree `< d`
  let P : G →* Module.End F2bar (Ω → F2bar) :=
    { toFun := fun g ↦ LinearMap.funLeft F2bar F2bar (fun χ ↦ g⁻¹ • χ)
      map_one' := by ext; simp
      map_mul' := fun g g' ↦ by ext; simp [mul_smul] }
  have hP : ∀ g f χ, P g f χ = f (g⁻¹ • χ) := fun _ _ _ ↦ rfl
  let s : (Ω → F2bar) →ₗ[F2bar] F2bar := ∑ χ, LinearMap.proj χ
  have hs : ∀ f, s f = ∑ χ, f χ := fun f ↦ by simp [s]
  have hinv : ∀ g, ∀ f ∈ LinearMap.ker s, P g f ∈ LinearMap.ker s := by
    intro g f hf
    rw [LinearMap.mem_ker, hs] at hf ⊢
    rw [← hf]
    exact Equiv.sum_comp (MulAction.toPerm g⁻¹) f
  have hne : LinearMap.ker s ≠ ⊤ := by
    intro h0
    have h1 : Pi.single χ₀ (1 : F2bar) ∈ LinearMap.ker s := h0 ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, hs, Finset.sum_pi_single'] at h1
    simp at h1
  have hlt : finrank F2bar (LinearMap.ker s) < d := by
    refine (Submodule.finrank_lt hne).trans_le ?_
    rwa [finrank_fintype_fun_eq_card]
  have htriv : ∀ g, ∀ f ∈ LinearMap.ker s, P g f = f := fun g f hf ↦
    congrArg Subtype.val (LinearMap.congr_fun
      (h.small_trivial (subRep P _ hinv) hlt g) ⟨f, hf⟩)
  -- so every `g ∈ G` acts on the weights with square one
  have hsq : ∀ (g : G) (χ : Ω), g • g • χ = χ := by
    intro g χ
    by_cases h0 : g • χ = χ
    · rw [h0, h0]
    let e : Ω → F2bar := Pi.single χ 1 + Pi.single (g • χ) 1
    have he : e ∈ LinearMap.ker s := by
      rw [LinearMap.mem_ker, hs]
      simp only [e, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
        ite_true]
      exact CharTwo.add_self_eq_zero 1
    have h1 := congrFun (htriv g e he) (g • g • χ)
    rw [hP, inv_smul_smul] at h1
    by_contra h2
    have h3 : g • g • χ ≠ g • χ := fun h4 ↦ h0 (smul_left_cancel g h4)
    simp [e, h0, h2, h3] at h1
  have hfix : ∀ (g : G) (χ : Ω), g • χ = χ := by
    have h1 : ∀ x y : Equiv.Perm Ω, x * x = 1 → y * y = 1 → (x * y) * (x * y) = 1 →
        x * y = y * x := by
      intro x y hx hy hxy
      calc x * y = (x * y)⁻¹ := eq_inv_of_mul_eq_one_left hxy
        _ = y⁻¹ * x⁻¹ := mul_inv_rev _ _
        _ = y * x := by
          rw [← eq_inv_of_mul_eq_one_left hx, ← eq_inv_of_mul_eq_one_left hy]
    have h2 : ∀ g : G, MulAction.toPermHom G Ω g * MulAction.toPermHom G Ω g = 1 := fun g ↦
      Equiv.ext fun χ ↦ hsq g χ
    intro g χ
    have h3 := h.trivial_of_commute hT (MulAction.toPermHom G Ω)
      (fun x y ↦ h1 _ _ (h2 x) (h2 y) (by rw [← map_mul]; exact h2 _)) g
    exact congrArg (fun p : Equiv.Perm Ω ↦ p χ) h3
  -- hence the weight space of `χ₀` is everything and `N` acts by scalars
  let W : Submodule F2bar V := ⨅ a : N, Module.End.eigenspace (ρ a) (χ₀.val a)
  have hWm : ∀ x, x ∈ W ↔ ∀ a : N, ρ a x = χ₀.val a • x := fun x ↦ by
    simp [W, Submodule.mem_iInf]
  have hW : W = ⊤ := by
    refine h.irreducible hT W (fun g x hx ↦ ?_) fun h0 ↦ ?_
    · rw [hWm] at hx ⊢
      intro a
      rw [hconj, hx, map_smul, ← hsmul, hfix]
    · have h1 := (hWm _).2 (hv χ₀)
      rw [h0, Submodule.mem_bot] at h1
      exact hv0 χ₀ h1
  intro a ha
  refine h.mem_center_of_scalar (c := χ₀.val ⟨a, ha⟩) (LinearMap.ext fun x ↦ ?_)
  exact (hWm x).1 (hW ▸ Submodule.mem_top) ⟨a, ha⟩

/-- Step 1: `N₀ ≤ Φ(G)`, so `N₀` is nilpotent. -/
theorem nilpotent_ker (h : MinPair d φ ρ) : Group.IsNilpotent φ.ker := by
  have h1 : φ.ker ≤ frattini G := by
    refine le_iInf₂ fun M hM ↦ ?_
    by_contra h2
    have h3 : M ⊔ φ.ker = ⊤ := hM.2 _ (left_lt_sup.2 h2)
    refine hM.1 (h.min M ?_)
    have h4 := congrArg (Subgroup.map φ) h3
    rwa [Subgroup.map_sup, (Subgroup.map_eq_bot_iff _).2 le_rfl, sup_bot_eq,
      Subgroup.map_top_of_surjective φ h.surj] at h4
  have := frattini_nilpotent (G := G)
  exact Group.nilpotent_of_mulEquiv (Subgroup.subgroupOfEquivOfLe h1)

/-- A 2-group acting on a nonzero space in characteristic 2 fixes a nonzero vector. -/
theorem _root_.Kourovka.exists_fixed_vector {P V : Type} [Group P] [Finite P] (hP : IsPGroup 2 P)
    [AddCommGroup V] [Module F2bar V] [Nontrivial V] (σ : P →* Module.End F2bar V) :
    ∃ v : V, v ≠ 0 ∧ ∀ p, σ p v = v := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let _ : Module (ZMod 2) V := Module.compHom V (algebraMap (ZMod 2) F2bar)
  let S : Submodule (ZMod 2) V := Submodule.span (ZMod 2) (Set.range fun p ↦ σ p v)
  have hfin : Module.Finite (ZMod 2) S := Module.Finite.span_of_finite _ (Set.finite_range _)
  have hS : Finite S := Module.finite_of_finite (ZMod 2)
  have hvS : v ∈ S := Submodule.subset_span ⟨1, by simp⟩
  have hσ : ∀ p, ∀ x ∈ S, σ p x ∈ S := by
    intro p x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨q, rfl⟩ := hx
      exact Submodule.subset_span ⟨p * q, by simp⟩
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact S.add_mem ha hb
    | smul c a _ ha =>
      have : σ p (c • a) = c • σ p a := (σ p).map_smul (algebraMap (ZMod 2) F2bar c) a
      rw [this]; exact S.smul_mem _ ha
  let act : MulAction P S :=
    { smul := fun p x ↦ ⟨σ p x, hσ p x x.property⟩
      one_smul := fun x ↦ Subtype.ext (by change σ 1 (x : V) = x; simp)
      mul_smul := fun p q x ↦ Subtype.ext (by
        change σ (p * q) (x : V) = σ p (σ q x); simp) }
  have h2 : 2 ∣ Nat.card S := by
    have h4 : v + v = 0 := by
      have h6 : (2 : F2bar) = 0 := CharTwo.two_eq_zero
      have h5 := two_smul F2bar v
      rwa [h6, zero_smul, eq_comm] at h5
    have h3 : addOrderOf (⟨v, hvS⟩ : S) = 2 := by
      refine addOrderOf_eq_prime (Subtype.ext ?_) fun h0 ↦ hv (congrArg Subtype.val h0)
      rw [two_nsmul]
      exact h4
    have h6 := addOrderOf_dvd_natCard (⟨v, hvS⟩ : S)
    rwa [h3] at h6
  obtain ⟨b, hb, hb0⟩ := hP.exists_fixed_point_of_prime_dvd_card_of_fixed_point S h2
    (a := 0) (fun p ↦ Subtype.ext (map_zero (σ p)))
  exact ⟨b, fun h0 ↦ hb0 (Subtype.ext h0.symm), fun p ↦ congrArg Subtype.val (hb p)⟩

/-- Step 2: `|N₀|` is odd. -/
theorem odd_ker (h : MinPair d φ ρ) (hT : ∃ x y : T, x * y ≠ y * x) :
    Odd (Nat.card φ.ker) := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  intro h2
  have := h.nontrivial_V
  have := h.nilpotent_ker
  obtain ⟨P⟩ : Nonempty (Sylow 2 φ.ker) := inferInstance
  have hPn : (P : Subgroup φ.ker).Normal := inferInstance
  have hPc : (P : Subgroup φ.ker).Characteristic := P.characteristic_of_normal hPn
  let Q : Subgroup G := (P : Subgroup φ.ker).map φ.ker.subtype
  have hQn : Q.Normal := inferInstance
  have hQ : IsPGroup 2 Q := P.isPGroup.map _
  obtain ⟨v, hv, hfix⟩ := exists_fixed_vector hQ (ρ.comp Q.subtype)
  let W : Submodule F2bar V := ⨅ q : Q, Module.End.eigenspace (ρ q) 1
  have hWm : ∀ x, x ∈ W ↔ ∀ q : Q, ρ q x = x := fun x ↦ by
    simp [W, Submodule.mem_iInf]
  have hW : W = ⊤ := by
    refine h.irreducible hT W (fun g x hx ↦ ?_) fun h0 ↦ ?_
    · rw [hWm] at hx ⊢
      intro q
      have h1 := hx ⟨g⁻¹ * q * g⁻¹⁻¹, hQn.conj_mem q q.property g⁻¹⟩
      calc ρ q (ρ g x) = ρ g (ρ (g⁻¹ * q * g⁻¹⁻¹) x) := by
            rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul]
            congr 2; group
        _ = ρ g x := by rw [h1]
    · have h1 := (hWm v).2 hfix
      rw [h0, Submodule.mem_bot] at h1
      exact hv h1
  refine P.ne_bot_of_dvd_card h2 ((Subgroup.eq_bot_iff_forall _).2 fun p hp ↦ ?_)
  have h1 : (p : G) ∈ Q := ⟨p, hp, rfl⟩
  refine Subtype.ext (h.faithful ?_)
  rw [Subgroup.coe_one, map_one]
  exact LinearMap.ext fun x ↦ (hWm x).1 (hW ▸ Submodule.mem_top) ⟨p, h1⟩

end MinPair

end Kourovka
