import KourovkaLean.Item4.Dichotomy
import KourovkaLean.Item1.SolvableRadical

/-!
# TEXT L, Proposition 2.4
-/

universe u

namespace Kourovka.Item4

open Module
open scoped commutatorElement IsMulCommutative

/-- An alternating nondegenerate pairing of exponent `r` into `Eˣ`, as a form over `F_r`. -/
theorem exists_form {r p : ℕ} [hr : Fact r.Prime] [hp : Fact p.Prime] (hrp : r ≠ p) {A : Type}
    [CommGroup A] [Module (ZMod r) (Additive A)] (hA : ∀ a : A, a ^ r = 1)
    (γ : A →* A →* (Fbar p)ˣ) (halt : ∀ a, γ a a = 1) (hnd : ∀ b, (∀ a, γ a b = 1) → b = 1) :
    ∃ ω : Additive A →ₗ[ZMod r] Additive A →ₗ[ZMod r] ZMod r, (∀ v, ω v v = 0) ∧
      (∀ v, (∀ u, ω u v = 0) → v = 0) ∧ ∀ a b a' b' : A, γ a b = γ a' b' →
        ω (.ofMul a) (.ofMul b) = ω (.ofMul a') (.ofMul b') := by
  have : NeZero r := ⟨hr.out.ne_zero⟩
  have : NeZero ((r : ℕ) : Fbar p) := ⟨fun h ↦ hrp (by
    rw [CharP.cast_eq_zero_iff (Fbar p) p] at h
    exact ((Nat.prime_dvd_prime_iff_eq hp.out hr.out).1 h).symm)⟩
  have hcard : Nat.card (rootsOfUnity r (Fbar p)) = r :=
    HasEnoughRootsOfUnity.natCard_rootsOfUnity (Fbar p) r
  have hcyc : IsCyclic (rootsOfUnity r (Fbar p)) := inferInstance
  let lg : rootsOfUnity r (Fbar p) ≃* Multiplicative (ZMod r) :=
    mulEquivOfCyclicCardEq (by rw [hcard]; simp)
  have hmem : ∀ a b, γ a b ∈ rootsOfUnity r (Fbar p) := fun a b ↦ by
    rw [mem_rootsOfUnity, ← map_pow, hA, map_one]
  let f : A → A → ZMod r := fun a b ↦ (lg ⟨γ a b, hmem a b⟩).toAdd
  have h1 : ∀ a a' b, f (a * a') b = f a b + f a' b := by
    intro a a' b
    have e : (⟨γ (a * a') b, hmem _ _⟩ : rootsOfUnity r (Fbar p)) =
      ⟨γ a b, hmem _ _⟩ * ⟨γ a' b, hmem _ _⟩ := Subtype.ext (by simp)
    simp only [f]
    rw [e, map_mul, toAdd_mul]
  have h2 : ∀ a b b', f a (b * b') = f a b + f a b' := by
    intro a b b'
    have e : (⟨γ a (b * b'), hmem _ _⟩ : rootsOfUnity r (Fbar p)) =
      ⟨γ a b, hmem _ _⟩ * ⟨γ a b', hmem _ _⟩ := Subtype.ext (by simp)
    simp only [f]
    rw [e, map_mul, toAdd_mul]
  have h0 : ∀ a b, f a b = 0 ↔ γ a b = 1 := by
    intro a b
    simp only [f]
    rw [toAdd_eq_zero, map_eq_one_iff lg lg.injective]
    exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩
  let L : Additive A → Additive A →+ ZMod r := fun a ↦
    AddMonoidHom.mk' (fun b ↦ f a.toMul b.toMul) fun b b' ↦ h2 _ _ _
  let R : Additive A → Additive A →+ ZMod r := fun b ↦
    AddMonoidHom.mk' (fun a ↦ f a.toMul b.toMul) fun a a' ↦ h1 _ _ _
  let ω : Additive A →ₗ[ZMod r] Additive A →ₗ[ZMod r] ZMod r :=
    LinearMap.mk₂ (ZMod r) (fun a b ↦ f a.toMul b.toMul) (fun a a' b ↦ h1 _ _ _)
      (fun c a b ↦ ZMod.map_smul (R b) c a) (fun a b b' ↦ h2 _ _ _)
      (fun c a b ↦ ZMod.map_smul (L a) c b)
  have hω : ∀ a b : Additive A, ω a b = f a.toMul b.toMul := fun _ _ ↦ rfl
  refine ⟨ω, fun v ↦ ?_, fun v hv ↦ ?_, fun a b a' b' hab ↦ ?_⟩
  · rw [hω, h0]; exact halt _
  · have h3 := hnd v.toMul fun a ↦ (h0 _ _).1 ((hω (.ofMul a) v).symm.trans (hv (.ofMul a)))
    exact congrArg Additive.ofMul h3
  · rw [hω, hω]
    simp only [f, toMul_ofMul, hab]

theorem symplectic_of_pairing_aux {r p : ℕ} [hr : Fact r.Prime] [hp : Fact p.Prime] (hrp : r ≠ p)
    {A X : Type} [CommGroup A] [Finite A] [Group X] [Module (ZMod r) (Additive A)]
    (hA : ∀ a : A, a ^ r = 1) (γ : A →* A →* (Fbar p)ˣ) (halt : ∀ a, γ a a = 1)
    (hnd : ∀ b, (∀ a, γ a b = 1) → b = 1) (α : X →* MulAut A)
    (hαγ : ∀ g u v, γ (α g u) (α g v) = γ u v) :
    ∃ (m : ℕ) (Θ : X →* Matrix.symplecticGroup (Fin m) (ZMod r)), Nat.card A = r ^ (2 * m) ∧
      ∀ x, Θ x = 1 → α x = 1 := by
  have hfd : FiniteDimensional (ZMod r) (Additive A) := Module.Finite.of_finite
  obtain ⟨ω, hω1, hω2, hω3⟩ := exists_form hrp hA γ halt hnd
  let ψ : X →* AddMonoid.End (Additive A) :=
    { toFun := fun g ↦ MonoidHom.toAdditive (α g).toMonoidHom
      map_one' := by rw [map_one]; rfl
      map_mul' := fun g h ↦ by rw [map_mul]; rfl }
  obtain ⟨ρ, hρ⟩ := zmod_rep_aux (p := r) ψ
  have hρ' : ∀ g (a : A), ρ g (Additive.ofMul a) = Additive.ofMul (α g a) := fun g a ↦
    hρ g (Additive.ofMul a)
  obtain ⟨m, Θ, hm, hΘ⟩ := exists_symplectic_hom ω hω1 hω2 ρ fun g u v ↦ by
    obtain ⟨u, rfl⟩ := Additive.ofMul.surjective u
    obtain ⟨v, rfl⟩ := Additive.ofMul.surjective v
    rw [hρ', hρ']
    exact hω3 _ _ _ _ (hαγ g u v)
  refine ⟨m, Θ, ?_, fun g hg ↦ ?_⟩
  · have h1 := Module.natCard_eq_pow_finrank (K := ZMod r) (V := Additive A)
    rw [Nat.card_zmod, hm] at h1
    exact h1
  · ext a
    have h3 := LinearMap.congr_fun (hΘ g hg) (Additive.ofMul a)
    rw [hρ', one_apply_eq_self] at h3
    exact Additive.ofMul.injective h3

/-- A group acting on `A` and preserving a nondegenerate alternating pairing of exponent `r` maps to
`Sp(2m, r)`, `|A| = r^{2m}`. -/
theorem symplectic_of_pairing {r p : ℕ} [hr : Fact r.Prime] [hp : Fact p.Prime] (hrp : r ≠ p)
    {A X : Type} [CommGroup A] [Finite A] [Group X]
    (hA : ∀ a : A, a ^ r = 1) (γ : A →* A →* (Fbar p)ˣ) (halt : ∀ a, γ a a = 1)
    (hnd : ∀ b, (∀ a, γ a b = 1) → b = 1) (α : X →* MulAut A)
    (hαγ : ∀ g u v, γ (α g u) (α g v) = γ u v) :
    ∃ (m : ℕ) (Θ : X →* Matrix.symplecticGroup (Fin m) (ZMod r)), Nat.card A = r ^ (2 * m) ∧
      ∀ x, Θ x = 1 → α x = 1 :=
  @symplectic_of_pairing_aux r p hr hp hrp A X _ _ _
    (AddCommGroup.zmodModule fun a ↦ congrArg Additive.ofMul (hA a.toMul)) hA γ halt hnd α hαγ

namespace Cover

variable {T : Type u} [Group T] [IsSimpleGroup T] {p : ℕ} [hp : Fact p.Prime]
  {X : Type} {W : Type*} [Group X] [Finite X] [AddCommGroup W] [Module (Fbar p) W]
  [FiniteDimensional (Fbar p) W] {φ : X →* T} {σ : X →* Module.End (Fbar p) W}

/-- "Case Q nonabelian": alternative (C). -/
theorem symplecticCase_of_nonabelian (h : Cover φ σ) (hT : ∃ x y : T, x * y ≠ y * x) {r : ℕ}
    [hr : Fact r.Prime] (hrp : r ≠ p) (Q : Subgroup X) [Q.Normal] (hQr : IsPGroup r Q)
    (hQ : ¬ ∀ a ∈ Q, ∀ b ∈ Q, a * b = b * a)
    (hQmin : ∀ R : Subgroup X, R.Normal → R < Q → R ≤ Subgroup.center X) {D : ℕ}
    (hD : finrank (Fbar p) W ≤ D) : SymplecticCase p T D := by
  classical
  have hWnt := h.irred.1
  have hTfin : Finite T := Finite.of_surjective φ h.surj
  have hQnt : Nontrivial Q := by
    refine (Subgroup.nontrivial_iff_ne_bot Q).2 fun h0 ↦ hQ ?_
    rw [h0]
    intro a ha b hb
    rw [Subgroup.mem_bot.1 ha, Subgroup.mem_bot.1 hb]
  have hQc : ¬ Q ≤ Subgroup.center X := fun h1 ↦ hQ fun a ha b hb ↦
    (Subgroup.mem_center_iff.1 (h1 ha) b).symm
  have hQnil : Group.IsNilpotent Q := hQr.isNilpotent
  -- proper characteristic subgroups of `Q` are central in `X`
  have hchar : ∀ R : Subgroup Q, R.Characteristic → R ≠ ⊤ → R.map Q.subtype ≤ Subgroup.center X := by
    intro R hR hR1
    refine hQmin _ inferInstance (lt_of_le_of_ne (Subgroup.map_subtype_le _) fun h1 ↦ hR1 ?_)
    refine Subgroup.map_injective Q.subtype_injective ?_
    rw [h1, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  have hcomm : ∀ x y : Q, ⁅(x : X), (y : X)⁆ ∈ Subgroup.center X := by
    have h1 := hchar (commutator Q) inferInstance
      (Group.IsSolvable.commutator_lt_top_of_nontrivial Q).ne
    exact fun x y ↦ h1 ⟨⁅x, y⁆, Subgroup.commutator_mem_commutator trivial trivial, rfl⟩
  have hpow : ∀ x : Q, (x : X) ^ r ∈ Subgroup.center X := by
    have hfr : frattini Q ≠ ⊤ := by
      obtain ⟨M, hM, -⟩ :=
        (eq_top_or_exists_le_coatom (⊥ : Subgroup Q)).resolve_left bot_ne_top
      exact fun h1 ↦ hM.1 (top_le_iff.1 (h1 ▸ frattini_le_coatom hM))
    have h1 := hchar (frattini Q) inferInstance hfr
    refine fun x ↦ h1 ⟨x ^ r, ?_, rfl⟩
    exact (Subgroup.mem_iInf.2 fun M ↦ Subgroup.mem_iInf.2 fun hM ↦ pow_mem_of_isCoatom hQr hM x)
  have hcenQ : (Subgroup.center Q).map Q.subtype ≤ Subgroup.center X := by
    refine hchar _ inferInstance fun h1 ↦ hQ fun a ha b hb ↦ ?_
    have h2 : (⟨a, ha⟩ : Q) ∈ Subgroup.center Q := h1 ▸ Subgroup.mem_top _
    exact (congrArg Subtype.val (Subgroup.mem_center_iff.1 h2 ⟨b, hb⟩)).symm
  -- scalars of the centre
  have hsc : ∀ z : Subgroup.center X, ∃ c : Fbar p, σ z = c • 1 := fun z ↦
    h.schur _ fun g ↦ by rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.1 z.property g]
  choose l₀ hl₀ using hsc
  have hscinj : ∀ a b : Fbar p, a • (1 : Module.End (Fbar p) W) = b • 1 → a = b := fun a b hab ↦ by
    obtain ⟨x, hx⟩ := exists_ne (0 : W)
    exact smul_left_injective (Fbar p) hx (by simpa using LinearMap.congr_fun hab x)
  let L : Subgroup.center X →* Fbar p :=
    { toFun := l₀
      map_one' := hscinj _ _ (by rw [← hl₀]; simp)
      map_mul' := fun a b ↦ hscinj _ _ (by
        rw [← hl₀, Subgroup.coe_mul, map_mul, hl₀, hl₀, smul_mul_smul_comm, one_mul]) }
  let l : Subgroup.center X →* (Fbar p)ˣ := L.toHomUnits
  have hl : ∀ z : Subgroup.center X, σ z = (l z : Fbar p) • 1 := hl₀
  have hlinj : Function.Injective l := fun a b hab ↦
    Subtype.ext (h.faithful (by rw [hl, hl, hab]))
  -- the commutator pairing
  let c : Q → Q → Subgroup.center X := fun x y ↦ ⟨⁅(x : X), (y : X)⁆, hcomm x y⟩
  have hc : ∀ x y, ((c x y : Subgroup.center X) : X) = ⁅(x : X), (y : X)⁆ := fun _ _ ↦ rfl
  have hcen : ∀ (x y : Q) (g : X), g * ⁅(x : X), (y : X)⁆ = ⁅(x : X), (y : X)⁆ * g :=
    fun x y g ↦ Subgroup.mem_center_iff.1 (hcomm x y) g
  have hc1 : ∀ x x' y, c (x * x') y = c x y * c x' y := by
    intro x x' y
    refine Subtype.ext ?_
    rw [Subgroup.coe_mul, hc, hc, hc, Subgroup.coe_mul]
    calc ⁅(x : X) * x', (y : X)⁆ = x * ⁅(x' : X), (y : X)⁆ * (y * (x : X)⁻¹ * (y : X)⁻¹) := by
          simp only [commutatorElement_def]; group
      _ = ⁅(x' : X), (y : X)⁆ * ⁅(x : X), (y : X)⁆ := by
          rw [hcen]; simp only [commutatorElement_def]; group
      _ = _ := (hcen x y _)
  have hc2 : ∀ x y y', c x (y * y') = c x y * c x y' := by
    intro x y y'
    refine Subtype.ext ?_
    rw [Subgroup.coe_mul, hc, hc, hc, Subgroup.coe_mul]
    calc ⁅(x : X), (y : X) * y'⁆ = ⁅(x : X), (y : X)⁆ * (y * ⁅(x : X), (y' : X)⁆) * (y : X)⁻¹ := by
          simp only [commutatorElement_def]; group
      _ = _ := by rw [hcen]; group
  let Z : Subgroup Q := (Subgroup.center X).subgroupOf Q
  have hZ : ∀ z : Q, z ∈ Z ↔ (z : X) ∈ Subgroup.center X := fun z ↦ Subgroup.mem_subgroupOf
  have hZ1 : ∀ z ∈ Z, ∀ x, c z x = 1 ∧ c x z = 1 := by
    intro z hz x
    have h1 := Subgroup.mem_center_iff.1 ((hZ z).1 hz) x
    exact ⟨Subtype.ext (commutatorElement_eq_one_iff_mul_comm.2 h1.symm),
      Subtype.ext (commutatorElement_eq_one_iff_mul_comm.2 h1)⟩
  have hZn : Z.Normal := inferInstance
  let A := Q ⧸ Z
  have hAc : IsMulCommutative A := ⟨⟨by
    intro a b
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq, hZ]
    convert hcomm y⁻¹ x⁻¹ using 1
    simp [commutatorElement_def, mul_assoc]⟩⟩
  have hAr : ∀ a : A, a ^ r = 1 := by
    intro a
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, hZ, Subgroup.coe_pow]
    exact hpow x
  let γ₀ : Q →* Q →* (Fbar p)ˣ := MonoidHom.mk' (fun x ↦ MonoidHom.mk' (fun y ↦ l (c x y))
    fun y y' ↦ by rw [hc2, map_mul]) fun x x' ↦ by ext y; simp [hc1]
  let γ₁ : Q →* A →* (Fbar p)ˣ := MonoidHom.mk' (fun x ↦ QuotientGroup.lift Z (γ₀ x) fun z hz ↦ by
      change l (c x z) = 1
      rw [(hZ1 z hz x).2, map_one]) fun x x' ↦ by
    refine MonoidHom.ext fun a ↦ ?_
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective a
    exact congrArg (fun f : Q →* (Fbar p)ˣ ↦ f y) (map_mul γ₀ x x')
  let γ : A →* A →* (Fbar p)ˣ := QuotientGroup.lift Z γ₁ fun z hz ↦ by
    refine MonoidHom.ext fun a ↦ ?_
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective a
    change l (c z y) = 1
    rw [(hZ1 z hz y).1, map_one]
  have hγ : ∀ x y : Q, γ (QuotientGroup.mk x) (QuotientGroup.mk y) = l (c x y) := fun _ _ ↦ rfl
  have halt : ∀ a, γ a a = 1 := by
    intro a
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    rw [hγ, show c x x = 1 from Subtype.ext (commutatorElement_self _), map_one]
  have hnd : ∀ b, (∀ a, γ a b = 1) → b = 1 := by
    intro b hb
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    refine (QuotientGroup.eq_one_iff y).2 ((hZ y).2 (hcenQ ⟨y, ?_, rfl⟩))
    refine Subgroup.mem_center_iff.2 fun x ↦ Subtype.ext ?_
    have h1 : c x y = 1 := hlinj (by rw [map_one, ← hγ]; exact hb _)
    exact commutatorElement_eq_one_iff_mul_comm.1 (congrArg Subtype.val h1)
  have hAnt : Nontrivial A := by
    rw [QuotientGroup.nontrivial_iff]
    intro h0
    exact hQc fun x hx ↦ (hZ ⟨x, hx⟩).1 (h0 ▸ Subgroup.mem_top _)
  -- `|Q/Z| ≤ (dim W)²`
  have hA : Nat.card A ≤ finrank (Fbar p) W * finrank (Fbar p) W := by
    let x : A → Module.End (Fbar p) W := fun a ↦ σ (Quotient.out a : Q)
    have hx0 : ∀ a, x a ≠ 0 := by
      intro a h0
      have h1 : σ (Quotient.out a : Q) * σ ((Quotient.out a : Q) : X)⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel, map_one]
      rw [show σ (Quotient.out a : Q) = 0 from h0, zero_mul] at h1
      exact zero_ne_one h1
    have hli := linearIndependent_of_eigen (κ := Q)
      (fun k ↦ (LinearMap.mulLeft (Fbar p) (σ k)) ∘ₗ (LinearMap.mulRight (Fbar p) (σ (k : X)⁻¹)))
      (fun a k ↦ ((γ (QuotientGroup.mk k) a : (Fbar p)ˣ) : Fbar p)) x hx0 (fun a k ↦ by
        have h1 : γ (QuotientGroup.mk k) a = l (c k (Quotient.out a)) := by
          rw [← hγ]; congr 1; exact (Quotient.out_eq a).symm
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, h1, x]
        rw [← map_mul, ← map_mul, ← one_mul (σ (Quotient.out a : Q)), ← smul_mul_assoc, ← hl,
          ← map_mul, hc, commutatorElement_def]
        congr 1; group)
      (fun a b hab ↦ by
        rw [← mul_inv_eq_one]
        refine hnd _ fun u ↦ ?_
        obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective u
        rw [map_mul, map_inv, Units.ext (congrFun hab k), mul_inv_cancel])
    have := Fintype.ofFinite A
    have h2 := hli.fintype_card_le_finrank
    rwa [finrank_linearMap, ← Nat.card_eq_fintype_card] at h2
  -- the action of `X` on `Q/Z`
  let α₀ : X → MulAut A := fun g ↦ QuotientGroup.congr Z Z (MulAut.conjNormal g) (by
    ext y
    rw [Subgroup.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h1 := (Subgroup.center X).normal_of_characteristic.conj_mem _ ((hZ x).1 hx) g
      exact (hZ _).2 (by simpa using h1)
    · intro hy
      have h1 := (Subgroup.center X).normal_of_characteristic.conj_mem _ ((hZ y).1 hy) g⁻¹
      refine ⟨MulAut.conjNormal g⁻¹ y, (hZ _).2 (by simpa using h1), ?_⟩
      exact Subtype.ext (by simp [mul_assoc]))
  have hα₀ : ∀ g (x : Q), α₀ g (QuotientGroup.mk x) =
      QuotientGroup.mk (MulAut.conjNormal g x) := fun _ _ ↦ rfl
  let α : X →* MulAut A := MonoidHom.mk' α₀ fun g g' ↦ by
    refine MulEquiv.ext fun a ↦ ?_
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    change α₀ (g * g') _ = α₀ g (α₀ g' _)
    rw [hα₀, hα₀, hα₀, map_mul]; rfl
  have hαγ : ∀ g u v, γ (α g u) (α g v) = γ u v := by
    intro g u v
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective u
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective v
    change γ (α₀ g _) (α₀ g _) = _
    rw [hα₀, hα₀, hγ, hγ]
    congr 1
    refine Subtype.ext ?_
    rw [hc, hc]
    calc ⁅((MulAut.conjNormal g x : Q) : X), ((MulAut.conjNormal g y : Q) : X)⁆
        = g * ⁅(x : X), (y : X)⁆ * g⁻¹ := by
          simp only [commutatorElement_def, MulAut.conjNormal_apply]; group
      _ = _ := by rw [hcen, mul_inv_cancel_right]
  -- the action is not trivial
  have htriv : ¬ ∀ g, α g = 1 := by
    intro htriv
    refine hQc fun x hx ↦ Subgroup.mem_center_iff.2 fun g ↦ ?_
    have hgx : ∀ g : X, ⁅g, x⁆ ∈ Subgroup.center X := by
      intro g
      have h1 := congrArg (fun f : MulAut A ↦ f (QuotientGroup.mk ⟨x, hx⟩)) (htriv g⁻¹)
      replace h1 : (QuotientGroup.mk (MulAut.conjNormal g⁻¹ ⟨x, hx⟩) : A) =
        QuotientGroup.mk ⟨x, hx⟩ := h1
      rw [QuotientGroup.eq, hZ] at h1
      have h2 := (Subgroup.center X).normal_of_characteristic.conj_mem _ h1 (x * g)
      convert (Subgroup.center X).inv_mem ((Subgroup.center X).inv_mem h2) using 1
      simp only [commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_inv,
        MulAut.conjNormal_apply]
      group
    let f : X →* Subgroup.center X := MonoidHom.mk' (fun g ↦ ⟨⁅g, x⁆, hgx g⟩) fun a b ↦ by
      refine Subtype.ext ?_
      change ⁅a * b, x⁆ = ⁅a, x⁆ * ⁅b, x⁆
      calc ⁅a * b, x⁆ = a * ⁅b, x⁆ * (x * a⁻¹ * x⁻¹) := by
            simp only [commutatorElement_def]; group
        _ = ⁅b, x⁆ * ⁅a, x⁆ := by
            rw [Subgroup.mem_center_iff.1 (hgx b) a]; simp only [commutatorElement_def]; group
        _ = _ := Subgroup.mem_center_iff.1 (hgx a) _
    have h1 := perfect_trivial (h.perfect hT) f (fun a b ↦ Subtype.ext
      (Subgroup.mem_center_iff.1 (f b).property _)) g
    exact commutatorElement_eq_one_iff_mul_comm.1 (congrArg Subtype.val h1)
  -- the symplectic space over `F_r`
  obtain ⟨m, Θ, hAcard, hΘ⟩ := symplectic_of_pairing hrp hAr γ halt hnd α hαγ
  have hm1 : 1 ≤ m := by
    by_contra h0
    have : m = 0 := by omega
    have h1 : 1 < Nat.card A := Finite.one_lt_card
    rw [hAcard, this] at h1
    simp at h1
  have hrm : r ^ m ≤ D := by
    refine le_trans ?_ hD
    by_contra h1
    have h2 := Nat.mul_self_lt_mul_self (not_le.1 h1)
    rw [← pow_add, ← two_mul, ← hAcard] at h2
    omega
  -- the kernel of `Θ` dies in `T`
  have hker : Θ.ker ≤ φ.ker := by
    refine h.le_ker _ fun h1 ↦ htriv fun g ↦ ?_
    exact hΘ g (MonoidHom.mem_ker.1 (h1 ▸ Subgroup.mem_top g))
  let e := QuotientGroup.quotientKerEquivRange Θ
  let φ' : Θ.range →* T := (QuotientGroup.lift Θ.ker φ hker).comp e.symm.toMonoidHom
  have hφ' : Function.Surjective φ' := by
    intro t
    obtain ⟨g, rfl⟩ := h.surj t
    exact ⟨e (QuotientGroup.mk g), by simp [φ']⟩
  have hspfin : Finite (Matrix.symplecticGroup (Fin m) (ZMod r)) := Subtype.finite
  have hTdvd : Nat.card T ∣ Nat.card (Matrix.symplecticGroup (Fin m) (ZMod r)) :=
    (Subgroup.card_dvd_of_surjective hφ').trans (Subgroup.card_subgroup_dvd_card _)
  have hsp := card_symplectic (ZMod r) m
  rw [Nat.card_zmod] at hsp
  refine ⟨r, m, hr.out, hrp, hm1, hrm, ⟨Θ.range, φ', hφ'⟩, fun q hq hqT ↦ ?_, by omega,
    Nat.le_of_dvd Nat.card_pos hTdvd, ?_, ?_, ?_⟩
  · refine prime_dvd_sysCount hr.out.two_le (fun q _ h1 ↦ Nat.le_of_dvd hr.out.pos h1) hq ?_
    exact hsp ▸ hqT.trans hTdvd
  · rw [hsp]; exact sysCount_lt hr.out.two_le hm1
  · rw [pow_mul]; exact Nat.pow_le_pow_left hrm _
  · exact (Nat.pow_le_pow_left hr.out.two_le m).trans hrm

/-- The dichotomy for a cover. -/
theorem dichotomy {d D : ℕ} {σ : X →* Module.End (Fbar p) (Fin d → Fbar p)} (h : Cover φ σ)
    (hT : ∃ x y : T, x * y ≠ y * x) (hD : d ≤ D) :
    ((∃ d ≤ D, HasIrredProjRep p T d) ∧ (CentralExtRep p T D ∨ PermRep p T D)) ∨
      SymplecticCase p T D := by
  have hfr : finrank (Fbar p) (Fin d → Fbar p) ≤ D := by simpa using hD
  by_cases hN : φ.ker ≤ Subgroup.center X
  · left
    refine ⟨⟨d, hD, hasIrredProjRep_of hT φ h.surj σ h.irred (fun x hx ↦ ?_) fun x hx ↦ ?_⟩,
      .inl ⟨X, inferInstance, inferInstance, φ, d, σ, h.surj, hN, h.perfect hT, hD, h.faithful,
        h.irred⟩⟩
    · have h1 := hN (MonoidHom.mem_ker.2 hx)
      exact h.schur _ fun g ↦ by
        rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.1 h1 g]
    · rw [h.faithful (hx.trans (map_one σ).symm), map_one]
  obtain ⟨r, Q, hr, hQn, hQr, hQc, hQmin⟩ := h.exists_minimal_noncentral hN
  have := Fact.mk hr
  by_cases hQ : ∀ a ∈ Q, ∀ b ∈ Q, a * b = b * a
  · left
    have h1 := h.permRep_of_abelian hT Q hQ hQc hfr
    refine ⟨?_, .inr h1⟩
    obtain ⟨t, ht2, htD, -, d', ρ, hd', hirr, x, hx⟩ := h1
    have hinj : Function.Injective ρ := by
      rw [← MonoidHom.ker_eq_bot_iff]
      refine ((inferInstance : ρ.ker.Normal).eq_bot_or_eq_top).resolve_right fun h2 ↦ hx ?_
      exact MonoidHom.mem_ker.1 (h2 ▸ Subgroup.mem_top x)
    refine ⟨d', by omega, hasIrredProjRep_of hT (MonoidHom.id T) Function.surjective_id ρ hirr
      (fun x hx ↦ ⟨1, ?_⟩) fun x hx ↦ hinj (hx.trans (map_one ρ).symm)⟩
    rw [show x = 1 from hx, map_one, one_smul]
  · right
    refine h.symplecticCase_of_nonabelian hT (fun hrp ↦ hQc ?_) Q hQr hQ hQmin hfr
    subst hrp
    rw [h.no_normal_pGroup Q hQr]
    exact bot_le

end Cover

end Kourovka.Item4
