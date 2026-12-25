import KourovkaLean.Item2.LemmaVII2

/-!
# Lemma VII.2: steps 4 to 7 and the conclusion
-/

universe u

namespace Kourovka

open Module
open scoped commutatorElement IsMulCommutative

namespace MinPair

variable {T : Type u} [Group T] [IsSimpleGroup T] {d : ℕ} {G V : Type} [Group G] [Finite G]
  [AddCommGroup V] [Module F2bar V] [FiniteDimensional F2bar V] {φ : G →* T}
  {ρ : G →* Module.End F2bar V}

/-- The scalar by which a central element acts. -/
theorem exists_centralChar (h : MinPair d φ ρ) (hT : ∃ x y : T, x * y ≠ y * x) :
    ∃ l : Subgroup.center G →* F2barˣ, ∀ z : Subgroup.center G,
      ρ z = (l z : F2bar) • 1 := by
  have := h.nontrivial_V
  have h1 : ∀ z : Subgroup.center G, ∃ c : F2bar, ρ z = c • 1 := fun z ↦
    h.schur hT _ fun g ↦ by
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.1 z.property g]
  choose l hl using h1
  have hinj : ∀ a b : F2bar, a • (1 : Module.End F2bar V) = b • 1 → a = b := fun a b hab ↦ by
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    exact smul_left_injective F2bar hx (by simpa using LinearMap.congr_fun hab x)
  let L : Subgroup.center G →* F2bar :=
    { toFun := l
      map_one' := hinj _ _ (by rw [← hl]; simp)
      map_mul' := fun a b ↦ hinj _ _ (by
        rw [← hl, Subgroup.coe_mul, map_mul, hl, hl, smul_mul_smul_comm, one_mul]) }
  exact ⟨L.toHomUnits, hl⟩

/-- Steps 4 to 7: a normal subgroup `E` of `N₀` with `[E, E]` central in `G` is central. -/
theorem le_center_of_commutator (h : MinPair d φ ρ) (hT : ∃ x y : T, x * y ≠ y * x)
    (E : Subgroup G) [E.Normal] (hE : E ≤ φ.ker) (hEE : ⁅E, E⁆ ≤ Subgroup.center G) :
    E ≤ Subgroup.center G := by
  classical
  by_contra hEc
  obtain ⟨l, hl⟩ := h.exists_centralChar hT
  have := h.nontrivial_V
  have hcomm : ∀ x y : E, ⁅(x : G), (y : G)⁆ ∈ Subgroup.center G := fun x y ↦
    hEE (Subgroup.commutator_mem_commutator x.property y.property)
  have hlinj : Function.Injective l := by
    intro a b hab
    exact Subtype.ext (h.faithful (by rw [hl, hl, hab]))
  -- the commutator pairing on `E`
  let c : E → E → Subgroup.center G := fun x y ↦ ⟨⁅(x : G), (y : G)⁆, hcomm x y⟩
  have hc : ∀ x y, ((c x y : Subgroup.center G) : G) = ⁅(x : G), (y : G)⁆ := fun _ _ ↦ rfl
  have hcen : ∀ (x y : E) (g : G), g * ⁅(x : G), (y : G)⁆ = ⁅(x : G), (y : G)⁆ * g :=
    fun x y g ↦ Subgroup.mem_center_iff.1 (hcomm x y) g
  have hc1 : ∀ x x' y, c (x * x') y = c x y * c x' y := by
    intro x x' y
    refine Subtype.ext ?_
    rw [Subgroup.coe_mul, hc, hc, hc, Subgroup.coe_mul]
    calc ⁅(x : G) * x', (y : G)⁆ = x * ⁅(x' : G), (y : G)⁆ * (y * (x : G)⁻¹ * (y : G)⁻¹) := by
          simp only [commutatorElement_def]; group
      _ = ⁅(x' : G), (y : G)⁆ * ⁅(x : G), (y : G)⁆ := by
          rw [hcen]; simp only [commutatorElement_def]; group
      _ = _ := (hcen x y _)
  have hc2 : ∀ x y y', c x (y * y') = c x y * c x y' := by
    intro x y y'
    refine Subtype.ext ?_
    rw [Subgroup.coe_mul, hc, hc, hc, Subgroup.coe_mul]
    calc ⁅(x : G), (y : G) * y'⁆ = ⁅(x : G), (y : G)⁆ * (y * ⁅(x : G), (y' : G)⁆) * (y : G)⁻¹ := by
          simp only [commutatorElement_def]; group
      _ = _ := by rw [hcen]; group
  let Z : Subgroup E := (Subgroup.center G).subgroupOf E
  have hZ : ∀ z : E, z ∈ Z ↔ (z : G) ∈ Subgroup.center G := fun z ↦ Subgroup.mem_subgroupOf
  have hZ1 : ∀ z ∈ Z, ∀ x, c z x = 1 ∧ c x z = 1 := by
    intro z hz x
    have h1 := Subgroup.mem_center_iff.1 ((hZ z).1 hz) x
    exact ⟨Subtype.ext (commutatorElement_eq_one_iff_mul_comm.2 h1.symm),
      Subtype.ext (commutatorElement_eq_one_iff_mul_comm.2 h1)⟩
  have hZn : Z.Normal := inferInstance
  let A := E ⧸ Z
  have hAc : IsMulCommutative A := ⟨⟨by
    intro a b
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq, hZ]
    convert hcomm y⁻¹ x⁻¹ using 1
    simp [commutatorElement_def, mul_assoc]⟩⟩
  let γ₀ : E →* E →* F2barˣ := MonoidHom.mk' (fun x ↦ MonoidHom.mk' (fun y ↦ l (c x y))
    fun y y' ↦ by rw [hc2, map_mul]) fun x x' ↦ by ext y; simp [hc1]
  have hγ₀ : ∀ x y, γ₀ x y = l (c x y) := fun _ _ ↦ rfl
  let γ₁ : E →* A →* F2barˣ := MonoidHom.mk' (fun x ↦ QuotientGroup.lift Z (γ₀ x) fun z hz ↦ by
      change l (c x z) = 1
      rw [(hZ1 z hz x).2, map_one]) fun x x' ↦ by
    refine MonoidHom.ext fun a ↦ ?_
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective a
    exact congrArg (fun f : E →* F2barˣ ↦ f y) (map_mul γ₀ x x')
  let γ : A →* A →* F2barˣ := QuotientGroup.lift Z γ₁ fun z hz ↦ by
    refine MonoidHom.ext fun a ↦ ?_
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective a
    change l (c z y) = 1
    rw [(hZ1 z hz y).1, map_one]
  have hγ : ∀ x y : E, γ (QuotientGroup.mk x) (QuotientGroup.mk y) = l (c x y) := fun _ _ ↦ rfl
  have halt : ∀ a, γ a a = 1 := by
    intro a
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    rw [hγ, show c x x = 1 from Subtype.ext (commutatorElement_self _), map_one]
  -- step 3 gives nondegeneracy
  have hZE : ∀ y : E, (∀ x : E, c x y = 1) → y ∈ Z := by
    have hn : ((Subgroup.center E).map E.subtype).Normal := inferInstance
    have h1 : (Subgroup.center E).map E.subtype ≤ Subgroup.center G := by
      refine h.abelian_normal_le_center hT _ ?_
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, _, rfl⟩
      exact (congrArg Subtype.val (Subgroup.mem_center_iff.1 ha b)).symm
    intro y hy
    refine (hZ y).2 (h1 ⟨y, Subgroup.mem_center_iff.2 fun x ↦ Subtype.ext ?_, rfl⟩)
    exact commutatorElement_eq_one_iff_mul_comm.1 (congrArg Subtype.val (hy x))
  have hnd : ∀ b, (∀ a, γ a b = 1) → b = 1 := by
    intro b hb
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    refine (QuotientGroup.eq_one_iff y).2 (hZE y fun x ↦ hlinj ?_)
    rw [map_one, ← hγ]
    exact hb _
  have hodd : Odd (Nat.card A) := by
    refine Odd.of_dvd_nat (h.odd_ker hT) ?_
    exact (Subgroup.card_quotient_dvd_card Z).trans (Subgroup.card_dvd_of_le hE)
  have hAn : Nontrivial A := by
    rw [QuotientGroup.nontrivial_iff]
    intro h0
    exact hEc fun x hx ↦ (hZ ⟨x, hx⟩).1 (h0 ▸ Subgroup.mem_top _)
  -- step 4: `|E/Z| ≤ d²`
  have hA : Nat.card A ≤ d * d := by
    let x : A → Module.End F2bar V := fun a ↦ ρ (Quotient.out a : E)
    have hx0 : ∀ a, x a ≠ 0 := by
      intro a h0
      have h1 : ρ (Quotient.out a : E) * ρ ((Quotient.out a : E) : G)⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel, map_one]
      rw [show ρ (Quotient.out a : E) = 0 from h0, zero_mul] at h1
      exact zero_ne_one h1
    have hli := linearIndependent_of_eigen (κ := E)
      (fun k ↦ (LinearMap.mulLeft F2bar (ρ k)) ∘ₗ (LinearMap.mulRight F2bar (ρ (k : G)⁻¹)))
      (fun a k ↦ ((γ (QuotientGroup.mk k) a : F2barˣ) : F2bar)) x hx0 (fun a k ↦ by
        have h1 : γ (QuotientGroup.mk k) a = l (c k (Quotient.out a)) := by
          rw [← hγ]; congr 1; exact (Quotient.out_eq a).symm
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, h1, x]
        rw [← map_mul, ← map_mul, ← one_mul (ρ (Quotient.out a : E)), ← smul_mul_assoc, ← hl,
          ← map_mul, hc, commutatorElement_def]
        congr 1; group)
      (fun a b hab ↦ by
        rw [← mul_inv_eq_one]
        refine hnd _ fun u ↦ ?_
        obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective u
        rw [map_mul, map_inv, Units.ext (congrFun hab k), mul_inv_cancel])
    have := Fintype.ofFinite A
    have h2 := hli.fintype_card_le_finrank
    rwa [finrank_linearMap, h.dim, ← Nat.card_eq_fintype_card] at h2
  -- step 5: the action of `G` on `E/Z`
  let α₀ : G → MulAut A := fun g ↦ QuotientGroup.congr Z Z (MulAut.conjNormal g) (by
    ext y
    rw [Subgroup.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h1 := (Subgroup.center G).normal_of_characteristic.conj_mem _ ((hZ x).1 hx) g
      exact (hZ _).2 (by simpa using h1)
    · intro hy
      have h1 := (Subgroup.center G).normal_of_characteristic.conj_mem _ ((hZ y).1 hy) g⁻¹
      refine ⟨MulAut.conjNormal g⁻¹ y, (hZ _).2 (by simpa using h1), ?_⟩
      exact Subtype.ext (by simp [mul_assoc]))
  have hα₀ : ∀ g (x : E), α₀ g (QuotientGroup.mk x) =
      QuotientGroup.mk (MulAut.conjNormal g x) := fun _ _ ↦ rfl
  let α : G →* MulAut A := MonoidHom.mk' α₀ fun g g' ↦ by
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
    calc ⁅((MulAut.conjNormal g x : E) : G), ((MulAut.conjNormal g y : E) : G)⁆
        = g * ⁅(x : G), (y : G)⁆ * g⁻¹ := by
          simp only [commutatorElement_def, MulAut.conjNormal_apply]; group
      _ = _ := by rw [hcen, mul_inv_cancel_right]
  -- steps 6 and 7
  obtain ⟨X, X₀, 𝒢, h𝒢, hX, hX0, hX1, hsurj, hinv, hker⟩ :=
    exists_weil_group (F := F2bar) halt hodd hnd α hαγ
  have hXd : finrank F2bar X ≤ d := by
    by_contra h1
    have := Nat.mul_self_lt_mul_self (not_le.1 h1)
    omega
  let Φ : 𝒢 →* T := φ.comp ((MonoidHom.fst _ _).comp 𝒢.subtype)
  have hΦ : Function.Surjective Φ := by
    intro t
    obtain ⟨g, rfl⟩ := h.surj t
    obtain ⟨p, hp, rfl⟩ := hsurj g
    exact ⟨⟨p, hp⟩, rfl⟩
  let σ : 𝒢 →* Module.End F2bar X :=
    { toFun := fun p ↦ (p.val.2 : Module.End F2bar X)
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hσ : ∀ p : 𝒢, ∀ x ∈ X₀, σ p x ∈ X₀ := fun p ↦ hinv p p.property
  have hlt : finrank F2bar X₀ < d := (Submodule.finrank_lt hX1).trans_le hXd
  have hlt' : finrank F2bar (X ⧸ X₀) < d := by
    have h2 := X₀.finrank_quotient_add_finrank
    have h3 : 0 < finrank F2bar X₀ := Submodule.one_le_finrank_iff.2 hX0
    omega
  let K₁ := (subRep σ X₀ hσ).ker
  let K₂ := (quotRep σ X₀ hσ).ker
  have hK₁ : K₁.map Φ = ⊤ := map_ker_eq_top_of_finrank_lt h.least Φ hΦ _ hlt
  have hK₂ : K₂.map Φ = ⊤ := map_ker_eq_top_of_finrank_lt h.least Φ hΦ _ hlt'
  have hK : (K₁ ⊓ K₂).map Φ = ⊤ := by
    rw [eq_top_iff, ← commutator_eq_top_of_simple hT]
    nth_rewrite 1 [← hK₁]
    rw [← hK₂, ← Subgroup.map_commutator]
    exact Subgroup.map_mono (Subgroup.commutator_le_inf _ _)
  -- the commutator subgroup `D` of `K₁ ⊓ K₂` acts trivially on `X` and maps onto `T`
  let D : Subgroup 𝒢 := ⁅K₁ ⊓ K₂, K₁ ⊓ K₂⁆
  have hD : D.map Φ = ⊤ := by
    rw [Subgroup.map_commutator, hK, commutator_eq_top_of_simple hT]
  have hDσ : D ≤ σ.ker := by
    rw [Subgroup.commutator_le]
    intro a ha b hb
    have h1 := commute_of_mem_ker σ X₀ hσ ha.1 ha.2 hb.1 hb.2
    rw [MonoidHom.mem_ker]
    calc σ ⁅a, b⁆ = σ a * σ b * σ (a⁻¹ * b⁻¹) := by
          rw [← map_mul, ← map_mul, commutatorElement_def]; congr 1; group
      _ = 1 := by
          rw [h1, ← map_mul, ← map_mul, show b * a * (a⁻¹ * b⁻¹) = 1 by group, map_one]
  have htriv : ∀ g, α g = 1 := by
    have h1 : D.map ((MonoidHom.fst _ _).comp 𝒢.subtype) = ⊤ := by
      refine h.min _ ?_
      rw [Subgroup.map_map]
      exact hD
    intro g
    obtain ⟨p, hp, rfl⟩ : g ∈ D.map ((MonoidHom.fst _ _).comp 𝒢.subtype) :=
      h1 ▸ Subgroup.mem_top g
    refine hker p.val p.property (LinearEquiv.toLinearMap_injective ?_)
    exact MonoidHom.mem_ker.1 (hDσ hp)
  -- step 5, end: `g ↦ [g, x]` is a homomorphism into the centre, hence trivial
  refine hEc fun x hx ↦ Subgroup.mem_center_iff.2 fun g ↦ ?_
  have hgx : ∀ g : G, ⁅g, x⁆ ∈ Subgroup.center G := by
    intro g
    have h1 := congrArg (fun f : MulAut A ↦ f (QuotientGroup.mk ⟨x, hx⟩)) (htriv g⁻¹)
    replace h1 : (QuotientGroup.mk (MulAut.conjNormal g⁻¹ ⟨x, hx⟩) : A) =
      QuotientGroup.mk ⟨x, hx⟩ := h1
    rw [QuotientGroup.eq, hZ] at h1
    have h2 := (Subgroup.center G).normal_of_characteristic.conj_mem _ h1 (x * g)
    convert (Subgroup.center G).inv_mem ((Subgroup.center G).inv_mem h2) using 1
    simp only [commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_inv, MulAut.conjNormal_apply]
    group
  let f : G →* Subgroup.center G := MonoidHom.mk' (fun g ↦ ⟨⁅g, x⁆, hgx g⟩) fun a b ↦ by
    refine Subtype.ext ?_
    change ⁅a * b, x⁆ = ⁅a, x⁆ * ⁅b, x⁆
    calc ⁅a * b, x⁆ = a * ⁅b, x⁆ * (x * a⁻¹ * x⁻¹) := by
          simp only [commutatorElement_def]; group
      _ = ⁅b, x⁆ * ⁅a, x⁆ := by
          rw [Subgroup.mem_center_iff.1 (hgx b) a]; simp only [commutatorElement_def]; group
      _ = _ := Subgroup.mem_center_iff.1 (hgx a) _
  have h1 := h.trivial_of_commute hT f (fun a b ↦ Subtype.ext
    (Subgroup.mem_center_iff.1 (f b).property _)) g
  exact commutatorElement_eq_one_iff_mul_comm.1 (congrArg Subtype.val h1)

/-- `N₀` is central. -/
theorem ker_le_center (h : MinPair d φ ρ) (hT : ∃ x y : T, x * y ≠ y * x) :
    φ.ker ≤ Subgroup.center G := by
  suffices ∀ (n : ℕ) (E : Subgroup G), Nat.card E = n → E.Normal → E ≤ φ.ker →
      E ≤ Subgroup.center G from this _ φ.ker rfl inferInstance le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro E hn _ hE
  by_cases h0 : E = ⊥
  · rw [h0]; exact bot_le
  have := h.nilpotent_ker
  have hEn : Group.IsNilpotent E :=
    Group.nilpotent_of_mulEquiv (Subgroup.subgroupOfEquivOfLe hE)
  have : Nontrivial E := (Subgroup.nontrivial_iff_ne_bot E).2 h0
  have hlt : ⁅E, E⁆ < E := by
    have h1 := Group.IsSolvable.commutator_lt_top_of_nontrivial E
    rw [← Subgroup.map_subtype_commutator]
    refine lt_of_le_of_ne (Subgroup.map_subtype_le _) fun h2 ↦ h1.ne ?_
    refine Subgroup.map_injective E.subtype_injective ?_
    rw [h2, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  refine h.le_center_of_commutator hT E hE
    (ih _ ?_ _ rfl inferInstance (hlt.le.trans hE))
  rw [← hn]
  exact Set.Finite.card_lt_card (Set.toFinite _) hlt

end MinPair

/-- **Vol. II, Part VII, Lemma VII.2.** -/
theorem volII_lemmaVII2 : VolII_LemmaVII2.{u} := by
  classical
  intro T _ _ _ hT d hd
  -- choose `H` of least order
  have hex : ∃ n, ∃ H : Subgroup (GL (Fin d) F2bar), Finite H ∧ Nat.card H = n ∧
      ∃ φ : H →* T, Function.Surjective φ := by
    obtain ⟨H, hH, φ, hφ⟩ := hd.1
    exact ⟨_, H, hH, rfl, φ, hφ⟩
  obtain ⟨H, hH, hn, φ, hφ⟩ := Nat.find_spec hex
  let ρ : H →* Module.End F2bar (Fin d → F2bar) :=
    ((Matrix.toLinAlgEquiv' (R := F2bar) (n := Fin d)).toMulEquiv.toMonoidHom.comp
      (Units.coeHom _)).comp H.subtype
  have hρ : ∀ g : H, ρ g = Matrix.toLinAlgEquiv' (g.val.val : Matrix (Fin d) (Fin d) F2bar) :=
    fun _ ↦ rfl
  have h : MinPair d φ ρ :=
    { least := hd
      surj := hφ
      dim := by simp
      faithful := fun a b hab ↦ Subtype.ext (Units.ext (Matrix.toLinAlgEquiv'.injective hab))
      min := by
        intro X hX
        have h1 : Nat.card (X.map H.subtype) = Nat.card X :=
          Subgroup.card_map_of_injective H.subtype_injective
        have h2 : Nat.find hex ≤ Nat.card X := by
          refine Nat.find_min' hex ⟨X.map H.subtype, Nat.finite_of_card_ne_zero
            (h1 ▸ Nat.card_pos.ne'), h1,
            (φ.comp X.subtype).comp
              (X.equivMapOfInjective _ H.subtype_injective).symm.toMonoidHom, ?_⟩
          intro t
          obtain ⟨x, hx, rfl⟩ : t ∈ X.map φ := hX ▸ Subgroup.mem_top t
          exact ⟨X.equivMapOfInjective _ H.subtype_injective ⟨x, hx⟩, by simp⟩
        exact Subgroup.eq_top_of_le_card _ (hn ▸ h2) }
  have hc := h.ker_le_center hT
  let θ : H →* Matrix.ProjGenLinGroup (Fin d) F2bar := Matrix.ProjGenLinGroup.mk.comp H.subtype
  have hθ : ∀ g : H, θ g = 1 ↔ (g : GL (Fin d) F2bar) ∈ Subgroup.center (GL (Fin d) F2bar) :=
    fun g ↦ Matrix.ProjGenLinGroup.mk_eq_one
  have h1 : φ.ker ≤ θ.ker := by
    intro g hg
    obtain ⟨c, hc'⟩ := h.schur hT (ρ g) fun x ↦ by
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.1 (hc hg) x]
    rw [MonoidHom.mem_ker, hθ, Subgroup.mem_center_iff]
    have h2 : (g.val.val : Matrix (Fin d) (Fin d) F2bar) = c • 1 := by
      apply Matrix.toLinAlgEquiv'.injective
      rw [← hρ, hc', map_smul, map_one]
    intro x
    refine Units.ext ?_
    rw [Units.val_mul, Units.val_mul, h2]
    simp
  have h2 : θ.ker ≤ φ.ker := by
    intro g hg
    rw [MonoidHom.mem_ker, hθ, Subgroup.mem_center_iff] at hg
    refine h.le_ker (Subgroup.center H) (fun h3 ↦ ?_)
      (Subgroup.mem_center_iff.2 fun x ↦ Subtype.ext (hg x))
    obtain ⟨x, y, hxy⟩ := hT
    obtain ⟨x, rfl⟩ := hφ x
    obtain ⟨y, rfl⟩ := hφ y
    refine hxy ?_
    have h4 : y ∈ Subgroup.center H := h3 ▸ Subgroup.mem_top y
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.1 h4 x]
  let e := QuotientGroup.quotientKerEquivOfSurjective φ hφ
  refine ⟨(QuotientGroup.lift φ.ker θ h1).comp e.symm.toMonoidHom, ?_⟩
  have hinj : Function.Injective (QuotientGroup.lift φ.ker θ h1) := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro a ha
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
    exact (QuotientGroup.eq_one_iff g).2 (h2 ha)
  exact fun a b hab ↦ e.symm.injective (hinj hab)

end Kourovka
