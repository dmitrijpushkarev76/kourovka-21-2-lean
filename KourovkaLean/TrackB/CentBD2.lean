import KourovkaLean.TrackB.CentBD

/-!
# Vol. II, Part III: `III_centralizers_BD`, `III_count_BD`
-/

namespace Kourovka.Blueprint

open Allowed Subgroup TauCeti Quad Module

/-- The dimension of `[V,x]` is a nonzero multiple of `e*`. -/
theorem lcm_dvd_dim {F : Type} [Field F] [Finite F] {V : Type} [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {ω : V →ₗ[F] V →ₗ[F] F} (halt : ∀ v, ω v v = 0)
    (hnd : ∀ v, (∀ u, ω u v = 0) → v = 0) {T : V ≃ₗ[F] V} (hω : ∀ x y, ω (T x) (T y) = ω x y)
    {u : ℕ} (hu : u.Prime) (huF : (u : F) ≠ 0) (hT : T ^ u = 1) (hT1 : T ≠ 1) :
    Nat.lcm 2 (orderOf (Nat.card F : ZMod u)) ∣ finrank F (comS T) ∧ 0 < finrank F (comS T) := by
  have hc := isCompl_fix_com huF hT
  refine ⟨Nat.lcm_dvd ?_ (ord_dvd_finrank hu huF hT hc), ?_⟩
  · obtain ⟨m, hm, -⟩ := card_sys _ (comS T) (restr ω (comS T)) (fun v ↦ halt _)
      (nd_parts halt hnd hω hc).1 rfl
    exact ⟨m, hm⟩
  · rw [Nat.pos_iff_ne_zero]
    intro h
    have h1 : comS T = ⊥ := Submodule.finrank_eq_zero.1 h
    refine hT1 (LinearEquiv.ext fun v ↦ ?_)
    have h2 : T v - v ∈ comS T := mem_comS.2 ⟨v, rfl⟩
    rw [h1, Submodule.mem_bot, sub_eq_zero] at h2
    exact h2

theorem dim_com {F : Type} [Field F] [Finite F] {V : Type} [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {ω : V →ₗ[F] V →ₗ[F] F} (halt : ∀ v, ω v v = 0)
    (hnd : ∀ v, (∀ u, ω u v = 0) → v = 0) {T : V ≃ₗ[F] V} (hω : ∀ x y, ω (T x) (T y) = ω x y)
    {u : ℕ} (hu : u.Prime) (huF : (u : F) ≠ 0) (hT : T ^ u = 1) (hT1 : T ≠ 1) {n : ℕ}
    (hn : finrank F V = 2 * n) (h : n < Nat.lcm 2 (orderOf (Nat.card F : ZMod u))) :
    finrank F (comS T) = Nat.lcm 2 (orderOf (Nat.card F : ZMod u)) := by
  obtain ⟨⟨m, hm⟩, h2⟩ := lcm_dvd_dim halt hnd hω hu huF hT hT1
  have h3 : finrank F (comS T) ≤ 2 * n := hn ▸ Submodule.finrank_le _
  rw [hm] at h2 h3
  have h4 : m < 2 := by
    by_contra h5
    have := Nat.mul_le_mul_left (Nat.lcm 2 (orderOf (Nat.card F : ZMod u))) (show 2 ≤ m by omega)
    omega
  have h5 : m ≠ 0 := by rintro rfl; simp at h2
  obtain rfl : m = 1 := by omega
  rw [hm, mul_one]

theorem lieOrder_D {n : ℕ} {q : PrimePower} (hq : q.p = 2) (hn : 1 ≤ n) :
    lieOrder (.D n q) = omegaOrder True q.card n ∧
      lieOrder (.twistedD n q) = omegaOrder False q.card n := by
  have hc : 2 ∣ q.card := by rw [card_eq_two_pow hq]; exact dvd_pow_self 2 q.exponent_pos.ne'
  have h1 : 2 ∣ q.card ^ n := hc.trans (dvd_pow_self _ (by omega))
  have hpos : 1 ≤ q.card ^ n := Nat.one_le_pow _ _ (by have := card_two_le q; omega)
  have g : ∀ m, ¬ 2 ∣ m → Nat.gcd 4 m = 1 := fun m hm ↦ by
    have : Nat.Coprime (2 ^ 2) m :=
      Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hm)
    exact this
  constructor
  · simp only [lieOrder, inndiagOrder, diagNumber]
    rw [g _ (by omega), Nat.div_one, omegaOrder, if_neg (by omega), if_pos trivial]
  · simp only [lieOrder, inndiagOrder, diagNumber]
    rw [g _ (by omega), Nat.div_one, omegaOrder, if_neg (by omega), if_neg not_false]

theorem lieOrder_B {n : ℕ} {q : PrimePower} (hq : q.p = 2) :
    lieOrder (.B n q) = spOrder q.card n := by
  have hc : 2 ∣ q.card := by rw [card_eq_two_pow hq]; exact dvd_pow_self 2 q.exponent_pos.ne'
  have := card_two_le q
  have h : Nat.gcd 2 (q.card - 1) = 1 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)
  simp only [lieOrder, inndiagOrder, diagNumber]
  rw [h, Nat.div_one, spOrder]

/-- The order determines the type. -/
theorem omega_type {q n : ℕ} (hq : 2 ≤ q) (hn : 2 ≤ n) {P P' : Prop} [Decidable P] [Decidable P']
    (h : omegaOrder P q n ∣ omegaOrder P' q n) : P ↔ P' := by
  have h4 : 4 ≤ q ^ n := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ q ^ 2 := Nat.pow_le_pow_left hq 2
      _ ≤ q ^ n := Nat.pow_le_pow_right (by omega) hn
  have hpos : 0 < ∏ i ∈ Finset.Icc 1 (n - 1), (q ^ (2 * i) - 1) := by
    refine Finset.prod_pos fun i hi ↦ ?_
    have : 1 < q ^ (2 * i) := Nat.one_lt_pow (by have := (Finset.mem_Icc.1 hi).1; omega) (by omega)
    omega
  simp only [omegaOrder, if_neg (show n ≠ 0 by omega)] at h
  have h1 := Nat.dvd_of_mul_dvd_mul_left (pow_pos (by omega) _) (Nat.dvd_of_mul_dvd_mul_right hpos h)
  by_cases hP : P <;> by_cases hP' : P' <;> simp only [hP, hP', if_true, if_false] at h1 ⊢
  · have h2 : q ^ n - 1 ∣ 2 := by
      have := Nat.dvd_sub h1 dvd_rfl
      rwa [show q ^ n + 1 - (q ^ n - 1) = 2 by omega] at this
    have := Nat.le_of_dvd two_pos h2
    omega
  · have := Nat.le_of_dvd (by omega) h1
    omega

/-- The natural module of `Ω^±_{2n}(q)`, `q` even, with everything that is used about it. -/
theorem orth_setup (hO : Ext_Orders) (hS : Ext_Simple) (d : ValidLieTypeIndex) (n : ℕ)
    (q : PrimePower) (hd : d.val = .D n q ∨ d.val = .twistedD n q) (hq : q.p = 2) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F) (_ : CharP F 2) (Q : QuadraticForm F (Fin (2 * n) → F))
      (ρ : d.Group →* ((Fin (2 * n) → F) ≃ₗ[F] (Fin (2 * n) → F))) (ψ : AddChar F ℤ) (c : F) (δ : ℤ),
      Nat.card F = q.card ∧ (∀ x, (∀ y, QuadraticMap.polar Q x y = 0) → x = 0) ∧
      Function.Injective ρ ∧ (∀ s x, Q (ρ s x) = Q x) ∧
      (∀ s v, Q v = 1 → ¬ ∀ x, ρ s x = x + QuadraticMap.polar Q x v • v) ∧ ψ c ≠ 1 ∧
      gs ψ Q = δ * (Nat.card F : ℤ) ^ n ∧ (δ = 1 ∨ δ = -1) ∧ (δ = 1 ↔ d.val = .D n q) := by
  obtain ⟨F, i1, i2, Q, hF, hnd, -, ρ, hρ, hQ⟩ := iii_Link_D d n q hd hq
  haveI : CharP F 2 := charP_of_card (k := q.exponent) Nat.prime_two (by rw [hF, card_eq_two_pow hq])
  have hsimp := nonabSimple_lie hO hS d
  haveI := hsimp.1
  haveI := hsimp.2.1
  have hT := fun s v hv ↦ no_transvection Q hnd hsimp.2.2 ρ hQ s v hv
  obtain ⟨ψ, c, hc⟩ := exists_psi (F := F)
  have hdim : finrank F (Fin (2 * n) → F) = 2 * n := Module.finrank_fin_fun F
  obtain ⟨δ, hδ, hgs⟩ := exists_sign Q hnd hc hdim
  refine ⟨F, i1, i2, inferInstance, Q, ρ, ψ, c, δ, hF, hnd, hρ, hQ, hT, hc, hgs, hδ, ?_⟩
  have h1 := card_dvd_omega Q hnd hc hdim hδ hgs ρ hρ hQ hT
  rw [hO d, hF] at h1
  have hv := d.2.1
  rw [LieTypeIndex.inStandardRange_iff] at hv
  rcases hd with hd | hd
  · rw [hd] at hv h1
    rw [(lieOrder_D hq (by omega)).1] at h1
    exact ⟨fun _ ↦ hd, fun _ ↦ (omega_type (card_two_le q) (by omega) h1).1 trivial⟩
  · rw [hd] at hv h1
    rw [(lieOrder_D hq (by omega)).2] at h1
    refine ⟨fun h ↦ ((omega_type (card_two_le q) (by omega) h1).2 h).elim, fun h ↦ ?_⟩
    rw [hd] at h; cases h

theorem omegaOrder_congr {P P' : Prop} [Decidable P] [Decidable P'] (h : P ↔ P') (q m : ℕ) :
    omegaOrder P q m = omegaOrder P' q m := by
  unfold omegaOrder; simp only [h]

theorem unit_of_ord' {F : Type} [Field F] [CharP F 2] {q : PrimePower} (hq : q.p = 2) {u : ℕ}
    (hu : u.Prime) (h : orderOf (q.card : ZMod u) ≠ 0) : (u : F) ≠ 0 :=
  unit_of_ord (p := 2) (m := orderOf (q.card : ZMod u)) (Q := (q.card : ℤ)) Nat.prime_two hu
    (by exact_mod_cast (show 2 ∣ q.card by
      rw [card_eq_two_pow hq]; exact dvd_pow_self 2 q.exponent_pos.ne')) (by simp) h

theorem centralizer_commute {G : Type*} [Group G] (x : G) (g : centralizer {x}) :
    Commute (⟨x, mem_centralizer_singleton_iff.2 rfl⟩ : centralizer {x}) g :=
  Subtype.ext (mem_centralizer_singleton_iff.1 g.2).symm.eq

theorem iii_centralizers_BD : III_centralizers_BD := by
  rintro hO hS d n ⟨q, hq, hd⟩ u x hu hx hn -
  haveI := finite_lie hO d
  have hfo : d.val.fieldOrder = q.card := by rcases hd with ⟨h, -⟩ | h | h <;> rw [h] <;> simp
  rw [hfo] at hn ⊢
  have he0 : orderOf (q.card : ZMod u) ≠ 0 := by
    intro h; rw [h] at hn; simp at hn
  have hx1 : x ≠ 1 := by rintro rfl; rw [orderOf_one] at hx; exact hu.one_lt.ne hx
  have hxu : x ^ u = 1 := hx ▸ pow_orderOf_eq_one x
  rcases hd with ⟨hd, hn3⟩ | hd
  · obtain ⟨F, i1, i2, hF, j, hj⟩ := iii_Link_B d n q hd hq
    haveI : CharP F 2 := charP_of_card (k := q.exponent) Nat.prime_two (by rw [hF, card_eq_two_pow hq])
    have huF := unit_of_ord' (F := F) hq hu he0
    let ω := stdForm F n
    -- transpose, to get an action on columns
    let ρ : d.Group →* ((Fin n ⊕ Fin n → F) ≃ₗ[F] (Fin n ⊕ Fin n → F)) :=
      (LinearMap.GeneralLinearGroup.generalLinearEquiv F _).toMonoidHom.comp
        (((Matrix.toLinAlgEquiv' (R := F) (n := Fin n ⊕ Fin n)).toRingEquiv.toMonoidHom.comp
          (Matrix.symplecticGroup (Fin n) F).subtype).comp j).toHomUnits
    have hρv : ∀ g v, ρ g v = (j g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F).mulVec v :=
      fun g v ↦ rfl
    have hρ : Function.Injective ρ := by
      intro g g' h
      refine hj (Subtype.ext (Matrix.toLin'.injective (LinearMap.ext fun v ↦ ?_)))
      have := LinearEquiv.congr_fun h v
      rwa [hρv, hρv] at this
    have hω : ∀ g x y, ω (ρ g x) (ρ g y) = ω x y := by
      intro g x y
      have h1 := SymplecticGroup.mem_iff'.1 (j g).2
      rw [stdForm_apply, stdForm_apply, hρv, hρv, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec,
        ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, h1]
    have hdim : finrank F (Fin n ⊕ Fin n → F) = 2 * n := by simp; ring
    have hT : ρ x ^ u = 1 := by rw [← map_pow, hxu, map_one]
    have hdc := dim_com std_alt std_nondeg (hω x) hu huF hT
      (fun h ↦ hx1 (hρ (h.trans (map_one ρ).symm))) hdim (by rw [hF]; exact hn)
    have hle := Submodule.finrank_le (comS (ρ x))
    rw [hdc, hdim] at hle
    obtain ⟨l, hl⟩ : 2 ∣ Nat.lcm 2 (orderOf (Nat.card F : ZMod u)) := Nat.dvd_lcm_left _ _
    have := cent_symp std_alt std_nondeg (ρ.comp (centralizer {x}).subtype)
      (hρ.comp Subtype.val_injective) (fun g ↦ hω g) ⟨x, mem_centralizer_singleton_iff.2 rfl⟩
      (centralizer_commute x) hu huF (Subtype.ext hxu) rfl (by rw [hF]; exact he0) hdc
      (k := n - l) (by rw [hdim, hl]; omega)
    rw [hd]
    simp only [centOrder]
    rw [hF] at this hl
    rwa [hl, Nat.mul_div_cancel_left _ two_pos, ← sysCount_eq]
  · obtain ⟨F, i1, i2, i3, Q, ρ, ψ, c, δ, hF, hnd, hρ, hQ, hT, hc, hgs, hδ, hiff⟩ :=
      orth_setup hO hS d n q hd hq
    have huF := unit_of_ord' (F := F) hq hu he0
    have hinv : ∀ g a b, pf Q (ρ g a) (ρ g b) = pf Q a b := fun s x y ↦ by
      simp only [pf_apply, QuadraticMap.polar, ← map_add, hQ]
    have hTT : ρ x ^ u = 1 := by rw [← map_pow, hxu, map_one]
    have hdim : finrank F (Fin (2 * n) → F) = 2 * n := Module.finrank_fin_fun F
    have hdc := dim_com (pf_alt Q) (pf_nd Q hnd) (hinv x) hu huF hTT
      (fun h ↦ hx1 (hρ (h.trans (map_one ρ).symm))) hdim (by rw [hF]; exact hn)
    have := cent_orth Q hnd hc hdim hδ hgs (ρ.comp (centralizer {x}).subtype)
      (hρ.comp Subtype.val_injective) (fun g ↦ hQ g) (fun g ↦ hT g)
      ⟨x, mem_centralizer_singleton_iff.2 rfl⟩
      (centralizer_commute x) hu huF (Subtype.ext hxu) rfl (by rw [hF]; exact he0) hdc
    rw [hF] at this
    rcases hd with hd | hd
    · rw [hd]
      simp only [centOrder]
      rwa [omegaOrder_congr (P := Odd _) (P' := δ * (if Even (orderOf (q.card : ZMod u)) then -1 else 1) = 1)]
      rw [hiff.2 hd, ← Nat.not_even_iff_odd]
      split_ifs with h <;> simp [h, -PrimePower.card_def]
    · rw [hd]
      simp only [centOrder]
      have h1 : δ = -1 := hδ.resolve_left fun h ↦ by have := hiff.1 h; rw [hd] at this; cases this
      rwa [omegaOrder_congr (P := Even _) (P' := δ * (if Even (orderOf (q.card : ZMod u)) then -1 else 1) = 1)]
      rw [h1]
      split_ifs with h <;> simp [h, -PrimePower.card_def]

/-- The size of a conjugacy class. -/
theorem card_class {S : Type*} [Group S] [Finite S] (x : S) {p : S → Prop}
    (hp : ∀ g, p (g * x * g⁻¹)) {c : ℕ} (hc : Nat.card (centralizer {x}) ≤ c) :
    Nat.card S ≤ c * Nat.card {y // p y} := by
  have h1 : Nat.card (S ⧸ centralizer {x}) ≤ Nat.card {y // p y} := by
    refine Nat.card_le_card_of_injective
      (Quotient.lift (fun g ↦ ⟨g * x * g⁻¹, hp g⟩) ?_) ?_
    · intro a b h
      have h2 : a⁻¹ * b ∈ centralizer {x} := QuotientGroup.leftRel_apply.1 h
      have h3 : a⁻¹ * b * x = x * (a⁻¹ * b) := (mem_centralizer_singleton_iff.1 h2).eq
      refine Subtype.ext ?_
      change a * x * a⁻¹ = b * x * b⁻¹
      calc a * x * a⁻¹ = a * (x * (a⁻¹ * b)) * b⁻¹ := by group
        _ = _ := by rw [← h3]; group
    · intro a b
      refine Quotient.inductionOn₂ a b fun a b h ↦ ?_
      have h2 : a * x * a⁻¹ = b * x * b⁻¹ := congrArg Subtype.val h
      refine Quotient.sound (QuotientGroup.leftRel_apply.2 (mem_centralizer_singleton_iff.2 ?_))
      change a⁻¹ * b * x = x * (a⁻¹ * b)
      calc a⁻¹ * b * x = a⁻¹ * (b * x * b⁻¹) * b := by group
        _ = _ := by rw [← h2]; group
  rw [card_eq_card_quotient_mul_card_subgroup (centralizer {x}), mul_comm]
  exact Nat.mul_le_mul hc h1

theorem centOrder_pos {d : LieTypeIndex} {n : ℕ} (hd : IsBD d n) {e : ℕ} (he : e ≠ 0) :
    0 < centOrder d e := by
  obtain ⟨q, hq, hd⟩ := hd
  have hq2 := card_two_le q
  have hc : ∀ e, e ≠ 0 → 0 < cycOrder q.card e := by
    intro e he
    unfold cycOrder
    split_ifs with h
    · omega
    · have h1 := (Nat.coprime_two_left.2 (Nat.not_even_iff_odd.1 h)).lcm_eq_mul
      rw [h1, Nat.mul_div_cancel_left _ two_pos]
      have := Nat.one_lt_pow he (show 1 < q.card by omega)
      omega
  have hp : ∀ m, 0 < ∏ i ∈ Finset.Icc 1 m, (q.card ^ (2 * i) - 1) := fun m ↦ by
    refine Finset.prod_pos fun i hi ↦ ?_
    have : 1 < q.card ^ (2 * i) :=
      Nat.one_lt_pow (by have := (Finset.mem_Icc.1 hi).1; omega) (by omega)
    omega
  have hom : ∀ (P : Prop) [Decidable P] m, 0 < omegaOrder P q.card m := by
    intro P _ m
    unfold omegaOrder
    split_ifs with h1 h2
    · exact one_pos
    · have := Nat.one_lt_pow h1 (show 1 < q.card by omega)
      exact Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) _) (by omega)) (hp _)
    · exact Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) _) (by omega)) (hp _)
  rcases hd with ⟨rfl, -⟩ | rfl | rfl <;> simp only [centOrder]
  · exact Nat.mul_pos (hc e he) (Nat.mul_pos (pow_pos (by omega) _) (hp _))
  · exact Nat.mul_pos (hc e he) (hom _ _)
  · exact Nat.mul_pos (hc e he) (hom _ _)

theorem iii_count_BD : III_count_BD := by
  intro hO hS d n hd u hu hdvd h1 h2
  haveI := finite_lie hO d
  haveI := Fact.mk hu
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' u hdvd
  refine card_class x (p := fun y ↦ y ≠ 1 ∧ IsPiElt {u} y) (fun g ↦ ?_)
    (Nat.le_of_dvd (centOrder_pos hd ?_) (iii_centralizers_BD hO hS d n hd u x hu hx h1 h2))
  · have h3 : orderOf (g * x * g⁻¹) = u := by
      have : g * x * g⁻¹ = MulAut.conj g x := rfl
      rw [this, MulEquiv.orderOf_eq, hx]
    refine ⟨fun h ↦ ?_, fun r hr hrd ↦ ?_⟩
    · rw [h, orderOf_one] at h3; exact hu.one_lt.ne h3
    · rw [h3] at hrd; exact (Nat.prime_dvd_prime_iff_eq hr hu).1 hrd
  · intro h; rw [h] at h1; simp at h1

end Kourovka.Blueprint
