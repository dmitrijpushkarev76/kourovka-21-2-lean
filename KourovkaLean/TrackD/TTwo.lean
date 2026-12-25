import KourovkaLean.TrackD.TorusS
import KourovkaLean.TrackD.TSeven

/-!
# Part T1, Lemma 2 (`T1_2`) (from `III_centralizers_A`, which `TrackB/CentA.lean` proves)
-/

namespace Kourovka.Blueprint.TD

open Allowed Subgroup
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

theorem cent_conj {S : Type} [Group S] (g x : S) :
    centralizer {g * x * g⁻¹} = (centralizer {x}).map (MulAut.conj g).toMonoidHom := by
  ext y
  rw [mem_centralizer_singleton_iff, mem_map]
  constructor
  · intro h
    refine ⟨g⁻¹ * y * g, ?_, ?_⟩
    · rw [mem_centralizer_singleton_iff]
      calc g⁻¹ * y * g * x = g⁻¹ * (y * (g * x * g⁻¹)) * g := by group
        _ = _ := by rw [h]; group
    · simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply]; group
  · rintro ⟨z, hz, rfl⟩
    rw [mem_centralizer_singleton_iff] at hz
    simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply]
    calc g * z * g⁻¹ * (g * x * g⁻¹) = g * (z * x) * g⁻¹ := by group
      _ = _ := by rw [hz]; group

theorem orderOf_conj' {S : Type} [Group S] (g x : S) : orderOf (g * x * g⁻¹) = orderOf x := by
  simpa using (MulAut.conj g).orderOf_eq x

/-- In a cyclic group two elements of the same prime order generate the same subgroup. -/
theorem mem_zpowers_of_cyclic {C : Type} [Group C] [Finite C] [IsCyclic C] {t : ℕ} (ht : 0 < t)
    {x y : C} (hx : orderOf x = t) (hy : orderOf y = t) : y ∈ zpowers x := by
  letI : CommGroup C := IsCyclic.commGroup
  set K := (powMonoidHom t : C →* C).ker
  have h1 : zpowers x ≤ K := by
    rw [zpowers_le, MonoidHom.mem_ker, powMonoidHom_apply, ← hx, pow_orderOf_eq_one]
  have h2 : zpowers x = K := by
    refine Subgroup.eq_of_le_of_card_ge h1 ?_
    rw [IsCyclic.card_powMonoidHom_ker, Nat.card_zpowers, hx]
    exact Nat.gcd_le_right _ ht
  rw [h2, MonoidHom.mem_ker, powMonoidHom_apply, ← hy, pow_orderOf_eq_one]

theorem conj3 {S : Type} [Group S] (a x : S) :
    a ^ 3 * x * (a ^ 3)⁻¹ = a * (a * (a * x * a⁻¹) * a⁻¹) * a⁻¹ := by
  simp only [pow_succ, pow_zero, one_mul, mul_inv_rev, mul_assoc]

/-- `|N(C) : C| = 3` for a cyclic self-centralizing `C`, in a simple group. -/
theorem norm_three {S : Type} [Group S] [Finite S] (hNS : NonabSimple S) {x : S} {t c F₀ : ℕ}
    (ht : t.Prime) (hx : orderOf x = t) (hcy : IsCyclic (centralizer {x}))
    (hc : Nat.card (centralizer {x}) = c)
    (hb : ∀ u ∈ centralizer {x}, u ≠ 1 → centralizer {u} = centralizer {x})
    (hF1 : x ^ F₀ ^ 3 = x)
    (hF2 : ∀ g : S, (∃ k : ℕ, g * x * g⁻¹ = x ^ k) → ∃ i < 3, g * x * g⁻¹ = x ^ F₀ ^ i)
    (hsy : ∃ P : Sylow t S, (P : Subgroup S) ≤ centralizer {x}) :
    Nat.card (normalizer (centralizer {x} : Set S)) = 3 * c := by
  haveI := hNS.2.1
  haveI := Fact.mk ht
  haveI := Fact.mk Nat.prime_three
  set C := centralizer {x} with hC
  set N := normalizer (C : Set S) with hN
  have hx1 : x ≠ 1 := by rintro rfl; rw [orderOf_one] at hx; exact ht.ne_one hx.symm
  have hxC : x ∈ C := mem_centralizer_singleton_iff.2 rfl
  -- the action on `⟨x⟩`
  have hact : ∀ n ∈ N, ∃ i < 3, n * x * n⁻¹ = x ^ F₀ ^ i := by
    intro n hn
    have h1 : n * x * n⁻¹ ∈ C := ((mem_normalizer_iff.1 hn) x).1 hxC
    refine hF2 n ?_
    have h2 := mem_zpowers_of_cyclic (C := C) ht.pos (x := ⟨x, hxC⟩) (y := ⟨_, h1⟩)
      (by rw [Subgroup.orderOf_mk, hx]) (by rw [Subgroup.orderOf_mk, orderOf_conj', hx])
    obtain ⟨k, hk⟩ := (mem_powers_iff_mem_zpowers.2 h2 : _ ∈ Submonoid.powers _)
    exact ⟨k, (congrArg Subtype.val hk).symm⟩
  have hCN : C ≤ N := le_normalizer
  haveI hCn : (C.subgroupOf N).Normal := by
    rw [hN]; exact inferInstance
  have hidx : (C.subgroupOf N).index * c = Nat.card N := by
    have := (C.subgroupOf N).card_mul_index
    rw [Nat.card_congr (subgroupOfEquivOfLe hCN).toEquiv, hc] at this
    rw [mul_comm]; exact this
  -- at most 3 cosets
  have h3 : Nat.card (N ⧸ C.subgroupOf N) ≤ 3 := by
    choose i hi1 hi2 using fun n : N ↦ hact n n.2
    have : Function.Injective (fun q : N ⧸ C.subgroupOf N ↦ (⟨i q.out, hi1 q.out⟩ : Fin 3)) := by
      intro a b hab
      have h1 : i a.out = i b.out := congrArg Fin.val hab
      rw [← a.out_eq, ← b.out_eq]
      refine QuotientGroup.eq.2 ?_
      rw [mem_subgroupOf]; change _ ∈ centralizer {x}; rw [mem_centralizer_singleton_iff]
      have h2 : (a.out : S) * x * (a.out : S)⁻¹ = b.out * x * (b.out : S)⁻¹ := by
        rw [hi2, hi2, h1]
      push_cast
      calc ((a.out : N) : S)⁻¹ * (b.out : N) * x =
            ((a.out : N) : S)⁻¹ * ((b.out : N) * x * ((b.out : N) : S)⁻¹) * (b.out : N) := by
              group
        _ = _ := by rw [← h2]; group
    have := Nat.card_le_card_of_injective _ this
    simpa using this
  -- exponent 3
  have hp3 : IsPGroup 3 (N ⧸ C.subgroupOf N) := by
    intro q
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective q
    refine ⟨1, ?_⟩
    rw [pow_one, ← QuotientGroup.mk_pow]
    refine (QuotientGroup.eq_one_iff _).2 ?_
    rw [mem_subgroupOf]; change _ ∈ centralizer {x}; rw [mem_centralizer_singleton_iff]
    obtain ⟨i, -, hi⟩ := hact n n.2
    have h4 : (n : S) ^ 3 * x * ((n : S) ^ 3)⁻¹ = x := by
      set E := F₀ ^ i with hE
      have hstep : ∀ m : ℕ, (n : S) * x ^ m * (n : S)⁻¹ = x ^ (E * m) := fun m ↦ by
        rw [← conj_pow, hi, ← pow_mul]
      have h5 : ∀ m : ℕ, x ^ (F₀ ^ 3) ^ m = x := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih => rw [pow_succ, pow_mul, ih, hF1]
      rw [conj3, hi, hstep, hstep, show E * (E * E) = (F₀ ^ 3) ^ i by rw [hE, ← pow_mul]; ring]
      exact h5 i
    push_cast
    exact mul_inv_eq_iff_eq_mul.1 h4
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.1 hp3
  have hidx' : (C.subgroupOf N).index = 3 ^ m := hm
  rw [hm] at h3
  have hm1 : m = 0 ∨ m = 1 := by
    by_contra h
    have := Nat.pow_le_pow_right (by norm_num : 0 < 3) (by omega : 2 ≤ m)
    omega
  rcases hm1 with rfl | rfl
  · -- `N = C`: transfer
    exfalso
    have hNC : N = C := by
      refine (Subgroup.eq_of_le_of_card_ge hCN ?_).symm
      rw [← hidx, hidx', hc]; norm_num
    obtain ⟨P, hP⟩ := hsy
    have hcomm : ∀ a ∈ C, ∀ b ∈ C, a * b = b * a := fun a ha b hb ↦
      congrArg Subtype.val ((IsCyclic.commGroup (α := C)).mul_comm ⟨a, ha⟩ ⟨b, hb⟩)
    have hP1 : (P : Subgroup S) ≠ ⊥ := by
      intro h
      have h1 := P.card_eq_multiplicity
      rw [show Nat.card P = 1 from Subgroup.card_eq_one.2 h] at h1
      have h2 : t ∣ Nat.card S := hx ▸ orderOf_dvd_natCard x
      have h3 := (ht.dvd_iff_one_le_factorization Nat.card_pos.ne').1 h2
      exact ht.ne_one (Nat.dvd_one.1 (h1 ▸ dvd_pow_self t (by omega)))
    obtain ⟨⟨x0, hx0⟩, hx01⟩ := ((P : Subgroup S).ne_bot_iff_exists_ne_one).1 hP1
    replace hx01 : x0 ≠ 1 := fun h ↦ hx01 (Subtype.ext h)
    have hle : normalizer (P : Set S) ≤ centralizer (P : Set S) := by
      intro n hn
      have h1 : n * x0 * n⁻¹ ∈ P := ((mem_normalizer_iff.1 hn) x0).1 hx0
      have h2 : n * x0 * n⁻¹ ≠ 1 := by
        intro h; exact hx01 (by simpa using h)
      have h3 := hb _ (hP h1) h2
      rw [cent_conj, hb _ (hP hx0) hx01] at h3
      have h4 : n ∈ N := by
        rw [hN, mem_normalizer_iff]
        intro y
        constructor
        · intro hy
          change _ ∈ C
          rw [← h3]; exact ⟨y, hy, rfl⟩
        · intro hy
          change _ ∈ C at hy
          rw [← h3] at hy
          obtain ⟨z, hz, hzy⟩ := hy
          simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply] at hzy
          have : z = y := by
            have := mul_right_cancel hzy
            exact mul_left_cancel this
          exact this ▸ hz
      rw [hNC] at h4
      exact mem_centralizer_iff.2 fun y hy ↦ hcomm y (hP hy) n h4
    have hcp := MonoidHom.ker_transferSylow_isComplement' P hle
    rcases (inferInstance : (MonoidHom.transferSylow P hle).ker.Normal).eq_bot_or_eq_top with h | h
    · rw [h] at hcp
      have h1 : (P : Subgroup S) = ⊤ := by simpa using isComplement'_bot_left.1 hcp
      obtain ⟨-, -, a, b, hab⟩ := hNS
      have hmm : ∀ y : S, y ∈ C := fun y ↦ hP (by rw [h1]; exact mem_top y)
      exact hab (hcomm a (hmm a) b (hmm b))
    · rw [h] at hcp
      exact hP1 (by simpa using isComplement'_top_left.1 hcp)
  · rw [← hidx, hidx', pow_one]

/-- The number of elements in the conjugates of `C`. -/
theorem count_conj {S : Type} [Group S] [Finite S] {s : Set ℕ} {x : S} {c : ℕ}
    (hc : Nat.card (centralizer {x}) = c)
    (hN : Nat.card (normalizer (centralizer {x} : Set S)) = 3 * c)
    (hpi : ∀ u ∈ centralizer {x}, IsPiElt s u)
    (hd : ∀ w : S, w ≠ 1 → IsPiElt s w →
      (∀ g, w ∈ (centralizer {x}).map (MulAut.conj g).toMonoidHom →
        (centralizer {x}).map (MulAut.conj g).toMonoidHom = centralizer {w}) ∧
      ∃ g : S, centralizer {w} = (centralizer {x}).map (MulAut.conj g).toMonoidHom) :
    piCount S s * (3 * c) = Nat.card S * (c - 1) := by
  classical
  set C := centralizer {x} with hC
  let X := {w : S // w ≠ 1 ∧ IsPiElt s w}
  -- pairs `(g, u)` with `u ∈ C`
  let e : (S × {u : C // u ≠ 1}) ≃ (Σ w : X, {g : S // g⁻¹ * w.1 * g ∈ C}) :=
    { toFun := fun a ↦ ⟨⟨a.1 * a.2.1 * a.1⁻¹, fun h ↦ a.2.2 (Subtype.ext (by simpa using h)),
        fun r hr hsu ↦ hpi _ a.2.1.2 r hr (by rwa [orderOf_conj'] at hsu)⟩, ⟨a.1, by
          have : a.1⁻¹ * (a.1 * a.2.1 * a.1⁻¹) * a.1 = a.2.1 := by group
          rw [this]; exact a.2.1.2⟩⟩
      invFun := fun b ↦ ⟨b.2.1, ⟨⟨_, b.2.2⟩, fun h ↦ b.1.2.1 (by
        have h1 : (b.2.1 : S)⁻¹ * b.1.1 * b.2.1 = 1 := congrArg Subtype.val h
        have h2 := congrArg (fun y ↦ b.2.1 * y * (b.2.1 : S)⁻¹) h1
        simpa [mul_assoc] using h2)⟩⟩
      left_inv := fun a ↦ by
        refine Prod.ext rfl (Subtype.ext (Subtype.ext ?_))
        change a.1⁻¹ * (a.1 * a.2.1 * a.1⁻¹) * a.1 = a.2.1
        group
      right_inv := fun b ↦ by
        obtain ⟨⟨w, hw⟩, ⟨g, hg⟩⟩ := b
        have h1 : g * (g⁻¹ * w * g) * g⁻¹ = w := by group
        simp only [Sigma.mk.injEq]
        refine ⟨Subtype.ext h1, ?_⟩
        congr 1
        · funext g'; rw [h1]
        · exact proof_irrel_heq _ _ }
  have hfib : ∀ w : X, Nat.card {g : S // g⁻¹ * w.1 * g ∈ C} = 3 * c := by
    rintro ⟨w, hw1, hw⟩
    obtain ⟨h1, g0, h2⟩ := hd w hw1 hw
    rw [← hN]
    have key : ∀ g : S, g⁻¹ * w * g ∈ C ↔ g0⁻¹ * g ∈ normalizer (C : Set S) := by
      intro g
      have h3 : g⁻¹ * w * g ∈ C ↔ w ∈ C.map (MulAut.conj g).toMonoidHom := by
        constructor
        · intro h
          exact ⟨_, h, by
            simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply]; group⟩
        · rintro ⟨z, hz, rfl⟩
          simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply]
          have : g⁻¹ * (g * z * g⁻¹) * g = z := by group
          rw [this]; exact hz
      rw [h3]
      constructor
      · intro h
        have h4 := (h1 g h).trans h2
        rw [mem_normalizer_iff]
        have h5 : ∀ y, g * y * g⁻¹ ∈ C.map (MulAut.conj g).toMonoidHom ↔ y ∈ C := fun y ↦ by
          constructor
          · rintro ⟨z, hz, hzy⟩
            simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply] at hzy
            exact (mul_left_cancel (mul_right_cancel hzy)) ▸ hz
          · intro hy; exact ⟨y, hy, rfl⟩
        have h6 : ∀ y, g0 * y * g0⁻¹ ∈ C.map (MulAut.conj g0).toMonoidHom ↔ y ∈ C := fun y ↦ by
          constructor
          · rintro ⟨z, hz, hzy⟩
            simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply] at hzy
            exact (mul_left_cancel (mul_right_cancel hzy)) ▸ hz
          · intro hy; exact ⟨y, hy, rfl⟩
        intro y
        rw [← h5 y, h4, ← h6]
        have : g0 * (g0⁻¹ * g * y * (g0⁻¹ * g)⁻¹) * g0⁻¹ = g * y * g⁻¹ := by group
        rw [this]
      · intro h
        have h4 : w ∈ C.map (MulAut.conj g0).toMonoidHom := by
          rw [← h2]; exact mem_centralizer_singleton_iff.2 rfl
        obtain ⟨z, hz, hzw⟩ := h4
        simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply] at hzw
        have h5 := (mem_normalizer_iff.1 (inv_mem h) z).1 hz
        refine ⟨_, h5, ?_⟩
        simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply]
        rw [← hzw]; group
    refine Nat.card_congr
      { toFun := fun g ↦ ⟨g0⁻¹ * g.1, (key g.1).1 g.2⟩
        invFun := fun n ↦ ⟨g0 * n.1, (key _).2 (by rw [inv_mul_cancel_left]; exact n.2)⟩
        left_inv := fun g ↦ Subtype.ext (by simp)
        right_inv := fun n ↦ Subtype.ext (by simp) }
  have h1 := Nat.card_congr e
  haveI : Fintype X := Fintype.ofFinite _
  rw [Nat.card_prod, Nat.card_sigma, Finset.sum_congr rfl fun w _ ↦ hfib w, Finset.sum_const,
    smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card] at h1
  have h2 : Nat.card {u : C // u ≠ 1} = c - 1 := by
    haveI := Fintype.ofFinite C
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      ← Nat.card_eq_fintype_card, hc]
  rw [h2] at h1
  exact h1.symm

section
variable (hA : III_centralizers_A) {d : ValidLieTypeIndex} (hd : InT1 d.val)
include hA hd

/-- (a) -/
theorem two_a (hNS : NonabSimple d.Group) {t : ℕ} {x : d.Group} (ht : IsU1 d.val t)
    (hx : orderOf x = t) :
    IsCyclic (centralizer {x}) ∧ Nat.card (centralizer {x}) = t1C d.val := by
  haveI := hNS.1
  obtain ⟨-, -, -, W, hW, hWC, hc⟩ := t1_torus hd hNS.2.2 ht hx
  have h1 := Nat.le_of_dvd (by have := (t1_1 d.val hd).2.2.2; omega) (t1_cent hA hd ht hx)
  have h2 : W = centralizer {x} := Subgroup.eq_of_le_of_card_ge hWC (h1.trans hc)
  have h3 := Subgroup.card_le_of_le hWC
  exact ⟨h2 ▸ hW, by omega⟩

/-- A power of prime order `t' ∈ π`. -/
theorem prime_power {S : Type} [Group S] [Finite S] {w : S} (hw1 : w ≠ 1)
    (hw : IsPiElt {t | IsU1 d.val t} w) : ∃ t' k, IsU1 d.val t' ∧ orderOf (w ^ k) = t' := by
  obtain ⟨t', ht', hd'⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.1 hw1)
  exact ⟨t', _, hw t' ht' hd', orderOf_pow_orderOf_div (orderOf_pos w).ne' hd'⟩

/-- (b) -/
theorem two_b (hNS : NonabSimple d.Group) {t : ℕ} {x : d.Group} (ht : IsU1 d.val t)
    (hx : orderOf x = t) : ∀ u ∈ centralizer {x}, u ≠ 1 → centralizer {u} = centralizer {x} := by
  haveI := hNS.1
  intro u hu hu1
  obtain ⟨hcy, hc⟩ := two_a hA hd hNS ht hx
  have hpi : IsPiElt {t | IsU1 d.val t} u := by
    intro s hs hsu
    refine ((t1_1 d.val hd).2.1 s hs).1 (hsu.trans ?_)
    rw [← hc, ← Subgroup.orderOf_mk u hu]; exact orderOf_dvd_natCard _
  obtain ⟨t', k, ht', hk⟩ := prime_power hA hd hu1 hpi
  obtain ⟨-, hc'⟩ := two_a hA hd hNS ht' hk
  have h1 : centralizer {x} ≤ centralizer {u} := by
    intro a ha
    rw [mem_centralizer_singleton_iff]
    exact congrArg Subtype.val ((IsCyclic.commGroup (α := centralizer {x})).mul_comm ⟨a, ha⟩ ⟨u, hu⟩)
  have h2 : centralizer {u} ≤ centralizer {u ^ k} := by
    intro a ha
    rw [mem_centralizer_singleton_iff] at ha ⊢
    exact ((show Commute a u from ha).pow_right k).eq
  have h3 : centralizer {x} = centralizer {u ^ k} :=
    Subgroup.eq_of_le_of_card_ge (h1.trans h2) (by rw [hc, hc'])
  exact le_antisymm (h3 ▸ h2) h1

/-- A Sylow `t'`-subgroup of `S` inside `C`, `t' ∈ π`. -/
theorem sylow_in (hO : Ext_Orders) (hNS : NonabSimple d.Group) {t t' : ℕ} {x : d.Group}
    (ht : IsU1 d.val t) (hx : orderOf x = t) (ht' : IsU1 d.val t') :
    ∃ P : Sylow t' d.Group, (P : Subgroup d.Group) ≤ centralizer {x} := by
  haveI := hNS.1
  haveI := Fact.mk ht'.1
  obtain ⟨-, hc⟩ := two_a hA hd hNS ht hx
  obtain ⟨P0⟩ : Nonempty (Sylow t' (centralizer {x})) := inferInstance
  set R := (P0 : Subgroup (centralizer {x})).map (centralizer {x}).subtype with hR
  have hcR : Nat.card R = t' ^ (Nat.card d.Group).factorization t' := by
    rw [hR, Subgroup.card_map_of_injective (centralizer {x}).subtype_injective,
      P0.card_eq_multiplicity, hc, hO d]
    exact ((t1_1 d.val hd).2.2.1 t' ht').2.symm
  refine ⟨Sylow.ofCard R hcR, ?_⟩
  rintro y ⟨z, -, rfl⟩; exact z.2

/-- (c) -/
theorem two_c (hO : Ext_Orders) (hNS : NonabSimple d.Group) {t t' : ℕ} {x x' : d.Group}
    (ht : IsU1 d.val t) (hx : orderOf x = t) (ht' : IsU1 d.val t') (hx' : orderOf x' = t') :
    ∃ g : d.Group, centralizer {x'} = (centralizer {x}).map (MulAut.conj g).toMonoidHom := by
  haveI := hNS.1
  haveI := Fact.mk ht'.1
  obtain ⟨P, hP⟩ := sylow_in hA hd hO hNS ht hx ht'
  have h1 : IsPGroup t' (zpowers x') :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hx', pow_one])
  obtain ⟨P1, hP1⟩ := h1.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq d.Group P1 P
  have h2 : g * x' * g⁻¹ ∈ centralizer {x} := by
    refine hP ?_
    rw [← hg, Sylow.coe_subgroup_smul]
    exact Subgroup.smul_mem_pointwise_smul x' (MulAut.conj g) _ (hP1 (mem_zpowers x'))
  have h3 : g * x' * g⁻¹ ≠ 1 := by
    intro h
    have h4 := orderOf_conj' g x'
    rw [h, orderOf_one, hx'] at h4
    exact ht'.1.ne_one h4.symm
  have h4 := two_b hA hd hNS ht hx _ h2 h3
  refine ⟨g⁻¹, ?_⟩
  rw [← h4, ← cent_conj]
  congr 2; group

/-- (d), second half. -/
theorem two_d (hO : Ext_Orders) (hNS : NonabSimple d.Group) {t : ℕ} {x : d.Group}
    (ht : IsU1 d.val t) (hx : orderOf x = t) {w : d.Group} (hw1 : w ≠ 1)
    (hw : IsPiElt {t | IsU1 d.val t} w) :
    (∀ g, w ∈ (centralizer {x}).map (MulAut.conj g).toMonoidHom →
      (centralizer {x}).map (MulAut.conj g).toMonoidHom = centralizer {w}) ∧
    ∃ g : d.Group, centralizer {w} = (centralizer {x}).map (MulAut.conj g).toMonoidHom := by
  haveI := hNS.1
  have h1 : ∀ g, w ∈ (centralizer {x}).map (MulAut.conj g).toMonoidHom →
      (centralizer {x}).map (MulAut.conj g).toMonoidHom = centralizer {w} := by
    intro g hg
    rw [← cent_conj] at hg ⊢
    exact (two_b hA hd hNS ht ((orderOf_conj' g x).trans hx) w hg hw1).symm
  refine ⟨h1, ?_⟩
  obtain ⟨t', k, ht', hk⟩ := prime_power hA hd hw1 hw
  obtain ⟨g, hg⟩ := two_c hA hd hO hNS ht hx ht' hk
  refine ⟨g, (h1 g ?_).symm⟩
  rw [← hg, mem_centralizer_singleton_iff]
  exact ((Commute.refl w).pow_right k).eq

/-- (e) -/
theorem two_e (hO : Ext_Orders) (hNS : NonabSimple d.Group) {t : ℕ} {x : d.Group}
    (ht : IsU1 d.val t) (hx : orderOf x = t) :
    Nat.card (normalizer (centralizer {x} : Set d.Group)) = 3 * t1C d.val := by
  haveI := hNS.1
  obtain ⟨hcy, hc⟩ := two_a hA hd hNS ht hx
  obtain ⟨F₀, hF1, hF2, -⟩ := t1_torus hd hNS.2.2 ht hx
  exact norm_three hNS ht.1 hx hcy hc (two_b hA hd hNS ht hx) hF1 hF2
    (sylow_in hA hd hO hNS ht hx ht)

/-- (f) -/
theorem two_f (hO : Ext_Orders) (hNS : NonabSimple d.Group) {t : ℕ} {x : d.Group}
    (ht : IsU1 d.val t) (hx : orderOf x = t) :
    piCount d.Group {t | IsU1 d.val t} * (3 * t1C d.val) = Nat.card d.Group * (t1C d.val - 1) := by
  haveI := hNS.1
  obtain ⟨-, hc⟩ := two_a hA hd hNS ht hx
  refine count_conj hc (two_e hA hd hO hNS ht hx) (fun u hu r hr hru ↦ ?_)
    fun w hw1 hw ↦ two_d hA hd hO hNS ht hx hw1 hw
  refine ((t1_1 d.val hd).2.1 r hr).1 (hru.trans ?_)
  rw [← hc, ← Subgroup.orderOf_mk u hu]; exact orderOf_dvd_natCard _

end

theorem t1_2 (hA : III_centralizers_A) : T1_2 := by
  intro hO hS d hd
  have hNS := nonabSimple_lie hO hS d
  haveI := hNS.1
  refine ⟨fun t x ht hx ↦ ⟨(two_a hA hd hNS ht hx).1, (two_a hA hd hNS ht hx).2,
    two_b hA hd hNS ht hx, fun t' x' ht' hx' ↦ two_c hA hd hO hNS ht hx ht' hx', fun w hw1 hw ↦ ?_,
    two_e hA hd hO hNS ht hx⟩, t1_iso hA hd, ?_⟩
  · obtain ⟨h1, g, hg⟩ := two_d hA hd hO hNS ht hx hw1 hw
    refine ⟨centralizer {w}, ⟨mem_centralizer_singleton_iff.2 rfl, g, hg⟩, ?_⟩
    rintro H ⟨hwH, g', rfl⟩
    exact h1 g' hwH
  · obtain ⟨-, c2, -, c4⟩ := t1_1 d.val hd
    obtain ⟨t, ht, htc⟩ := Nat.exists_prime_and_dvd (by omega : t1C d.val ≠ 1)
    haveI := Fact.mk ht
    have h1 : t ∣ Nat.card d.Group := by
      rw [hO d]; exact htc.trans ((t1_order d.val hd).1 ▸ dvd_mul_left _ _)
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' t h1
    exact two_f hA hd hO hNS ((c2 t ht).1 htc) hx

end Kourovka.Blueprint.TD
