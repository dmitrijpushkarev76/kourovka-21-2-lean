import KourovkaLean.Item4.Weights
import KourovkaLean.Lib.Cyclic
import KourovkaLean.Lib.Normal
import Mathlib.Algebra.Module.ZMod

/-!
# TEXT I, (3.1): the local argument, parts (a) and (b), and Lemma F
-/

universe u

namespace Kourovka.Item4

open Module
open scoped IsMulCommutative

/-- Frattini argument with a full Sylow subgroup. -/
theorem frattini_sylow {Y : Type u} [Group Y] [Finite Y] (P : Subgroup Y) [P.Normal] {p q : ℕ}
    [Fact p.Prime] [Fact q.Prime] (hqP : q ∣ Nat.card (Y ⧸ P)) :
    ∃ (Q : Sylow p P) (w : Y), orderOf w = q ∧
      ∀ u ∈ (Q : Subgroup P).map P.subtype, w * u * w⁻¹ ∈ (Q : Subgroup P).map P.subtype := by
  obtain ⟨Q⟩ : Nonempty (Sylow p P) := inferInstance
  let U := (Q : Subgroup P).map P.subtype
  have hsup : Subgroup.normalizer (U : Set Y) ⊔ P = ⊤ := Q.normalizer_sup_eq_top
  let f : Subgroup.normalizer (U : Set Y) →* Y ⧸ P :=
    (QuotientGroup.mk' P).comp (Subgroup.subtype _)
  have hf : Function.Surjective f := by
    rw [← MonoidHom.range_eq_top, MonoidHom.range_comp, Subgroup.range_subtype]
    have h1 := congrArg (Subgroup.map (QuotientGroup.mk' P)) hsup
    rw [Subgroup.map_sup, QuotientGroup.map_mk'_self, sup_bot_eq,
      Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective P)] at h1
    exact h1
  obtain ⟨w, hw⟩ := exists_prime_orderOf_dvd_card' q
    (hqP.trans (Subgroup.card_dvd_of_surjective hf))
  exact ⟨Q, w, by rw [Subgroup.orderOf_coe, hw], fun u hu ↦
    (Subgroup.mem_normalizer_iff.1 w.property u).1 hu⟩

theorem conj_inv_mem {G : Type u} [Group G] [Finite G] {U : Subgroup G} {w : G}
    (h : ∀ u ∈ U, w * u * w⁻¹ ∈ U) : ∀ u ∈ U, w⁻¹ * u * w ∈ U := by
  have h1 : w ∈ Subgroup.normalizer (U : Set G) := Subgroup.mem_normalizer_fintype h
  intro u hu
  have h2 := (Subgroup.mem_normalizer_iff.1 (Subgroup.inv_mem _ h1) u).1 hu
  simpa using h2

theorem zmod_rep_aux {Γ M : Type*} [Group Γ] [AddCommGroup M] {p : ℕ} [Module (ZMod p) M]
    (φ : Γ →* AddMonoid.End M) :
    ∃ ρ : Γ →* Module.End (ZMod p) M, ∀ g m, ρ g m = φ g m := by
  let T : AddMonoid.End M → Module.End (ZMod p) M := fun f ↦ AddMonoidHom.toZModLinearMap p f
  have h1 : ∀ (f : AddMonoid.End M) v, T f v = f v := fun _ _ ↦ rfl
  let ρ : Γ →* Module.End (ZMod p) M :=
    { toFun := fun g ↦ T (φ g)
      map_one' := by
        refine LinearMap.ext fun v ↦ ?_
        rw [h1, map_one]
        exact (one_apply_eq_self (F := Module.End (ZMod p) M) v).symm
      map_mul' := fun g h ↦ by
        refine LinearMap.ext fun v ↦ ?_
        rw [h1, map_mul, mul_apply_eq_comp (F := Module.End (ZMod p) M), h1, h1]
        rfl }
  exact ⟨ρ, fun _ _ ↦ rfl⟩

theorem exists_zmod_rep_add {Γ M : Type*} [Group Γ] [AddCommGroup M] {p : ℕ}
    (hM : ∀ m : M, p • m = 0) (φ : Γ →* AddMonoid.End M) :
    ∃ (_ : Module (ZMod p) M) (ρ : Γ →* Module.End (ZMod p) M), ∀ g m, ρ g m = φ g m := by
  exact ⟨AddCommGroup.zmodModule hM, @zmod_rep_aux Γ M _ _ p (AddCommGroup.zmodModule hM) φ⟩

/-- An action on a finite abelian group of exponent `p`, as a linear representation over `F_p`. -/
theorem exists_zmod_rep {Γ : Type*} {V : Type u} [Group Γ] [CommGroup V] [Finite V] {p : ℕ}
    [hp : Fact p.Prime] (hV : ∀ v : V, v ^ p = 1) (φ : Γ →* MulAut V) :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module (ZMod p) M) (_ : FiniteDimensional (ZMod p) M)
      (ρ : Γ →* Module.End (ZMod p) M) (e : V ≃ M), e 1 = 0 ∧ ∀ g v, ρ g (e v) = e (φ g v) := by
  let ψ : Γ →* AddMonoid.End (Additive V) :=
    { toFun := fun g ↦ MonoidHom.toAdditive (φ g).toMonoidHom
      map_one' := by rw [map_one]; rfl
      map_mul' := fun g h ↦ by rw [map_mul]; rfl }
  obtain ⟨_, ρ, hρ⟩ := exists_zmod_rep_add (M := Additive V) (p := p)
    (fun v ↦ congrArg Additive.ofMul (hV (Additive.toMul v))) ψ
  exact ⟨Additive V, inferInstance, inferInstance, Module.Finite.of_finite, ρ, Additive.ofMul,
    rfl, fun g v ↦ hρ g (Additive.ofMul v)⟩

/-- Part (a) of (3.1): a normal elementary abelian `p`-subgroup is impossible. -/
theorem part_a {Γ : Type u} [Group Γ] [Finite Γ] {p s x : ℕ} [hp : Fact p.Prime]
    [hs : Fact s.Prime] [hx : Fact x.Prime] (hsp : s ≠ p) (hxs : x ≠ s) (K N : Subgroup Γ)
    [K.Normal] [N.Normal] (hN : N ≠ ⊥) (hNK : N ≤ K) (hNp : IsPGroup p N)
    (hNc : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a) (hsK : s ∣ Nat.card K)
    (hxK : x ∣ Nat.card (Γ ⧸ K)) (nps : Nonadjacent Γ p s) (nsx : Nonadjacent Γ s x)
    (hco : Nat.Coprime x (orderOf (p : ZMod s)))
    (hbound : ∀ m, p ^ m ∣ Nat.card K → m < x * orderOf (p : ZMod s)) : False := by
  classical
  obtain ⟨U, w, hU, hUs, hw, hUw⟩ := frattini_step K hs.out hx.out hsK hxK
  have hUw' := conj_inv_mem hUw
  -- `A = Z(U)`
  have hUnt : Nontrivial U := (Subgroup.nontrivial_iff_ne_bot U).2 hU
  have hZnt : Nontrivial (Subgroup.center U) := hUs.center_nontrivial
  let A : Subgroup Γ := (Subgroup.center U).map U.subtype
  have hAU : A ≤ U := Subgroup.map_subtype_le _
  have hAcen : ∀ a, a ∈ A ↔ a ∈ U ∧ ∀ u ∈ U, u * a = a * u := by
    intro a
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a.property, fun u hu ↦
        congrArg Subtype.val (Subgroup.mem_center_iff.1 ha ⟨u, hu⟩)⟩
    · rintro ⟨ha, h⟩
      exact ⟨⟨a, ha⟩, Subgroup.mem_center_iff.2 fun u ↦ Subtype.ext (h u u.property), rfl⟩
  have hA1 : A ≠ ⊥ := by
    rw [Ne, Subgroup.map_eq_bot_iff_of_injective _ U.subtype_injective]
    exact (Subgroup.nontrivial_iff_ne_bot _).1 hZnt
  have hAs : IsPGroup s A := hUs.to_le hAU
  have hAc : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := fun a ha b hb ↦
    ((hAcen b).1 hb).2 a (hAU ha)
  have hAw : ∀ a ∈ A, w⁻¹ * a * w ∈ A := by
    intro a ha
    obtain ⟨h1, h2⟩ := (hAcen a).1 ha
    refine (hAcen _).2 ⟨hUw' a h1, fun u hu ↦ ?_⟩
    have h3 := h2 _ (hUw u hu)
    calc u * (w⁻¹ * a * w) = w⁻¹ * ((w * u * w⁻¹) * a) * w := by group
      _ = w⁻¹ * a * w * u := by rw [h3]; group
  -- `V = {v ∈ N : v ^ p = 1}`
  let V : Subgroup Γ :=
    { carrier := {v | v ∈ N ∧ v ^ p = 1}
      one_mem' := ⟨N.one_mem, one_pow p⟩
      mul_mem' := fun {a b} ha hb ↦ ⟨N.mul_mem ha.1 hb.1, by
        rw [(show Commute a b from hNc a ha.1 b hb.1).mul_pow, ha.2, hb.2, one_mul]⟩
      inv_mem' := fun {a} ha ↦ ⟨N.inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
  have hVn : V.Normal := ⟨fun v hv g ↦ ⟨‹N.Normal›.conj_mem v hv.1 g, by
    rw [conj_pow, hv.2, mul_one, mul_inv_cancel]⟩⟩
  have hVN : V ≤ N := fun v hv ↦ hv.1
  have hVc : IsMulCommutative V := IsMulCommutative.of_setLike_mul_comm fun a ha b hb ↦
    hNc a ha.1 b hb.1
  have hVnt : Nontrivial V := by
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 hNp
    have hk0 : k ≠ 0 := fun h0 ↦ hN (Subgroup.card_eq_one.1 (by rw [hk, h0, pow_zero]))
    obtain ⟨v, hv⟩ := exists_prime_orderOf_dvd_card' (G := N) p (hk ▸ dvd_pow_self p hk0)
    have hv1 : (v : Γ) ^ p = 1 := by
      rw [← hv, ← Subgroup.coe_pow, pow_orderOf_eq_one, Subgroup.coe_one]
    refine ⟨⟨⟨v, v.property, hv1⟩, 1, fun h ↦ ?_⟩⟩
    have h1 : (v : Γ) = 1 := congrArg (fun u : V ↦ (u : Γ)) h
    have : v = 1 := Subtype.ext h1
    rw [this, orderOf_one] at hv
    exact hp.out.one_lt.ne hv
  obtain ⟨M, _, _, _, ρ, e, he1, he⟩ := exists_zmod_rep (V := V)
    (fun v ↦ Subtype.ext v.property.2) (MulAut.conjNormal : Γ →* MulAut V)
  have : Nontrivial M := e.symm.nontrivial
  have hwx : w ^ x = 1 := hw ▸ pow_orderOf_eq_one w
  have key := weights_bound (p := p) hsp ρ A hAs hA1 hAc w hx.out.pos hwx hAw
    (fun j h0 hj a ha hc ↦ by
      obtain ⟨i, hi⟩ := hAs ⟨a, ha⟩
      refine nsx.eq_one_of_commute hs.out hx.out hxs.symm (i := i) (j := 1)
        (by simpa using congrArg Subtype.val hi) ?_ (pow_ne_one_of_lt_orderOf h0.ne' (hw ▸ hj)) hc
      rw [pow_one, ← pow_mul, mul_comm, pow_mul, hwx, one_pow])
    (fun a ha ha1 v hv ↦ by
      obtain ⟨i, hi⟩ := hAs ⟨a, ha⟩
      obtain ⟨v, rfl⟩ := e.surjective v
      have h1 : MulAut.conjNormal a v = v := e.injective ((he a v).symm.trans hv)
      have h2 : a * (v : Γ) * a⁻¹ = v := by simpa using congrArg Subtype.val h1
      have h3 := nps.eq_one_of_commute hp.out hs.out hsp.symm (i := 1) (j := i)
        (by rw [pow_one]; exact v.property.2)
        (by simpa using congrArg Subtype.val hi) ha1 (mul_inv_eq_iff_eq_mul.1 h2).symm
      rw [show v = 1 from Subtype.ext h3, he1]) hco
  refine absurd (hbound (finrank (ZMod p) M) ?_) (not_lt.2 key)
  have h1 : Nat.card V = p ^ finrank (ZMod p) M := by
    have := Module.natCard_eq_pow_finrank (K := ZMod p) (V := M)
    rwa [Nat.card_zmod, ← Nat.card_congr e] at this
  rw [← h1]
  exact Subgroup.card_dvd_of_le (hVN.trans hNK)

/-- Part (b) of (3.1): with a normal `s`-subgroup, a Sylow `p`-subgroup of `K` has order `≤ p`. -/
theorem part_b {Γ : Type u} [Group Γ] [Finite Γ] {p s x : ℕ} [hp : Fact p.Prime]
    [hs : Fact s.Prime] [hx : Fact x.Prime] (hp2 : p ≠ 2) (hsp : s ≠ p) (hxp : x ≠ p)
    (K N : Subgroup Γ) [K.Normal] [N.Normal] (hN : N ≠ ⊥) (hNs : IsPGroup s N)
    (hxK : x ∣ Nat.card (Γ ⧸ K)) (nps : Nonadjacent Γ p s) (hno : Nonadjacent Γ (p ^ 2) x)
    (hxp1 : ¬ x ∣ p - 1) : ¬ p ^ 2 ∣ Nat.card K := by
  intro h2
  obtain ⟨Q, w, hw, hQw⟩ := frattini_sylow (p := p) K hxK
  set Q' : Subgroup Γ := (Q : Subgroup K).map K.subtype with hQ'
  have hQ'p : IsPGroup p Q' := Q.isPGroup.map _
  have hcyc : IsCyclic Q' := by
    refine isCyclic_of_fixedPointFree hp2 Q' N hQ'p hN
      (fun h ↦ hsp (prime_dvd_pGroup hs.out hp.out hNs h).symm)
      (fun y _ r hr ↦ ‹N.Normal›.conj_mem r hr y) fun y hy hy1 r hr hc ↦ ?_
    obtain ⟨i, hi⟩ := hNs ⟨r, hr⟩
    obtain ⟨j, hj⟩ := hQ'p ⟨y, hy⟩
    exact nps.symm.eq_one_of_commute hs.out hp.out hsp (i := i) (j := j)
      (by simpa using congrArg Subtype.val hi) (by simpa using congrArg Subtype.val hj) hy1 hc.symm
  have h2Q : p ^ 2 ∣ Nat.card Q' := by
    rw [hQ', Subgroup.card_map_of_injective K.subtype_injective]
    exact Q.pow_dvd_card_of_pow_dvd_card h2
  obtain ⟨e, he⟩ := IsPGroup.iff_card.1 hQ'p
  have he2 : 2 ≤ e := by
    rw [he] at h2Q
    exact (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).1 h2Q
  -- `w` centralizes `Q'`
  have hQw' := conj_inv_mem hQw
  let c : MulAut Q' :=
    { toFun := fun u ↦ ⟨w * u * w⁻¹, hQw u u.property⟩
      invFun := fun u ↦ ⟨w⁻¹ * u * w, hQw' u u.property⟩
      left_inv := fun u ↦ Subtype.ext (by simp [mul_assoc])
      right_inv := fun u ↦ Subtype.ext (by simp [mul_assoc])
      map_mul' := fun u v ↦ Subtype.ext (by simp [mul_assoc]) }
  have hciter : ∀ (k : ℕ) (u : Q'), (((c ^ k) u : Q') : Γ) = w ^ k * u * (w ^ k)⁻¹ := by
    intro k
    induction k with
    | zero => intro u; simp
    | succ k ih =>
      intro u
      rw [pow_succ', MulAut.mul_apply]
      change w * ((c ^ k) u : Q') * w⁻¹ = _
      rw [ih, pow_succ']; group
  have hwx : w ^ x = 1 := hw ▸ pow_orderOf_eq_one w
  have hcx : c ^ x = 1 := by
    ext u
    rw [hciter, hwx]; simp
  have hc1 : c = 1 := by
    have h3 : orderOf c ∣ x := orderOf_dvd_of_pow_eq_one hcx
    have h4 : orderOf c ∣ Nat.card (MulAut Q') := orderOf_dvd_natCard c
    rw [IsCyclic.card_mulAut, he, Nat.totient_prime_pow hp.out (by omega)] at h4
    rcases (Nat.dvd_prime hx.out).1 h3 with h5 | h5
    · exact orderOf_eq_one_iff.1 h5
    · exfalso
      rw [h5] at h4
      rcases hx.out.dvd_mul.1 h4 with h6 | h6
      · exact hxp ((Nat.prime_dvd_prime_iff_eq hx.out hp.out).1 (hx.out.dvd_of_dvd_pow h6))
      · exact hxp1 h6
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Q')
  have hdvd : p ^ 2 ∣ orderOf g := hg ▸ h2Q
  let a := g ^ (orderOf g / p ^ 2)
  have ha : orderOf (a : Γ) = p ^ 2 := by
    rw [Subgroup.orderOf_coe]
    exact orderOf_pow_orderOf_div (orderOf_pos g).ne' hdvd
  have hcomm : Commute (a : Γ) w := by
    have h3 : w * a * w⁻¹ = a := congrArg (fun f : MulAut Q' ↦ ((f a : Q') : Γ)) hc1
    exact (mul_inv_eq_iff_eq_mul.1 h3).symm
  refine hno ⟨a * w, ?_⟩
  rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime, ha, hw]
  rw [ha, hw]
  exact Nat.Coprime.pow_left 2 ((Nat.coprime_primes hp.out hx.out).2 hxp.symm)

/-- Lemma F of TEXT I: if `p ~/ t` and `t` divides the order of a normal `p'`-subgroup, then `G`
has an element whose order is the full `p`-part of `|G|`. -/
theorem lemmaF {G : Type u} [Group G] [Finite G] {p t : ℕ} [hp : Fact p.Prime] [ht : Fact t.Prime]
    (hp2 : p ≠ 2) (htp : t ≠ p) (R : Subgroup G) [R.Normal] (hpR : ¬ p ∣ Nat.card R)
    (htR : t ∣ Nat.card R) (npt : Nonadjacent G p t) :
    ∃ g : G, orderOf g = p ^ (Nat.card G).factorization p := by
  obtain ⟨T⟩ : Nonempty (Sylow t R) := inferInstance
  let U := (T : Subgroup R).map R.subtype
  let N := Subgroup.normalizer (U : Set G)
  have hsup : N ⊔ R = ⊤ := T.normalizer_sup_eq_top
  let f : N →* G ⧸ R := (QuotientGroup.mk' R).comp (Subgroup.subtype _)
  have hf : Function.Surjective f := by
    rw [← MonoidHom.range_eq_top, MonoidHom.range_comp, Subgroup.range_subtype]
    have h1 := congrArg (Subgroup.map (QuotientGroup.mk' R)) hsup
    rw [Subgroup.map_sup, QuotientGroup.map_mk'_self, sup_bot_eq,
      Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective R)] at h1
    exact h1
  -- the full `p`-part of `|G|` divides `|N|`
  have hdvd : p ^ (Nat.card G).factorization p ∣ Nat.card N := by
    refine dvd_trans ?_ (Subgroup.card_dvd_of_surjective hf)
    have h1 := Nat.ordProj_dvd (Nat.card G) p
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup R] at h1 ⊢
    exact (Nat.Coprime.pow_left _
      ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hpR)).dvd_of_dvd_mul_right h1
  obtain ⟨P, hP⟩ := Sylow.exists_subgroup_card_pow_prime p hdvd
  have hPp : IsPGroup p (P.map N.subtype) := (IsPGroup.of_card hP).map _
  have hU : U ≠ ⊥ := by
    rw [Ne, Subgroup.map_eq_bot_iff_of_injective _ R.subtype_injective]
    exact T.ne_bot_of_dvd_card htR
  have hUt : IsPGroup t U := T.isPGroup.map _
  have hcyc : IsCyclic (P.map N.subtype) := by
    refine isCyclic_of_fixedPointFree hp2 _ U hPp hU
      (fun h ↦ htp (prime_dvd_pGroup ht.out hp.out hUt h).symm) ?_ fun y hy hy1 r hr hc ↦ ?_
    · rintro _ ⟨y, -, rfl⟩ r hr
      exact (Subgroup.mem_normalizer_iff.1 y.property r).1 hr
    · obtain ⟨i, hi⟩ := hUt ⟨r, hr⟩
      obtain ⟨j, hj⟩ := hPp ⟨y, hy⟩
      exact npt.symm.eq_one_of_commute ht.out hp.out htp (i := i) (j := j)
        (by simpa using congrArg Subtype.val hi) (by simpa using congrArg Subtype.val hj) hy1
        hc.symm
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := P.map N.subtype)
  refine ⟨g, ?_⟩
  rw [Subgroup.orderOf_coe, hg, Subgroup.card_map_of_injective N.subtype_injective, hP]

end Kourovka.Item4
