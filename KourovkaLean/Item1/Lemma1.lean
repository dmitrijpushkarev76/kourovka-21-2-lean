import KourovkaLean.Item1.Bridge
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Vol. I, TEXT I, Lemma 1, and the statement of Vol. II, Part III, L2

The source passes to a Hall subgroup for the three primes. Here an induction on `|H|` replaces
Hall's theorem. The rest is the source's argument: a Frobenius group `U⟨w⟩` acting on a normal
abelian `r`-subgroup `N`, its partition into `U` and the conjugates of `⟨w⟩ ∖ {1}`, and the sum
over it. `N` is any nontrivial abelian normal `r`-subgroup, instead of `Ω₁(Z(F(H)))`.
-/

universe u

namespace Kourovka

open Finset
open scoped commutatorElement IsMulCommutative

/-- Commuting nontrivial elements, one of `a`-power and one of `b`-power order, make `a` and `b`
adjacent. -/
theorem Nonadjacent.eq_one_of_commute {H : Type u} [Group H] {a b : ℕ} (ha : a.Prime)
    (hb : b.Prime) (hab : a ≠ b) (h : Nonadjacent H a b) {x y : H} {i j : ℕ}
    (hx : x ^ a ^ i = 1) (hy : y ^ b ^ j = 1) (hy1 : y ≠ 1) (hc : Commute x y) : x = 1 := by
  by_contra hx1
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow ha).1 (orderOf_dvd_of_pow_eq_one hx)
  obtain ⟨l, -, hl⟩ := (Nat.dvd_prime_pow hb).1 (orderOf_dvd_of_pow_eq_one hy)
  have hk0 : k ≠ 0 := by rintro rfl; exact hx1 (orderOf_eq_one_iff.1 (by simpa using hk))
  have hl0 : l ≠ 0 := by rintro rfl; exact hy1 (orderOf_eq_one_iff.1 (by simpa using hl))
  have hox : orderOf (x ^ (orderOf x / a)) = a :=
    orderOf_pow_orderOf_div (by rw [hk]; exact (pow_pos ha.pos _).ne')
      (hk ▸ dvd_pow_self a hk0)
  have hoy : orderOf (y ^ (orderOf y / b)) = b :=
    orderOf_pow_orderOf_div (by rw [hl]; exact (pow_pos hb.pos _).ne')
      (hl ▸ dvd_pow_self b hl0)
  refine h ⟨x ^ (orderOf x / a) * y ^ (orderOf y / b), ?_⟩
  rw [(hc.pow_pow _ _).orderOf_mul_eq_mul_orderOf_of_coprime, hox, hoy]
  rw [hox, hoy]
  exact (Nat.coprime_primes ha hb).2 hab

/-- The sum over the partition of the Frobenius group `U⟨w⟩` into `U` and the sets
`y⟨w⟩y⁻¹ ∖ {1}`, `y ∈ U`, written multiplicatively. -/
theorem frobenius_sum {H M : Type u} [Group H] [CommGroup M] (φ : H →* MulAut M)
    (U : Subgroup H) [Finite U] (w : H) (c : ℕ) (hc : 0 < c) (hwc : w ^ c = 1)
    (hw : ∀ u ∈ U, w * u * w⁻¹ ∈ U)
    (hU1 : ∃ u ∈ U, ∀ v, φ u v = v → v = 1) (hw1 : ∀ v, φ w v = v → v = 1)
    (hfree : ∀ i, 0 < i → i < c → ∀ u ∈ U, w ^ i * u = u * w ^ i → u = 1) (v : M) :
    v ^ Nat.card U = 1 := by
  classical
  have := Fintype.ofFinite U
  have S1 : ∀ v, ∏ u : U, φ u v = 1 := by
    intro v
    obtain ⟨u₀, hu₀, h⟩ := hU1
    apply h
    rw [map_prod]
    exact (prod_congr rfl fun u _ ↦ by simp).trans
      (Equiv.prod_comp (Equiv.mulLeft (⟨u₀, hu₀⟩ : U)) fun u : U ↦ φ u v)
  have S2 : ∀ v, ∏ i ∈ range c, φ (w ^ i) v = 1 := by
    intro v
    apply hw1
    have h1 := prod_range_succ (fun i ↦ φ (w ^ i) v) c
    rw [prod_range_succ', hwc, pow_zero] at h1
    rw [map_prod]
    simpa [pow_succ'] using mul_right_cancel h1
  have S3 : ∀ y : H, ∏ i ∈ range c, φ (y * w ^ i * y⁻¹) v = 1 := by
    intro y
    have := congrArg (φ y) (S2 (φ y⁻¹ v))
    rw [map_prod, map_one] at this
    simpa using this
  have hwi : ∀ i : ℕ, ∀ u ∈ U, w ^ i * u * (w ^ i)⁻¹ ∈ U := by
    intro i
    induction i with
    | zero => simp
    | succ n ih =>
      intro u hu
      have := hw _ (ih u hu)
      convert this using 1
      rw [pow_succ']; group
  -- the coset `U w ^ i` consists of the conjugates `y w ^ i y⁻¹`
  have S4 : ∀ i, 0 < i → i < c → ∏ y : U, φ (y * w ^ i * (y : H)⁻¹) v = 1 := by
    intro i h0 h1
    let g : U → U := fun y ↦ ⟨y * (w ^ i * (y : H)⁻¹ * (w ^ i)⁻¹),
      U.mul_mem y.property (hwi i _ (U.inv_mem y.property))⟩
    have hg : Function.Injective g := by
      intro y z hyz
      have h2 : (y : H) * (w ^ i * (y : H)⁻¹ * (w ^ i)⁻¹) = z * (w ^ i * (z : H)⁻¹ * (w ^ i)⁻¹) :=
        congrArg Subtype.val hyz
      have h3 : w ^ i * ((z : H)⁻¹ * y) = ((z : H)⁻¹ * y) * w ^ i := by
        have h4 : (y : H) * w ^ i * (y : H)⁻¹ = z * w ^ i * (z : H)⁻¹ := by
          have := congrArg (· * w ^ i) h2
          simpa [mul_assoc] using this
        calc w ^ i * ((z : H)⁻¹ * y) = (z : H)⁻¹ * (z * w ^ i * (z : H)⁻¹) * y := by group
          _ = _ := by rw [← h4]; group
      have h5 := hfree i h0 h1 _ (U.mul_mem (U.inv_mem z.property) y.property) h3
      exact Subtype.ext (inv_mul_eq_one.1 h5).symm
    have hb : Function.Bijective g := Finite.injective_iff_bijective.1 hg
    have := S1 (φ (w ^ i) v)
    rw [← Equiv.prod_comp (Equiv.ofBijective g hb)] at this
    rw [← this]
    refine prod_congr rfl fun y _ ↦ ?_
    rw [← MulAut.mul_apply, ← map_mul]
    congr 2
    simp [g, mul_assoc]
  have h1 : ∏ y : U, ∏ i ∈ range c, φ (y * w ^ i * (y : H)⁻¹) v = 1 :=
    prod_eq_one fun y _ ↦ S3 y
  rw [prod_comm, prod_eq_single_of_mem 0 (mem_range.2 hc)
    fun i hi h ↦ S4 i (Nat.pos_of_ne_zero h) (mem_range.1 hi)] at h1
  simpa [Nat.card_eq_fintype_card] using h1

/-- A nontrivial finite solvable group has a nontrivial abelian normal `r`-subgroup. -/
theorem exists_normal_pGroup (H : Type u) [Group H] [Finite H] [Group.IsSolvable H]
    [Nontrivial H] : ∃ (r : ℕ) (N : Subgroup H), r.Prime ∧ N.Normal ∧ N ≠ ⊥ ∧ IsPGroup r N ∧
      IsMulCommutative N := by
  classical
  have hs : ∃ n, Subgroup.derivedSeries H n = ⊥ := Group.IsSolvable.solvable
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hs = m + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h ↦ ?_
    have := Nat.find_spec hs
    rw [h, Subgroup.derivedSeries_zero] at this
    exact top_ne_bot this
  let D := Subgroup.derivedSeries H m
  have hD : D ≠ ⊥ := Nat.find_min hs (by omega)
  have hD' : ⁅D, D⁆ = ⊥ := by
    have := Nat.find_spec hs
    rwa [hm, Subgroup.derivedSeries_succ] at this
  have hDn : D.Normal := Subgroup.derivedSeries_normal H m
  have hcomm : IsMulCommutative D := IsMulCommutative.of_setLike_mul_comm fun x hx y hy ↦ by
    have : ⁅x, y⁆ ∈ ⁅D, D⁆ := Subgroup.commutator_mem_commutator hx hy
    rw [hD', Subgroup.mem_bot] at this
    exact commutatorElement_eq_one_iff_mul_comm.1 this
  have hcard : Nat.card D ≠ 1 := fun h ↦ hD (Subgroup.card_eq_one.1 h)
  have hr := Nat.minFac_prime hcard
  have : Fact (Nat.minFac (Nat.card D)).Prime := ⟨hr⟩
  obtain ⟨P⟩ : Nonempty (Sylow (Nat.minFac (Nat.card D)) D) := inferInstance
  have hPn : (P : Subgroup D).Normal := inferInstance
  have : (P : Subgroup D).Characteristic := P.characteristic_of_normal hPn
  refine ⟨_, (P : Subgroup D).map D.subtype, hr, inferInstance, ?_, P.isPGroup.map _, inferInstance⟩
  rw [Ne, Subgroup.map_eq_bot_iff_of_injective _ D.subtype_injective]
  exact P.ne_bot_of_dvd_card (Nat.minFac_dvd _)

/-- Frattini step: if `P` is normal, `p ∣ |P|` and `q ∣ |Y / P|`, then an element of order `q`
normalizes a nontrivial `p`-subgroup. -/
theorem frattini_step {Y : Type u} [Group Y] [Finite Y] (P : Subgroup Y) [P.Normal] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpP : p ∣ Nat.card P) (hqP : q ∣ Nat.card (Y ⧸ P)) :
    ∃ (U : Subgroup Y) (w : Y), U ≠ ⊥ ∧ IsPGroup p U ∧ orderOf w = q ∧
      ∀ u ∈ U, w * u * w⁻¹ ∈ U := by
  have := Fact.mk hp
  have := Fact.mk hq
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
  refine ⟨U, (w : Y), ?_, Q.isPGroup.map _, by rw [Subgroup.orderOf_coe, hw], fun u hu ↦ ?_⟩
  · rw [Ne, Subgroup.map_eq_bot_iff_of_injective _ P.subtype_injective]
    exact Q.ne_bot_of_dvd_card hpP
  · exact (Subgroup.mem_normalizer_iff.1 w.property u).1 hu

/-- `w`, of order `q`, normalizes the nontrivial `p`-subgroup `U`. -/
def NormPair (H : Type u) [Group H] (p q : ℕ) : Prop :=
  ∃ (U : Subgroup H) (w : H), U ≠ ⊥ ∧ IsPGroup p U ∧ orderOf w = q ∧ ∀ u ∈ U, w * u * w⁻¹ ∈ U

/-- A normalizing pair in a quotient by an `r`-group lifts, for `q ≠ p`. -/
theorem NormPair.lift {H : Type u} [Group H] [Finite H] (L : Subgroup H) [L.Normal] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (h : NormPair (H ⧸ L) p q) : NormPair H p q := by
  have := Fact.mk hp
  have := Fact.mk hq
  obtain ⟨U, w', hU, hUp, hw', hn⟩ := h
  obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective L w'
  let π := QuotientGroup.mk' L
  let P := U.comap π
  let Y := Subgroup.normalizer (P : Set H)
  have hPY : P ≤ Y := Subgroup.le_normalizer
  have hwY : w ∈ Y := by
    refine Subgroup.mem_normalizer_fintype fun x hx ↦ ?_
    simpa [P, π] using hn _ hx
  have : (P.subgroupOf Y).Normal := Subgroup.normal_in_normalizer
  have hpP : p ∣ Nat.card (P.subgroupOf Y) := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPY).toEquiv]
    have h1 : p ∣ Nat.card U := by
      obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hUp
      rw [hn]
      refine dvd_pow_self p ?_
      rintro rfl
      exact hU (Subgroup.card_eq_one.1 (by simpa using hn))
    have h2 : P.map π = U := Subgroup.map_comap_eq_self_of_surjective
      (QuotientGroup.mk'_surjective L) U
    exact h1.trans (h2 ▸ Subgroup.card_map_dvd P π)
  have hqP : q ∣ Nat.card (Y ⧸ P.subgroupOf Y) := by
    have h1 : orderOf (QuotientGroup.mk' (P.subgroupOf Y) ⟨w, hwY⟩) = q := by
      refine orderOf_eq_prime ?_ ?_
      · rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
          Subgroup.mem_subgroupOf]
        change π (w ^ q) ∈ U
        rw [map_pow, ← hw', pow_orderOf_eq_one]
        exact U.one_mem
      · rw [Ne, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
        intro (h : π w ∈ U)
        obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.1 hUp ⟨_, h⟩
        rw [Subgroup.orderOf_mk, hw'] at hk
        have : q ∣ p ^ k := hk ▸ dvd_refl q
        exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow this)).symm
    exact h1 ▸ orderOf_dvd_natCard _
  obtain ⟨V, y, hV, hVp, hy, hyn⟩ := frattini_step (P.subgroupOf Y) hp hq hpP hqP
  refine ⟨V.map Y.subtype, y, ?_, hVp.map _, by rw [Subgroup.orderOf_coe, hy], ?_⟩
  · rwa [Ne, Subgroup.map_eq_bot_iff_of_injective _ Y.subtype_injective]
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨_, hyn u hu, by simp⟩

theorem prime_dvd_card_quotient {H : Type u} [Group H] [Finite H] (L : Subgroup H) [L.Normal]
    {r p : ℕ} (hr : r.Prime) (hp : p.Prime) (hpr : p ≠ r) (hL : IsPGroup r L)
    (h : p ∣ Nat.card H) : p ∣ Nat.card (H ⧸ L) := by
  have := Fact.mk hr
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup L] at h
  refine (hp.dvd_mul.1 h).resolve_right fun h1 ↦ ?_
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hL
  rw [hn] at h1
  exact hpr ((Nat.prime_dvd_prime_iff_eq hp hr).1 (hp.dvd_of_dvd_pow h1))

/-- Replaces the passage to a Hall `{p, q}`-subgroup: in a solvable group whose order is
divisible by `p` and `q`, an element of order one of them normalizes a nontrivial subgroup of
order a power of the other. -/
theorem exists_normPair (n : ℕ) : ∀ (H : Type u) [Group H] [Finite H], Group.IsSolvable H →
    Nat.card H = n → ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → p ∣ Nat.card H → q ∣ Nat.card H →
    NormPair H p q ∨ NormPair H q p := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro H _ _ _ hn p q hp hq hpq hpH hqH
  have := Fact.mk hp
  have := Fact.mk hq
  have : Nontrivial H := Finite.one_lt_card_iff_nontrivial.1
    (hp.one_lt.trans_le (Nat.le_of_dvd Nat.card_pos hpH))
  obtain ⟨r, L, hr, hLn, hL, hLr, -⟩ := exists_normal_pGroup H
  by_cases h1 : r = p
  · subst h1
    obtain ⟨w, hw⟩ := exists_prime_orderOf_dvd_card' q hqH
    exact .inl ⟨L, w, hL, hLr, hw, fun u hu ↦ hLn.conj_mem u hu w⟩
  by_cases h2 : r = q
  · subst h2
    obtain ⟨w, hw⟩ := exists_prime_orderOf_dvd_card' p hpH
    exact .inr ⟨L, w, hL, hLr, hw, fun u hu ↦ hLn.conj_mem u hu w⟩
  have hlt : Nat.card (H ⧸ L) < n := by
    rw [← hn, Subgroup.card_eq_card_quotient_mul_card_subgroup L]
    exact lt_mul_of_one_lt_right Nat.card_pos ((Subgroup.one_lt_card_iff_ne_bot L).2 hL)
  rcases ih _ hlt (H ⧸ L) inferInstance rfl p q hp hq hpq
    (prime_dvd_card_quotient L hr hp (Ne.symm h1) hLr hpH)
    (prime_dvd_card_quotient L hr hq (Ne.symm h2) hLr hqH) with h | h
  · exact .inl (h.lift L hp hq hpq)
  · exact .inr (h.lift L hq hp hpq.symm)

/-- The contradiction of Lemma 1: a normalizing pair for `p`, `q` cannot act on a nontrivial
abelian normal `r`-subgroup when `p`, `q`, `r` are pairwise nonadjacent. -/
theorem NormPair.false {H : Type u} [Group H] [Finite H] {p q r : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q)
    (npq : Nonadjacent H p q) (nrp : Nonadjacent H r p) (nrq : Nonadjacent H r q)
    (N : Subgroup H) [N.Normal] [IsMulCommutative N] (hN : N ≠ ⊥) (hNr : IsPGroup r N)
    (h : NormPair H p q) : False := by
  have := Fact.mk hp
  have := Fact.mk hr
  obtain ⟨U, w, hU, hUp, hw, hn⟩ := h
  have hwq : w ^ q = 1 := hw ▸ pow_orderOf_eq_one w
  have hwne : ∀ i, 0 < i → i < q → w ^ i ≠ 1 := fun i h0 h1 ↦
    pow_ne_one_of_lt_orderOf h0.ne' (hw ▸ h1)
  -- an element of `N` commuting with a nontrivial `s`-element is trivial, for `s = p, q`
  have hfix : ∀ (s : ℕ), s.Prime → r ≠ s → Nonadjacent H r s → ∀ (y : H) (j : ℕ),
      y ^ s ^ j = 1 → y ≠ 1 → ∀ v : N, MulAut.conjNormal y v = v → v = 1 := by
    intro s hs hrs hns y j hy hy1 v hv
    obtain ⟨k, hk⟩ := hNr v
    have hk' : (v : H) ^ r ^ k = 1 := by simpa using congrArg Subtype.val hk
    have h1 : y * v * y⁻¹ = v := by simpa using congrArg Subtype.val hv
    exact Subtype.ext (hns.eq_one_of_commute hr hs hrs hk' hy hy1 (mul_inv_eq_iff_eq_mul.1 h1).symm)
  obtain ⟨⟨u₀, hu₀⟩, hu₀1⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hU
  replace hu₀1 : u₀ ≠ 1 := fun h ↦ hu₀1 (Subtype.ext h)
  have hUpow : ∀ u ∈ U, ∃ j, u ^ p ^ j = 1 := fun u hu ↦ by
    obtain ⟨j, hj⟩ := hUp ⟨u, hu⟩
    exact ⟨j, by simpa using congrArg Subtype.val hj⟩
  obtain ⟨v, hv⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hN
  have key := frobenius_sum (MulAut.conjNormal : H →* MulAut N) U w q hq.pos hwq hn
    ⟨u₀, hu₀, by
      obtain ⟨j, hj⟩ := hUpow _ hu₀
      exact hfix p hp hrp nrp _ j hj hu₀1⟩
    (hfix q hq hrq nrq w 1 (by simpa using hwq) (by simpa using hwne 1 one_pos hq.one_lt))
    (fun i h0 h1 u hu hc ↦ by
      obtain ⟨j, hj⟩ := hUpow u hu
      refine npq.eq_one_of_commute hp hq hpq hj (j := 1) ?_ (hwne i h0 h1) (Eq.symm hc)
      rw [pow_one, ← pow_mul, mul_comm, pow_mul, hwq, one_pow]) v
  obtain ⟨k, hk⟩ := hNr v
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.1 hUp
  rw [hm] at key
  have hco : Nat.Coprime (r ^ k) (p ^ m) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes hr hp).2 hrp)
  exact hv (orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes hco
    (orderOf_dvd_of_pow_eq_one hk) (orderOf_dvd_of_pow_eq_one key)))

/-- **Vol. I, TEXT I, Lemma 1.** -/
theorem volI_textI_lemma1 : VolI_TextI_Lemma1.{u} := by
  suffices ∀ (n : ℕ) (H : Type u) [Group H] [Finite H], Group.IsSolvable H → Nat.card H = n →
      ∀ a b c : ℕ, a.Prime → b.Prime → c.Prime → a ≠ b → a ≠ c → b ≠ c →
      a ∣ Nat.card H → b ∣ Nat.card H → c ∣ Nat.card H →
      Nonadjacent H a b → Nonadjacent H a c → Nonadjacent H b c → False by
    rintro H _ _ hs ⟨a, b, c, ⟨ha, hb, hc⟩, ⟨h1, h2, h3⟩, ⟨d1, d2, d3⟩, n1, n2, n3⟩
    exact this _ H hs rfl a b c ha hb hc h1 h2 h3 d1 d2 d3 n1 n2 n3
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro H _ _ hs hn a b c ha hb hc hab hac hbc da db dc nab nac nbc
  have := Fact.mk ha
  have : Nontrivial H := Finite.one_lt_card_iff_nontrivial.1
    (ha.one_lt.trans_le (Nat.le_of_dvd Nat.card_pos da))
  obtain ⟨r, N, hr, hNn, hN, hNr, hNc⟩ := exists_normal_pGroup H
  have main : ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → r ≠ p → r ≠ q → p ∣ Nat.card H →
      q ∣ Nat.card H → Nonadjacent H p q → Nonadjacent H r p → Nonadjacent H r q → False := by
    intro p q hp hq hpq hrp hrq dp dq npq nrp nrq
    rcases exists_normPair _ H hs rfl p q hp hq hpq dp dq with h | h
    · exact h.false hp hq hr hpq hrp hrq npq nrp nrq N hN hNr
    · exact h.false hq hp hr hpq.symm hrq hrp npq.symm nrq nrp N hN hNr
  by_cases h1 : r = a
  · subst h1; exact main b c hb hc hbc hab hac db dc nbc nab nac
  by_cases h2 : r = b
  · subst h2; exact main a c ha hc hac hab.symm hbc da dc nac nab.symm nbc
  by_cases h3 : r = c
  · subst h3; exact main a b ha hb hab hac.symm hbc.symm da db nab nac.symm nbc.symm
  have hlt : Nat.card (H ⧸ N) < n := by
    rw [← hn, Subgroup.card_eq_card_quotient_mul_card_subgroup N]
    exact lt_mul_of_one_lt_right Nat.card_pos ((Subgroup.one_lt_card_iff_ne_bot N).2 hN)
  exact ih _ hlt (H ⧸ N) inferInstance rfl a b c ha hb hc hab hac hbc
    (prime_dvd_card_quotient N hr ha (Ne.symm h1) hNr da)
    (prime_dvd_card_quotient N hr hb (Ne.symm h2) hNr db)
    (prime_dvd_card_quotient N hr hc (Ne.symm h3) hNr dc)
    (nab.quotient N) (nac.quotient N) (nbc.quotient N)

/-- **Vol. II, Part III, L2.** Only the statement: the source's own argument, through (FC), is
not formalized. -/
theorem volII_partIII_L2 : VolII_PartIII_L2.{u} := volI_textI_lemma1

end Kourovka
