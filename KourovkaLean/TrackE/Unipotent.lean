import KourovkaLean.Blueprint.LinksOdd
import KourovkaLean.TrackA.TorusFrob
import TauCeti.GroupTheory.DerivedCentralQuotient

/-!
# `Lie_unipotent`
-/

namespace Kourovka.Blueprint

open Allowed Subgroup TauCeti

namespace TrackE

theorem not_dvd_sub {p Q k : ℕ} (hp : p.Prime) (hQ : p ∣ Q) (hQ0 : 0 < Q) (hk : k ≠ 0) :
    ¬ p ∣ Q ^ k - 1 := by
  intro h
  have h1 : p ∣ Q ^ k := hQ.trans (dvd_pow_self Q hk)
  have h2 : 1 ≤ Q ^ k := Nat.one_le_pow _ _ hQ0
  have := (Nat.dvd_sub h1 h)
  rw [Nat.sub_sub_self h2] at this
  exact hp.one_lt.ne' (Nat.dvd_one.1 this)

theorem not_dvd_add {p Q k : ℕ} (hp : p.Prime) (hQ : p ∣ Q) (hk : k ≠ 0) : ¬ p ∣ Q ^ k + 1 := by
  intro h
  have h1 : p ∣ Q ^ k := hQ.trans (dvd_pow_self Q hk)
  exact hp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right h1).1 h))

/-- The characteristic does not divide `d`. -/
theorem char_not_dvd_diag (d : ValidLieTypeIndex) : ¬ d.val.characteristic ∣ diagNumber d.val := by
  obtain ⟨d, hv⟩ := d
  have hr := (LieTypeIndex.inStandardRange_iff _).1 ((LieTypeIndex.valid_iff _).1 hv).1
  have hq : ∀ q : PrimePower, q.p ∣ q.card ∧ 0 < q.card := fun q ↦ by
    rw [PrimePower.card_def]
    exact ⟨dvd_pow_self _ q.exponent_pos.ne', pow_pos q.prime_p.pos _⟩
  have h1 : ∀ (q : PrimePower) (a : ℕ), ¬ q.p ∣ Nat.gcd a (q.card - 1) := fun q a h ↦
    not_dvd_sub (k := 1) q.prime_p (hq q).1 (hq q).2 one_ne_zero (by
      rw [pow_one]; exact h.trans (Nat.gcd_dvd_right _ _))
  have h2 : ∀ (q : PrimePower) (a : ℕ), ¬ q.p ∣ Nat.gcd a (q.card + 1) := fun q a h ↦
    not_dvd_add (k := 1) q.prime_p (hq q).1 one_ne_zero (by
      rw [pow_one]; exact h.trans (Nat.gcd_dvd_right _ _))
  have h3 : ∀ q : PrimePower, ¬ q.p ∣ 1 := fun q h ↦ q.prime_p.one_lt.ne' (Nat.dvd_one.1 h)
  dsimp only
  cases d with
  | A n q => exact h1 q _
  | twistedA n q => exact h2 q _
  | B n q => exact h1 q _
  | C n q => exact h1 q _
  | D n q =>
    have : 4 ≤ n := by simpa using hr
    exact fun h ↦ not_dvd_sub (k := n) q.prime_p (hq q).1 (hq q).2 (by omega)
      (h.trans (Nat.gcd_dvd_right _ _))
  | twistedD n q =>
    have : 4 ≤ n := by simpa using hr
    exact fun h ↦ not_dvd_add (k := n) q.prime_p (hq q).1 (by omega) (h.trans (Nat.gcd_dvd_right _ _))
  | E6 q => exact h1 q _
  | twistedE6 q => exact h2 q _
  | E7 q => exact h1 q _
  | E8 q => exact h3 q
  | F4 q => exact h3 q
  | G2 q => exact h3 q
  | trialityD4 q => exact h3 q
  | suzuki m => simp [diagNumber]
  | reeG2 m => simp [diagNumber]
  | reeF4 m => simp [diagNumber]
  | tits => simp [diagNumber]

theorem isPiElt_iff {X : Type} [Group X] [Finite X] {p : ℕ} (hp : p.Prime) (x : X) :
    IsPiElt {p} x ↔ ∃ a, x ^ p ^ a = 1 := by
  constructor
  · intro h
    have h1 := Nat.eq_prime_pow_of_unique_prime_dvd (orderOf_pos x).ne' (fun hd hdd ↦ h _ hd hdd)
    exact ⟨_, by rw [← h1]; exact pow_orderOf_eq_one x⟩
  · rintro ⟨a, ha⟩ r hr hd
    exact (Nat.prime_dvd_prime_iff_eq hr hp).1
      (hr.dvd_of_dvd_pow (hd.trans (orderOf_dvd_of_pow_eq_one ha)))

/-- A central quotient by a `p'`-group has the same number of `p`-elements. -/
theorem card_pElts {H : Type} [Group H] [Finite H] {p : ℕ} (hp : p.Prime) (Z : Subgroup H) [Z.Normal]
    (hZ : Z ≤ center H) (hpZ : ¬ p ∣ Nat.card Z) :
    Nat.card {h : H // ∃ a, h ^ p ^ a = 1} = Nat.card {x : H ⧸ Z // ∃ a, x ^ p ^ a = 1} := by
  have hz1 : ∀ z ∈ Z, ∀ a, z ^ p ^ a = 1 → z = 1 := by
    intro z hz a ha
    have h1 := orderOf_dvd_of_pow_eq_one ha
    have h2 : orderOf z ∣ Nat.card Z := orderOf_dvd_natCard Z hz
    have h3 : (p ^ a).Coprime (Nat.card Z) := ((Nat.Prime.coprime_iff_not_dvd hp).2 hpZ).pow_left a
    exact orderOf_eq_one_iff.1 (Nat.dvd_one.1 (h3 ▸ Nat.dvd_gcd h1 h2))
  refine Nat.card_congr (Equiv.ofBijective
    (fun h ↦ ⟨QuotientGroup.mk h.1, h.2.imp fun a ha ↦ by rw [← QuotientGroup.mk_pow, ha]; rfl⟩) ⟨?_, ?_⟩)
  · rintro ⟨h, a, ha⟩ ⟨h', b, hb⟩ hab
    have h1 : (QuotientGroup.mk h : H ⧸ Z) = QuotientGroup.mk h' := congrArg Subtype.val hab
    rw [QuotientGroup.eq] at h1
    refine Subtype.ext ?_
    have hc : Commute h⁻¹ h' := by
      have h2 := mem_center_iff.1 (hZ h1)
      have h3 := h2 h
      rw [← mul_assoc, mul_inv_cancel, one_mul] at h3
      change h⁻¹ * h' = h' * h⁻¹
      calc h⁻¹ * h' = h⁻¹ * h' * h * h⁻¹ := by group
        _ = h' * h⁻¹ := by rw [← h3]
    have h4 : (h⁻¹ * h') ^ p ^ (a + b) = 1 := by
      rw [hc.mul_pow, inv_pow, pow_add, pow_mul, ha, one_pow, inv_one, one_mul, mul_comm (p ^ a),
        pow_mul, hb, one_pow]
    exact (inv_mul_eq_one.1 (hz1 _ h1 _ h4))
  · rintro ⟨x, a, ha⟩
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, m, hm, hn⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos y).ne' p hp.ne_one
    have hcop : m.Coprime (p ^ (a + 1)) :=
      (((Nat.Prime.coprime_iff_not_dvd hp).2 hm).pow_left (a + 1)).symm
    have h1p : 1 < p ^ (a + 1) := Nat.one_lt_pow (by omega) hp.one_lt
    obtain ⟨e, -, he⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop h1p
    have ha' : (QuotientGroup.mk y : H ⧸ Z) ^ p ^ (a + 1) = 1 := by
      rw [pow_succ, pow_mul, ha, one_pow]
    refine ⟨⟨y ^ (m * e), b, ?_⟩, Subtype.ext ?_⟩
    · rw [← pow_mul, show m * e * p ^ b = p ^ b * m * e by ring, ← hn, pow_mul, pow_orderOf_eq_one,
        one_pow]
    · change (QuotientGroup.mk (y ^ (m * e)) : H ⧸ Z) = QuotientGroup.mk y
      rw [QuotientGroup.mk_pow]
      have h1 : m * e ≡ 1 [MOD orderOf (QuotientGroup.mk y : H ⧸ Z)] :=
        Nat.ModEq.of_dvd (orderOf_dvd_of_pow_eq_one ha') (by
          rw [Nat.ModEq, he, Nat.mod_eq_of_lt h1p])
      conv_rhs => rw [← pow_one (QuotientGroup.mk y : H ⧸ Z)]
      exact pow_eq_pow_iff_modEq.2 h1

/-- Unipotent matrices are the elements of `p`-power order. -/
theorem isUnip_iff {p : ℕ} [Fact p.Prime] {N : ℕ} (g : GL (Fin N) (AlgebraicClosure (ZMod p))) :
    IsUnip g ↔ ∃ a, g ^ p ^ a = 1 := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, Units.ext ?_⟩
    rcases isEmpty_or_nonempty (Fin N) with h | h
    · exact Matrix.ext fun i ↦ isEmptyElim i
    have h1 := sub_pow_char_pow_of_commute p n (Commute.one_right
      (g : Matrix (Fin N) (Fin N) (AlgebraicClosure (ZMod p))))
    have h2 : n ≤ p ^ n := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
    rw [one_pow, ← Nat.add_sub_cancel' h2, pow_add, hn, zero_mul, Nat.add_sub_cancel' h2] at h1
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    exact (sub_eq_zero.1 h1.symm)
  · rintro ⟨a, ha⟩
    exact unip_of_pow g ha

end TrackE

theorem lie_unipotent : Lie_unipotent := by
  intro hU hC hQ d hd
  haveI : Fact d.val.characteristic.Prime := ⟨d.val.characteristic_prime⟩
  have hp : d.val.characteristic.Prime := Fact.out
  haveI : Finite d.Group := d.finite
  obtain ⟨N, ι, hinj, -, ⟨F, hF, hFι⟩, hss⟩ := hC d
  have hFs : ∀ g, F ⟨ι g, g, rfl⟩ = ⟨ι (d.steinberg g), _, rfl⟩ := fun g ↦ Subtype.ext (hFι g)
  have hred : IsConnReductive ι.range := by
    have h1 := (hss 1 ι.range.one_mem (semisimple_of_pow (n := 1) (p := d.val.characteristic)
      hp.not_dvd_one 1 (one_pow 1))).1
    have h2 : centralizer {(1 : GL (Fin N) d.Closure)} = ⊤ := by
      ext x; simp [mem_centralizer_singleton_iff]
    rwa [h2, top_inf_eq] at h1
  have key := hU d.val.characteristic N ι.range F hred hF
  let e : d.FixedPoints ≃ fixedPts F := Equiv.ofBijective
    (fun g ↦ ⟨⟨ι g.1, _, rfl⟩, by
      change F _ = _
      rw [hFs]; exact Subtype.ext (congrArg ι g.2)⟩) ⟨fun a b hab ↦ Subtype.ext (hinj (congrArg
        (fun z : fixedPts F ↦ ((z : ι.range) : GL (Fin N) d.Closure)) hab)), by
      rintro ⟨⟨_, g, rfl⟩, hg⟩
      have h2 : F ⟨ι g, g, rfl⟩ = ⟨ι g, g, rfl⟩ := hg
      rw [hFs] at h2
      exact ⟨⟨g, hinj (congrArg Subtype.val h2)⟩, rfl⟩⟩
  haveI : Finite (fixedPts F) := finite_fixedPts hF
  haveI : Finite d.FixedPoints := Finite.of_equiv _ e.symm
  have h1 : Nat.card {g : fixedPts F // IsUnip ((g : ι.range) : GL (Fin N) d.Closure)} =
      Nat.card {g : d.FixedPoints // ∃ a, g ^ d.val.characteristic ^ a = 1} := by
    refine (Nat.card_congr (e.subtypeEquiv fun g ↦ ?_)).symm
    change _ ↔ IsUnip (ι g.1)
    rw [TrackE.isUnip_iff]
    refine exists_congr fun a ↦ ?_
    rw [← map_pow, map_eq_one_iff ι hinj]
    exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩
  rw [h1, ← Nat.card_congr e] at key
  obtain ⟨hperf, hcard⟩ := hQ d hd
  have hpZ : ¬ d.val.characteristic ∣ Nat.card (center d.FixedPoints) := by
    rw [hcard]; exact TrackE.char_not_dvd_diag d
  rw [TrackE.card_pElts hp (center d.FixedPoints) le_rfl hpZ] at key
  haveI : Group.IsPerfect d.FixedPoints := ⟨hperf⟩
  let E : d.Group ≃* d.FixedPoints ⧸ center d.FixedPoints := DerivedCentralQuotient.mulEquivQuotientCenter
  have h2 : Nat.card {x : d.Group // IsPiElt {d.val.characteristic} x} =
      Nat.card {x : d.FixedPoints ⧸ center d.FixedPoints // ∃ a, x ^ d.val.characteristic ^ a = 1} := by
    refine Nat.card_congr (E.toEquiv.subtypeEquiv fun x ↦ ?_)
    rw [TrackE.isPiElt_iff hp]
    refine exists_congr fun a ↦ ?_
    change _ ↔ (E x) ^ _ = 1
    rw [← map_pow, map_eq_one_iff E E.injective]
  have h3 : (Nat.card d.FixedPoints).factorization d.val.characteristic =
      (Nat.card d.Group).factorization d.val.characteristic := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (center d.FixedPoints),
      ← Nat.card_congr E.toEquiv, Nat.factorization_mul Nat.card_pos.ne' Nat.card_pos.ne',
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hpZ, add_zero]
  rw [h2, key, h3]; rfl

end Kourovka.Blueprint
