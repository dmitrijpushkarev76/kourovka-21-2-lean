import KourovkaLean.TrackA.TitsCore
import KourovkaLean.TrackA.TitsMain
import TauCeti.GroupTheory.SpecificGroups.CFSG.Assembly.LieType

/-!
# Vol. II, Part I: Lemma I.7 and Theorem R2
-/

namespace Kourovka.Blueprint

open Allowed Subgroup TauCeti

/-! ### The comparison of the Tits group with `²F₄(q)` -/

open F4ShortRoot.PrimeField in
theorem isogeny_transport (c c' : ℕ) [Fact c.Prime] [Fact c'.Prime] (h : c = c')
    (i : Algebra (ZMod 2) (AlgebraicClosure (ZMod c)))
    (i' : Algebra (ZMod 2) (AlgebraicClosure (ZMod c'))) :
    ∃ e : points (AlgebraicClosure (ZMod c)) ≃* points (AlgebraicClosure (ZMod c')),
      ∀ g, e (specialIsogeny _ g) = specialIsogeny _ (e g) := by
  subst h
  obtain rfl := Subsingleton.elim i i'
  exact ⟨MulEquiv.refl _, fun _ ↦ rfl⟩

/-- The ambient group of the Tits group with the map `F^(2m+1)` is that of `²F₄(2^(2m+1))`. -/
theorem tits_bridge (ht : LieTypeIndex.tits.Valid) (m : ℕ) (hm : (LieTypeIndex.reeF4 m).Valid) :
    ∃ e : ValidLieTypeIndex.AmbientGroup ⟨_, ht⟩ ≃* ValidLieTypeIndex.AmbientGroup ⟨_, hm⟩,
      ∀ g, e ((⇑(ValidLieTypeIndex.steinberg ⟨_, ht⟩))^[2 * m + 1] g) =
        ValidLieTypeIndex.steinberg ⟨_, hm⟩ (e g) := by
  letI i1 : Algebra (ZMod 2) (AlgebraicClosure (ZMod LieTypeIndex.tits.characteristic)) :=
    TitsLieIndex.algebraZModTwo ⟨⟨_, ht⟩, by simp⟩
  letI i2 : Algebra (ZMod 2) (AlgebraicClosure (ZMod (LieTypeIndex.reeF4 m).characteristic)) :=
    ReeF4LieIndex.algebraZModTwo ⟨⟨_, hm⟩, by simp⟩
  obtain ⟨e, he⟩ := isogeny_transport (LieTypeIndex.tits.characteristic)
    ((LieTypeIndex.reeF4 m).characteristic)
    (by simp) (TitsLieIndex.algebraZModTwo ⟨⟨_, ht⟩, by simp⟩)
    (ReeF4LieIndex.algebraZModTwo ⟨⟨_, hm⟩, by simp⟩)
  refine ⟨e, fun g ↦ ?_⟩
  rw [ValidLieTypeIndex.steinberg_tits, ValidLieTypeIndex.steinberg_reeF4, TitsLieIndex.steinberg_def,
    ReeF4LieIndex.steinberg_def, ReeF4LieIndex.halfFrobenius_def]
  have hx : ValidLieTypeIndex.fieldExponent ⟨_, hm⟩ = 2 * m + 1 := LieTypeIndex.fieldExponent_reeF4 m
  have key : ∀ (k : ℕ) (g), e ((⇑(F4ShortRoot.PrimeField.specialIsogeny _))^[k] g) =
      (⇑(F4ShortRoot.PrimeField.specialIsogeny _))^[k] (e g) := fun k ↦ by
    induction k with
    | zero => intro g; rfl
    | succ k ih => intro g; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, he]
  refine (key _ g).trans ?_
  rw [hx]
  exact (congrFun (Monoid.End.coe_pow _ _ _) _).symm

/-- `|X^F|` if `d = 1`. -/
theorem card_fixedPoints (h2 : Ext_Orders) (h3 : Ext_Quasisimple) (d : ValidLieTypeIndex)
    (h : d.val ≠ .tits) (hd : diagNumber d.val = 1) : Nat.card d.FixedPoints = lieOrder d.val := by
  obtain ⟨a, b⟩ := h3 d h
  rw [hd] at b
  rw [← h2 d]
  let e : commutator d.FixedPoints ≃* d.FixedPoints := (MulEquiv.subgroupCongr a).trans topEquiv
  have hc : center (commutator d.FixedPoints) = ⊥ := by
    rw [← Subgroup.card_eq_one, ← b]; exact Nat.card_congr (Subgroup.centerCongr e).toEquiv
  have e2 : (commutator d.FixedPoints ⧸ center (commutator d.FixedPoints)) ≃*
      commutator d.FixedPoints :=
    (QuotientGroup.quotientMulEquivOfEq hc).trans QuotientGroup.quotientBot
  exact Nat.card_congr (e2.trans e).symm.toEquiv

/-! ### From `X^F` to the Tits group -/

/-- If elements `y ≠ 1` of 13-power order in `Q` have centralizers of order 13, then `D/Z(D)` has
self-centralizing elements of order 13, for `D ≤ Q`. -/
theorem quotient_13 {Q : Type*} [Group Q] [Finite Q] (D : Subgroup Q)
    (h : ∀ (y : Q) (j : ℕ), y ^ 13 ^ j = 1 → y ≠ 1 → Nat.card (centralizer {y}) = 13)
    (x : D ⧸ center D) (hx : orderOf x = 13) : centralizer {x} = zpowers x := by
  have h13 : Nat.Prime 13 := by norm_num
  have hx1 : x ≠ 1 := by rintro rfl; rw [orderOf_one] at hx; norm_num at hx
  obtain ⟨y₀, hy₀⟩ := QuotientGroup.mk_surjective x
  obtain ⟨a, m, hm, hn⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos y₀).ne' 13 (by norm_num)
  obtain ⟨e, he⟩ : ∃ e, m * e % 13 = 1 := by
    obtain ⟨e, -, he⟩ := Nat.exists_mul_mod_eq_one_of_coprime
      ((Nat.Prime.coprime_iff_not_dvd h13).2 hm).symm (by norm_num)
    exact ⟨e, he⟩
  set y := y₀ ^ (m * e) with hy
  have hyx : (y : D ⧸ center D) = x := by
    rw [hy, QuotientGroup.mk_pow, hy₀, ← pow_mod_orderOf, hx, he, pow_one]
  have hy1 : (y : Q) ≠ 1 := by
    intro h1
    have : y = 1 := Subtype.ext h1
    rw [this, QuotientGroup.mk_one] at hyx
    exact hx1 hyx.symm
  have hyp : y ^ 13 ^ a = 1 := by
    rw [hy, ← pow_mul, show m * e * 13 ^ a = 13 ^ a * m * e by ring, ← hn, pow_mul,
      pow_orderOf_eq_one, one_pow]
  have hC := h y a (by exact_mod_cast congrArg (Subtype.val : D → Q) hyp) hy1
  have hle : ∀ w : Q, w ∈ centralizer {(y : Q)} → zpowers w ≤ centralizer {(y : Q)} :=
    fun w hw ↦ zpowers_le.2 hw
  -- each nontrivial element of `C(y)` generates it
  have gen : ∀ w : Q, w ∈ centralizer {(y : Q)} → w ≠ 1 → zpowers w = centralizer {(y : Q)} := by
    intro w hw hw1
    refine eq_of_le_of_card_ge (hle w hw) ?_
    have h1 := card_dvd_of_le (hle w hw)
    rw [hC, Nat.card_zpowers] at h1
    rw [hC, Nat.card_zpowers]
    exact ((Nat.dvd_prime h13).1 h1).elim (fun h ↦ absurd (orderOf_eq_one_iff.1 h) hw1)
      fun h ↦ h.symm.le
  have hyC : (y : Q) ∈ centralizer {(y : Q)} := mem_centralizer_singleton_iff.2 rfl
  have hZ : ∀ z ∈ center D, z = 1 := by
    intro z hz
    by_contra hz1
    have hzC : (z : Q) ∈ centralizer {(y : Q)} := mem_centralizer_singleton_iff.2
      (congrArg (Subtype.val : D → Q) (mem_center_iff.1 hz y)).symm
    have h1 : (y : Q) ∈ zpowers (z : Q) := by
      rw [gen z hzC fun h ↦ hz1 (Subtype.ext h)]; exact hyC
    obtain ⟨i, hi⟩ := mem_zpowers_iff.1 h1
    have h2 : y = z ^ i := Subtype.ext (by rw [← hi]; simp)
    apply hx1
    rw [← hyx, QuotientGroup.eq_one_iff, h2]
    exact (center D).zpow_mem hz i
  refine le_antisymm (fun g hg ↦ ?_) (zpowers_le.2 (mem_centralizer_singleton_iff.2 rfl))
  obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective g
  have h1 : ((g₀ * y : D) : D ⧸ center D) = ((y * g₀ : D) : D ⧸ center D) := by
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, hyx]
    exact mem_centralizer_singleton_iff.1 hg
  have h2 := hZ _ (QuotientGroup.eq.1 h1)
  have h3 : g₀ * y = y * g₀ := inv_mul_eq_one.1 h2
  have h4 : (g₀ : Q) ∈ zpowers (y : Q) := by
    rw [gen y hyC hy1]
    exact mem_centralizer_singleton_iff.2 (congrArg (Subtype.val : D → Q) h3)
  obtain ⟨i, hi⟩ := mem_zpowers_iff.1 h4
  have h5 : g₀ = y ^ i := Subtype.ext (by rw [← hi]; simp)
  refine mem_zpowers_iff.2 ⟨i, ?_⟩
  rw [h5, QuotientGroup.mk_zpow, hyx]

/-- `|C(y)| = 13` in `X^F = ²F₄(2)`. -/
theorem fixedPoints_13 (hO : Ext_Orders) (hQ : Ext_Quasisimple) (hL : Ext_LangSteinberg)
    (hU : Ext_UnipotentCount) (hTC : Ext_TorusCount) (hTP : Ext_TorusParametrization)
    (hTO : Ext_TorusOrder) (hCC : Ext_ConnectedCentralizers) (ht : LieTypeIndex.tits.Valid)
    (d : ValidLieTypeIndex) (hd : d = ⟨.tits, ht⟩) (y : d.FixedPoints) (j : ℕ) (hyj : y ^ 13 ^ j = 1) (hy1 : y ≠ 1) :
    Nat.card (centralizer {y}) = 13 := by
  obtain ⟨N, ι, hinj, hfrob, ⟨F, hF, hFι⟩, hss⟩ := hCC d
  haveI : Fact d.val.characteristic.Prime := ⟨d.val.characteristic_prime⟩
  have hp2 : d.val.characteristic = 2 := by simp [hd]
  have hFr : ∀ g, frobGL 1 (ι g) = ι (d.primeFrobenius g) := by
    intro g
    refine Units.ext (Matrix.ext fun i j ↦ ?_)
    rw [frobGL_apply, pow_one]; exact (hfrob g i j).symm
  have hFs : ∀ g, F ⟨ι g, g, rfl⟩ = ⟨ι (d.steinberg g), _, rfl⟩ := fun g ↦ Subtype.ext (hFι g)
  have hfr : ∀ g ∈ ι.range, frobGL 1 g ∈ ι.range := by
    rintro _ ⟨g, rfl⟩; exact ⟨_, (hFr g).symm⟩
  have hF2 : ∀ x : ι.range, ((F (F x) : ι.range) : GL (Fin N) d.Closure) =
      frobGL 1 (x : GL (Fin N) d.Closure) := by
    rintro ⟨_, g, rfl⟩
    rw [hFs, hFs, hFr]
    refine congrArg ι ?_
    subst hd
    rw [ValidLieTypeIndex.steinberg_steinberg_of_usesHalfFrobenius _ (by simp),
      ValidLieTypeIndex.frobenius_tits, ValidLieTypeIndex.primeFrobenius_tits]
  have hiter : ∀ (n : ℕ) (g : d.AmbientGroup), iter F n ⟨ι g, g, rfl⟩ =
      ⟨ι ((⇑d.steinberg)^[n] g), _, rfl⟩ := by
    intro n
    induction n with
    | zero => intro g; rfl
    | succ n ih =>
      intro g
      change F (iter F n _) = _
      rw [ih, hFs]
      exact Subtype.ext (by rw [Function.iterate_succ_apply'])
  -- the order of `²F₄(32)`
  have h5 : Nat.card (fixedPts (iter F 5)) = lieOrder (.reeF4 2) := by
    have hm : (LieTypeIndex.reeF4 2).Valid := by simp [LieTypeIndex.valid_iff]
    obtain ⟨e, he⟩ : ∃ e : d.AmbientGroup ≃* ValidLieTypeIndex.AmbientGroup ⟨_, hm⟩,
        ∀ g, e ((⇑d.steinberg)^[5] g) = ValidLieTypeIndex.steinberg ⟨_, hm⟩ (e g) := by
      subst hd; exact tits_bridge ht 2 hm
    rw [← card_fixedPoints hO hQ ⟨_, hm⟩ (by simp) rfl]
    refine (Nat.card_congr ?_).symm
    refine Equiv.ofBijective (fun g ↦ ⟨⟨ι (e.symm g.1), _, rfl⟩, ?_⟩) ⟨fun a b hab ↦ ?_, ?_⟩
    · change iter F 5 _ = _
      rw [hiter]
      refine Subtype.ext (congrArg ι (e.injective ?_))
      have h1 := he (e.symm g.1)
      rw [e.apply_symm_apply] at h1 ⊢
      exact h1.trans g.2
    · have h1 := hinj (congrArg (fun z : fixedPts (iter F 5) ↦
        ((z : ι.range) : GL (Fin N) d.Closure)) hab)
      exact Subtype.ext (e.symm.injective h1)
    · rintro ⟨⟨_, g, rfl⟩, hg⟩
      have h1 : (⇑d.steinberg)^[5] g = g := by
        have h2 : iter F 5 ⟨ι g, g, rfl⟩ = ⟨ι g, g, rfl⟩ := hg
        rw [hiter] at h2
        exact hinj (congrArg Subtype.val h2)
      refine ⟨⟨e g, ?_⟩, ?_⟩
      · change ValidLieTypeIndex.steinberg _ (e g) = e g
        rw [← he g]; exact congrArg e h1
      · exact Subtype.ext (Subtype.ext (congrArg ι (e.symm_apply_apply g)))
  let y' : ι.range := ⟨ι y, y, rfl⟩
  have key := card_centralizer_13 hL hU hTC hTP hTO hp2 hF hss hfr hF2 h5 (y := y')
    (by rw [hFs]; exact Subtype.ext (congrArg ι y.2)) (j := j)
    (Subtype.ext (by
      change ι y ^ 13 ^ j = 1
      rw [← map_pow]
      have h1 : (y : d.AmbientGroup) ^ 13 ^ j = 1 := congrArg Subtype.val hyj
      rw [h1, map_one]))
    (fun h ↦ hy1 (Subtype.ext (hinj ((congrArg Subtype.val h).trans (map_one ι).symm))))
  rw [← key]
  refine Nat.card_congr (Equiv.ofBijective (fun g ↦ ⟨⟨ι (g : d.FixedPoints), _, rfl⟩, ?_, ?_⟩)
    ⟨fun a b hab ↦ ?_, ?_⟩)
  · change F _ = _
    rw [hFs]; exact Subtype.ext (congrArg ι (g : d.FixedPoints).2)
  · refine mem_centralizer_singleton_iff.2 (Subtype.ext ?_)
    have h1 := congrArg (Subtype.val : d.FixedPoints → d.AmbientGroup)
      (mem_centralizer_singleton_iff.1 g.2)
    change ι _ * ι _ = ι _ * ι _
    rw [← map_mul, ← map_mul]; exact congrArg ι h1
  · have h1 := hinj (congrArg (fun z : ↥(fixedPts F ⊓ centralizer {y'}) ↦
      ((z : ι.range) : GL (Fin N) d.Closure)) hab)
    exact Subtype.ext (Subtype.ext h1)
  · rintro ⟨⟨_, g, rfl⟩, hg1, hg2⟩
    have h1 : d.steinberg g = g := by
      have h2 : F ⟨ι g, g, rfl⟩ = ⟨ι g, g, rfl⟩ := hg1
      rw [hFs] at h2
      exact hinj (congrArg Subtype.val h2)
    refine ⟨⟨⟨g, h1⟩, mem_centralizer_singleton_iff.2 (Subtype.ext (hinj ?_))⟩, rfl⟩
    have h2 := congrArg (Subtype.val : ι.range → GL (Fin N) d.Closure)
      (mem_centralizer_singleton_iff.1 hg2)
    change ι (g * y) = ι (y * g)
    rw [map_mul, map_mul]; exact h2

/-- **Lemma I.7.** -/
theorem lemma_I7 : Lemma_I7 := by
  rintro hO hQ hL hU hTC hTP hTO hCC ⟨d, hv⟩ hd
  dsimp only at hd
  subst hd
  have key : ∀ x : ValidLieTypeIndex.Group ⟨.tits, hv⟩, orderOf x = 13 →
      centralizer {x} = zpowers x := fun x hx ↦
    quotient_13 _ (fixedPoints_13 hO hQ hL hU hTC hTP hTO hCC hv _ rfl) x hx
  refine ⟨key, fun y hy ↦ ?_⟩
  haveI := finite_tits hO ⟨.tits, hv⟩ rfl
  have h1 : orderOf (y ^ (orderOf y / 13)) = 13 := orderOf_pow_orderOf_div (orderOf_pos y).ne' hy
  have h2 : y ∈ centralizer {y ^ (orderOf y / 13)} :=
    mem_centralizer_singleton_iff.2 ((Commute.refl y).pow_right _)
  rw [key _ h1] at h2
  have h3 := orderOf_dvd_of_mem_zpowers h2
  rw [h1] at h3
  exact Nat.dvd_antisymm h3 hy

/-- **Theorem R2.** -/
theorem theorem_R2 : Theorem_R2 := theorem_R2_of lemma_I7

end Kourovka.Blueprint
