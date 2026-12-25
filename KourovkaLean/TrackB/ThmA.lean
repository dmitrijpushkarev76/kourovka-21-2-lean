import KourovkaLean.TrackB.Red
import KourovkaLean.TrackB.Sec4
import KourovkaLean.TrackB.Fin5
import KourovkaLean.TrackB.Six

/-!
# Vol. II, Part III: Theorem A, and 8a
-/

namespace Kourovka.Blueprint

open Allowed Subgroup TauCeti

/-- Sections 4, 5: an almost simple group of the order of `S` is `S`. -/
theorem identify (hC : Ext_CFSG) (hO : Ext_Orders) (hS : Ext_Simple) (hOut : Ext_Out)
    (hZ : Ext_Zsigmondy) (d : ValidLieTypeIndex) (hd : InA d.val ∨ InB d.val) (X : Type) [Group X]
    [Finite X] (hX : TauCeti.IsAlmostSimple X) (hc : Nat.card X = lieOrder d.val)
    (h1 : ∀ u, IsU1 d.val u → u ∣ Nat.card (Subgroup.socle X))
    (h2 : InA d.val → ∀ u, IsU2 d.val u → u ∣ Nat.card (Subgroup.socle X)) :
    Nonempty (X ≃* d.Group) := by
  obtain ⟨hv, hch, ht⟩ := S_valid hd
  have h11 : ∀ q, d.val = .twistedA 4 q → q.card = 2 → 11 ∣ Nat.card (Subgroup.socle X) := by
    intro q hq hq2
    refine h1 11 ⟨by norm_num, by rw [hq]; simp [ordOne], ?_⟩
    haveI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    have hb : ordBase d.val = -2 := by rw [hq]; simp only [ordBase, hq2]; rfl
    have h5 : orderOf ((-2 : ℤ) : ZMod 11) = 5 := orderOf_eq_prime (by decide) (by decide)
    rw [hb, hq]; simp only [ordOne]; exact h5
  obtain ⟨d', hc', ht', ⟨e⟩⟩ := iii_section4 hC hO hS hOut d.val hd X hX (hc ▸ dvd_rfl)
    (by rw [hc]) h11
  obtain ⟨k, hk, hkd⟩ := iii_index hO hS hOut X hX d' ⟨e⟩
  rw [hc] at hk
  have hsoc : Nat.card (Subgroup.socle X) = lieOrder d'.val := by
    rw [← hO d', Nat.card_congr e.toEquiv]
  rw [hsoc] at h1 h2
  have hdd : d'.val = d.val := by
    by_cases h5 : IsFive d.val ∨ ∃ q, d.val = .B 4 q ∧ q.card = 2
    · exact iii_53 d.val d'.val h5 d'.2 hc' ht' k hk hkd h1 h2
    · push_neg at h5
      obtain ⟨a1, a2⟩ := iii_51 hZ d.val d'.val hd h5.1 h5.2 d'.2 hc' ht' k hk hkd h1 h2
      exact iii_52 d.val d'.val hd d'.2 hc' ht' a1 a2 k hk hkd
  have hdd' : d' = d := Subtype.ext hdd
  subst hdd'
  have htop : Subgroup.socle X = ⊤ := by
    refine Subgroup.eq_top_of_card_eq _ ?_
    rw [hsoc, hc]
  exact ⟨(Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr htop.symm)).trans e⟩

theorem iii_TheoremA : III_TheoremA := by
  intro hC hO hS hOut hCA hZ hFT hF d hd G _ hG
  haveI := finite_lie hO d
  haveI := InCl.finite hG
  obtain ⟨-, h1, h2⟩ := iii_Prop1 hO hS hZ hFT hF hCA d hd G hG
  exact identify hC hO hS hOut hZ d (.inl hd) G h1 (hG.1.trans (hO d))
    (fun u hu ↦ h2 u (.inl hu)) fun _ u hu ↦ h2 u (.inr hu)

/-- `y2 ∤ |Out T|` in 8a, for `Sp_{2n}(q)`, `n` even. -/
theorem y2_out {d' : LieTypeIndex} (hv' : d'.Valid) (hc' : d'.characteristic = 2)
    {n f y : ℕ} (hn : 4 ≤ n) (hev : Even n) (hf : 1 ≤ f) (hnf : ¬ (n = 4 ∧ f = 1)) (hy : y.Prime)
    (h5 : 5 ≤ y) (hX : topOne d' = 2 * n * f)
    (ho : (n - 1) * f ≠ 6 → orderOf (2 : ZMod y) = (n - 1) * f)
    (ho' : (n - 1) * f = 6 → y = 7) : ¬ y ∣ lieOut d' := by
  haveI := Fact.mk hy
  obtain ⟨g1, g2⟩ := h1_ge d' hv'
  have ha := fieldExponent_pos d'
  have hX' : topOne d' = d'.fieldExponent * (topIndex d').1 := rfl
  obtain ⟨c, hc⟩ := hev
  have hyo : y % 2 = 1 := by
    rcases hy.eq_two_or_odd with h | h
    · omega
    · exact h
  -- `n = 4, f = 2` if `(n-1) f = 6`
  have h6 : (n - 1) * f = 6 → n = 4 ∧ f = 2 := by
    intro h
    have : n - 1 ≤ 6 := by nlinarith
    have : n = 4 ∨ n = 6 := by omega
    rcases this with rfl | rfl
    · omega
    · omega
  have hyge : (n - 1) * f ≠ 6 → (n - 1) * f + 1 ≤ y := by
    intro h
    have h1 := ho h
    have h0 : (2 : ZMod y) ≠ 0 := by
      intro h2; rw [h2, orderOf_zero] at h1
      have : 0 < (n - 1) * f := Nat.mul_pos (by omega) hf
      omega
    have := Nat.le_of_dvd (by omega) (ZMod.orderOf_dvd_card_sub_one h0)
    omega
  intro h
  rw [lieOut, hy.dvd_mul, hy.dvd_mul] at h
  rcases h with (h | h) | h
  · -- the diagonal part
    obtain ⟨⟨m, q, h1, h2⟩, -⟩ := dvd_of_dvd_diagNumber hy h5 d' h
    have h3 := g2 m q h1
    have h4 := Nat.le_of_dvd (by omega) h2
    have hq : q.p = 2 := by rcases h1 with rfl | rfl <;> simpa using hc'
    have hfe : d'.fieldExponent = q.exponent := by rcases h1 with rfl | rfl <;> simp
    have h5' : orderOf (2 : ZMod y) ∣ q.exponent * 2 := by
      have h6 : y ∣ (2 ^ q.exponent) ^ 2 - 1 := by
        rw [← card_eq_two_pow hq]
        have e := Nat.sq_sub_sq q.card 1
        rw [one_pow] at e
        rw [e]
        rcases h1 with rfl | rfl
        · exact (h.trans (Nat.gcd_dvd_right _ _)).mul_left _
        · exact (h.trans (Nat.gcd_dvd_right _ _)).mul_right _
      exact tab_minus h6
    have h7 : q.exponent * y ≤ 2 * n * f := by
      rw [← hX, hX', hfe]; exact Nat.mul_le_mul_left _ (by omega)
    by_cases hs : (n - 1) * f = 6
    · obtain ⟨rfl, rfl⟩ := h6 hs
      obtain rfl := ho' hs
      rw [ord_seven] at h5'
      have := q.exponent_pos
      omega
    · rw [ho hs] at h5'
      have h8 := Nat.le_of_dvd (by have := q.exponent_pos; omega) h5'
      have h9 := hyge hs
      set o := (n - 1) * f with ho1
      have h10 : 3 * (2 * n * f) ≤ 8 * o := by
        have : 3 * (2 * n) ≤ 8 * (n - 1) := by omega
        calc 3 * (2 * n * f) = 3 * (2 * n) * f := by ring
          _ ≤ 8 * (n - 1) * f := Nat.mul_le_mul_right _ this
          _ = _ := by rw [ho1]; ring
      have h11 : o * (o + 1) ≤ 2 * (q.exponent * y) := by
        calc o * (o + 1) ≤ (q.exponent * 2) * y := Nat.mul_le_mul h8 h9
          _ = _ := by ring
      have h12 : 5 ≤ o := by
        rcases Nat.lt_or_ge n 6 with h | h
        · obtain rfl : n = 4 := by omega
          have : 2 ≤ f := by omega
          rw [ho1]; omega
        · have : 5 * 1 ≤ (n - 1) * f := Nat.mul_le_mul (by omega) hf
          omega
      nlinarith
  · -- the field part
    have h1 := dvd_fieldExponent hy h5 d' h
    have h2 : d'.fieldExponent * 2 ≤ 2 * n * f := by rw [← hX, hX']; exact Nat.mul_le_mul_left _ g1
    by_cases hs : (n - 1) * f = 6
    · obtain ⟨rfl, rfl⟩ := h6 hs
      obtain rfl := ho' hs
      obtain ⟨t, ht⟩ := h1
      rw [hX', ht] at hX
      have : 7 ∣ 16 := ⟨t * (topIndex d').1, by rw [← mul_assoc]; omega⟩
      omega
    · have h9 := hyge hs
      have h3 := Nat.le_of_dvd ha h1
      -- `y = a = n f`
      have h4 : (topIndex d').1 < 3 := by
        by_contra h4
        have h5 : d'.fieldExponent * 3 ≤ 2 * n * f := by
          rw [← hX, hX']; exact Nat.mul_le_mul_left _ (by omega)
        have h6 : 3 * ((n - 1) * f) ≥ 2 * n * f := by
          have : 2 * n ≤ 3 * (n - 1) := by omega
          calc 2 * n * f ≤ 3 * (n - 1) * f := Nat.mul_le_mul_right _ this
            _ = _ := by ring
        omega
      have h5' : (topIndex d').1 = 2 := by omega
      rw [hX', h5'] at hX
      have h6' : d'.fieldExponent = n * f := by nlinarith
      rw [h6'] at h1
      obtain ⟨t, ht⟩ := h1
      have h7 : n * f < 2 * y := by
        have : n ≤ 2 * (n - 1) := by omega
        have : n * f ≤ 2 * (n - 1) * f := Nat.mul_le_mul_right _ this
        rw [mul_assoc] at this
        omega
      have ht1 : t = 1 := by
        rcases Nat.lt_or_ge t 2 with h8 | h8
        · interval_cases t
          · have : 0 < n * f := Nat.mul_pos (by omega) hf
            omega
          · rfl
        · have : y * 2 ≤ y * t := Nat.mul_le_mul_left _ h8
          omega
      rw [ht1, mul_one] at ht
      have h8 : 2 ∣ y := by rw [← ht, hc]; exact ⟨c * f, by ring⟩
      omega
  · have hg : graphNumber d' ∣ 6 := by
      cases d' <;> simp only [graphNumber] <;> (try split_ifs) <;> norm_num
    have h1 := h.trans hg
    have := Nat.le_of_dvd (by norm_num) h1
    interval_cases y <;> omega

theorem iii_8a : III_8a := by
  intro hC hO hS hOut hCA hZ hFT hF d hd G _ hG hodd
  haveI := finite_lie hO d
  haveI := InCl.finite hG
  have h := primes_soc hO hS hZ hFT hF hCA d (.inr hd) G hG
  obtain ⟨hv, hch, ht⟩ := S_valid (.inr hd)
  obtain ⟨a1, a2, a3, a4⟩ := iii_adjacency hO hS d (.inr (.inr hd))
  obtain ⟨⟨u₁, h1, ho1⟩, ⟨u₂, h2, ho2⟩, hy⟩ := (iii_primes_exist hZ d.val).2 hd
  obtain ⟨b0, b1, c1⟩ := h u₁ (.inl h1)
  have hnA : ¬ InA d.val ∨ ¬ EvenSp d.val := by
    by_cases hE : EvenSp d.val
    · left; obtain ⟨n, q, hq, -⟩ := hE; rw [hq]; exact id
    · exact .inr hE
  have hbound : ∀ r k : ℕ, r.Prime → r ≠ 2 → 1 ≤ k → r ^ k ≤ rPart r (Nat.card d.Group) →
      rPart 2 (Nat.card (GL (Fin k) (ZMod r))) < rPart 2 (Nat.card d.Group) := by
    intro r k hr hr2 hk hrk
    rw [hO d] at hrk ⊢
    refine iii_GL_bound.1 d.val (.inr hd) r k hr hr2 (fun _ q hq _ ↦ ?_) hk hrk
    rw [hq] at hd; exact hd
  -- the group `G/K`
  have hcK : Nat.card (Rbar G) * Nat.card (solvableRadical G) = lieOrder d.val := by
    rw [← hO d, ← hG.1, ← Subgroup.card_eq_card_quotient_mul_card_subgroup]
  have hsec : ∃ d' : ValidLieTypeIndex, d'.val.characteristic = 2 ∧ d'.val ≠ .tits ∧
      Nonempty (Soc G ≃* d'.Group) := by
    refine iii_section4 hC hO hS hOut d.val (.inr hd) (Rbar G) b0 ⟨_, hcK.symm⟩ ?_ ?_
    · rw [← hcK, rPart, rPart, Nat.factorization_mul Nat.card_pos.ne' Nat.card_pos.ne',
        add_apply, Nat.factorization_eq_zero_of_not_dvd hodd, add_zero]
    · intro q hq; rw [hq] at hd; exact hd.elim
  have hK : solvableRadical G = ⊥ := by
    by_cases hE : EvenSp d.val
    swap
    · obtain ⟨-, b2, c2⟩ := h u₂ (.inr ⟨h2, hE⟩)
      exact iii_L8 d.Group G hG hodd b0 u₁ u₂ h1.1 h2.1 b1 b2 c1 c2 (a3 u₁ u₂ h1 h2).2.2 hbound
    obtain ⟨n, q, hn, hev⟩ := id hE
    by_cases h8 : n = 4 ∧ q.card = 2
    · obtain ⟨rfl, hq⟩ := h8
      obtain ⟨s1, s2, s3, -, -⟩ := iii_adjacency_small hO hS d (.inr ⟨q, hn, hq⟩)
      have hu : smallU d.val = 17 := by rw [hn]; rfl
      rw [hu] at s1 s2 s3
      have hu17 : IsU1 d.val 17 := by
        refine ⟨by norm_num, by rw [hn]; simp [ordOne], ?_⟩
        have hb : ordBase d.val = 2 := by rw [hn]; simp only [ordBase, LieTypeIndex.fieldOrder_B, hq]; rfl
        rw [hb, hn]; exact_mod_cast ord17
      obtain ⟨-, b2, c2⟩ := h 17 (.inl hu17)
      exact iii_L8 d.Group G hG hodd b0 17 17 (by norm_num) (by norm_num) b2 b2 c2 c2
        (fun r hr hr1 _ ↦ .inl (s3.nonadj s1 hr hr1)) hbound
    · obtain ⟨y, hyy, hoy⟩ := hy n q hn h8
      obtain ⟨f1, f2, f3, f4⟩ := a4 y hyy
      have hyp : y.Prime := by obtain ⟨_, _, _, hyp, _⟩ := id hyy; exact hyp
      rw [hn] at hd
      obtain ⟨hp, hn3, hx⟩ := id hd
      obtain ⟨d', hc', ht', ⟨e⟩⟩ := hsec
      have hsoc : Nat.card (Soc G) = lieOrder d'.val := by rw [← hO d', Nat.card_congr e.toEquiv]
      obtain ⟨k, hk, hkd⟩ := iii_index hO hS hOut (Rbar G) b0 d' ⟨e⟩
      have hdvd : lieOrder d'.val ∣ lieOrder d.val := by
        rw [← hcK, hk]; exact (Nat.dvd_mul_right _ _).mul_right _
      have ho1' : orderOf (2 : ZMod u₁) = topOne d.val := by
        rw [ho1, hn]; simp only [ordOne, topOne, topIndex]; ring
      obtain ⟨X1, X2⟩ := iii_L10 hZ d.val d'.val (.inr (hn ▸ hd)) (by rw [hn]; rintro q ⟨⟩) d'.2 hc' ht'
        hdvd u₁ h1.1 ho1' (hsoc ▸ b1)
      -- a prime that does not divide `|K|` divides `|T|`
      have key : ∀ w : ℕ, w.Prime → w ∣ Nat.card G → ¬ w ∣ Nat.card (solvableRadical G) →
          ¬ w ∣ lieOut d'.val → w ∣ Nat.card (Soc G) := by
        intro w hw hwG hwK hwO
        rw [hG.1, hO d, ← hcK, hk] at hwG
        rw [hsoc]
        exact (hw.dvd_mul.1 ((hw.dvd_mul.1 hwG).resolve_right hwK)).resolve_right
          fun h ↦ hwO (h.trans hkd)
      obtain ⟨e1, e2, e3⟩ := a3 u₁ u₂ h1 h2
      have hL9 := iii_L9 d.Group G hG u₁ y u₂ h1.1 hyp h2.1 (f4 u₁ h1).1 e1 (f3 u₂ h2).1
        (hG.1 ▸ (a1 u₁ h1).2.1) (hG.1 ▸ f2) (hG.1 ▸ (a2 u₂ h2).2.1) (f4 u₁ h1).2.1 e2 (f3 u₂ h2).2
      by_cases hyK : y ∣ Nat.card (solvableRadical G)
      · have h2K : ¬ u₂ ∣ Nat.card (solvableRadical G) := fun h ↦ hL9.2.2 ⟨hyK, h⟩
        have hf := q.exponent_pos
        have ho2' : ordTwo d.val = n - 1 := by
          rw [hn]; simp only [ordTwo, if_neg (Nat.not_odd_iff_even.2 hev)]
        have hfe : d.val.fieldExponent = q.exponent := by rw [hn]; simp
        have hn4 : 4 ≤ n := by obtain ⟨c, hc⟩ := hev; omega
        have hnotdvd : ¬ u₂ ∣ lieOut d'.val := by
          refine y2_out d'.2 hc' hn4 hev hf (fun h ↦ h8 ⟨h.1, (exp_card hp).1.2 h.2⟩) h2.1 (a2 u₂ h2).1
            (by rw [X1, hn]; simp only [topOne, topIndex, LieTypeIndex.fieldExponent]; ring)
            (by rw [ho2', hfe] at ho2; exact ho2) ?_
          · intro h6
            -- `n = 4`, `q = 4`: `u₂ ∣ 4^3 - 1 = 63` and `u₂ ≥ 5`
            have h7 : n = 4 ∧ q.exponent = 2 := by
              have : n - 1 ≤ 6 := by nlinarith
              obtain ⟨c, hc⟩ := hev
              have : n = 4 ∨ n = 6 := by omega
              rcases this with rfl | rfl <;> omega
            have hb : ordBase d.val = q.card := by rw [hn]; simp [ordBase]
            have h9 := h2.2.2
            rw [hb, castQ, ho2', h7.1] at h9
            have h10 := dvd_pow_sub_one_of_orderOf (q := q.card) (by have := card_two_le q; omega) h9
            rw [card_eq_two_pow hp, h7.2] at h10
            have h11 : u₂ ∣ 3 ^ 2 * 7 := by simpa using h10
            rcases h2.1.dvd_mul.1 h11 with h12 | h12
            · have := (Nat.prime_dvd_prime_iff_eq h2.1 Nat.prime_three).1 (h2.1.dvd_of_dvd_pow h12)
              have := (a2 u₂ h2).1; omega
            · exact (Nat.prime_dvd_prime_iff_eq h2.1 (by norm_num)).1 h12
        exact iii_L8 d.Group G hG hodd b0 u₁ u₂ h1.1 h2.1 b1
          (key u₂ h2.1 (hG.1 ▸ (a2 u₂ h2).2.1) h2K hnotdvd) c1 h2K e3 hbound
      · have ho : orderOf (2 : ZMod y) = topTwo d.val := by
          rw [hoy, hn]; simp only [topTwo, topIndex, LieTypeIndex.fieldExponent]; ring
        exact iii_L8 d.Group G hG hodd b0 u₁ y h1.1 hyp b1
          (key y hyp (hG.1 ▸ f2) hyK (X2 y hyp ho).1) c1 hyK ((f4 u₁ h1).2.2 hE) hbound
  refine ⟨hK, ?_⟩
  haveI := (solvableRadicalSpec G).1
  refine identify hC hO hS hOut hZ d (.inr hd) G (isAlmostSimple_congr (rbarEquiv hK) b0)
    (hG.1.trans (hO d)) (fun u hu ↦ ?_) fun hA ↦ ?_
  · rw [← card_soc_eq hK]; exact (h u (.inl hu)).2.1
  · intro u hu
    rw [← card_soc_eq hK]
    refine (h u (.inr ⟨hu, ?_⟩)).2.1
    rintro ⟨n, q, hn, -⟩; rw [hn] at hA; exact hA

end Kourovka.Blueprint
