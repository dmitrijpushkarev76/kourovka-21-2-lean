import KourovkaLean.TrackE.DAdj
import KourovkaLean.TrackB.Chief

/-!
# TEXT D, section 4: `D_41`, `D_42`, `D_43`, `D_44`
-/

namespace Kourovka.Blueprint

open Allowed Subgroup TD TrackE
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

theorem d_41 : D_41 := by
  intro hO hS hFT hCA d hd G _ hG
  haveI := finite_lie hO d
  have hGo := inOmega_of_inCl hG
  haveI := hGo.finite
  have h32 := d_32 hO hS d hd G hG
  obtain ⟨-, -, b3⟩ := d_13 hO hS d hd
  obtain ⟨-, -, hc, -, -, -, hpr, -⟩ := d_0 d.val hd
  have main : ∀ u : ℕ, u.Prime → u ∣ dU d.val.fieldOrder →
      TauCeti.IsAlmostSimple (Rbar G) ∧ u ∣ Nat.card (Soc G) := by
    intro u hu hud
    have h1 : u ∣ dS d.val.fieldOrder ∨ u ∣ dT d.val.fieldOrder := by
      unfold dU at hud; split_ifs at hud
      exacts [.inl hud, .inr hud]
    have h7 : 7 ≤ u := by
      rcases h1 with h | h
      · exact ((hpr u hu).2.2.2.1 h).1
      · exact ((hpr u hu).2.2.2.2.1 h).1
    refine L4_aux hFT hCA (Rbar G) (solvableRadical_Rbar G) u hu (by omega) ?_
      ((hGo.nonadjacent (b3 u hu hud)).quotient _)
    refine (hu.dvd_mul.1 ?_).resolve_right (h32 u hu ?_)
    · rw [card_Rbar, hG.1, hO d]; exact InD.dvd hd hu (h1.imp_right .inl)
    · rcases h1 with h | h
      · exact (h.mul_right _).mul_right _
      · exact (h.mul_left _).mul_right _
  have h1 : dU d.val.fieldOrder ≠ 1 := by
    unfold dU; split_ifs
    · exact (hc _ (by simp)).1.ne'
    · exact (hc _ (by simp)).1.ne'
  obtain ⟨u, hu, hud⟩ := Nat.exists_prime_and_dvd h1
  exact ⟨(main u hu hud).1, fun u hu hud ↦ (main u hu hud).2⟩

namespace TrackE

/-- "Prime divisors of d divide |T|, and g ∈ {1,2,3,6}; so … a". -/
theorem out_field {d : LieTypeIndex} {c : ℕ} (hc : ∀ r : ℕ, r.Prime → r ∣ c → 5 ≤ r ∧ ¬ r ∣ lieOrder d)
    (h : c ∣ lieOut d) : c ∣ d.fieldExponent := by
  have cop : ∀ m, 0 < m → m ≤ 4 → c.Coprime m := fun m h0 h4 ↦ Nat.coprime_of_dvd fun r hr h1 h2 ↦ by
    have := (hc r hr h1).1; have := Nat.le_of_dvd h0 h2; omega
  have h1 : c.Coprime (diagNumber d) := Nat.coprime_of_dvd fun r hr h1 h2 ↦
    (hc r hr h1).2 (dvd_of_dvd_diagNumber hr (hc r hr h1).1 d h2).2
  have h2 : c.Coprime (graphNumber d) := by
    have hg : graphNumber d = 1 ∨ graphNumber d = 2 ∨ graphNumber d = 2 * 3 := by
      cases d <;> simp only [graphNumber] <;> (try split_ifs) <;> simp
    rcases hg with hg | hg | hg <;> rw [hg]
    · exact cop 1 (by norm_num) (by norm_num)
    · exact cop 2 (by norm_num) (by norm_num)
    · exact (cop 2 (by norm_num) (by norm_num)).mul_right (cop 3 (by norm_num) (by norm_num))
  have h3 : c ∣ fieldNumber d := h1.dvd_of_dvd_mul_left (h2.dvd_of_dvd_mul_right h)
  have h4 : ∃ m, 0 < m ∧ m ≤ 4 ∧ fieldNumber d = m * d.fieldExponent := by
    cases d <;> simp only [LieTypeIndex.fieldExponent_A, LieTypeIndex.fieldExponent_twistedA,
      LieTypeIndex.fieldExponent_B, LieTypeIndex.fieldExponent_C, LieTypeIndex.fieldExponent_D,
      LieTypeIndex.fieldExponent_twistedD, LieTypeIndex.fieldExponent_E6,
      LieTypeIndex.fieldExponent_twistedE6, LieTypeIndex.fieldExponent_E7,
      LieTypeIndex.fieldExponent_E8, LieTypeIndex.fieldExponent_F4, LieTypeIndex.fieldExponent_G2,
      LieTypeIndex.fieldExponent_trialityD4, LieTypeIndex.fieldExponent_suzuki,
      LieTypeIndex.fieldExponent_reeG2, LieTypeIndex.fieldExponent_reeF4,
      LieTypeIndex.fieldExponent_tits, fieldNumber] <;>
    first
      | exact ⟨1, by norm_num, by norm_num, (one_mul _).symm⟩
      | exact ⟨2, by norm_num, by norm_num, rfl⟩
      | exact ⟨3, by norm_num, by norm_num, rfl⟩
  obtain ⟨m, m0, m4, hm⟩ := h4
  rw [hm] at h3
  exact (cop m m0 m4).dvd_of_dvd_mul_left h3

theorem J1_ge (d : LieTypeIndex) (hd : d.InStandardRange) (hc : d.characteristic ≠ 2) : 2 ≤ J1 d := by
  rw [LieTypeIndex.inStandardRange_iff] at hd
  cases d <;> simp only [J1] <;> (try split_ifs) <;> first | omega | exact absurd (by simp) hc

theorem InD.J1 {d : LieTypeIndex} (h : InD d) : TD.J1 d = 6 := by
  obtain ⟨q, -, rfl | rfl | rfl⟩ := h <;> rfl

/-- 4.2, case `r = p`: "Ea ≤ 6f and a ≤ 3f". -/
theorem InD.a_le {d d' : LieTypeIndex} (h : InD d) (hd' : d'.InStandardRange)
    (hch : d'.characteristic = d.characteristic) (hTS : lieOrder d' ∣ lieOrder d) :
    d'.fieldExponent * TD.J1 d' ≤ max 2 (6 * d.fieldExponent) := by
  obtain ⟨q, hq, -, a3, -, hst, -⟩ := InD.data h
  have hc2' : d.characteristic ≠ 2 := a3 ▸ hq
  have hc2 : d'.characteristic ≠ 2 := by rw [hch]; exact hc2'
  have hJ := J1_ge d' hd' hc2
  have f0 := d.fieldExponent_pos
  by_cases h3 : 3 ≤ d'.fieldExponent * TD.J1 d'
  · obtain ⟨r, hr, hrp, hrT, hro⟩ := ex_prime d' hd' hc2 h3 (top_cond d' hd' hc2)
      fun r hr h ↦ tab_top d' hd' hc2 hr h
    rw [hch] at hrp hro
    obtain ⟨i, h4, h5, h6⟩ := tab_le d hst hc2' hr hrp
      (by rw [← order_mul_diag d hst]; exact (hrT.trans hTS).mul_right _)
    rw [hro] at h6
    rw [InD.J1 h] at h5
    refine le_max_of_le_right ((Nat.le_of_dvd (Nat.mul_pos f0 h4) h6).trans ?_)
    rw [mul_comm]; exact Nat.mul_le_mul_right _ h5
  · exact le_max_of_le_left (by omega)

theorem InD.a_le' {d d' : LieTypeIndex} (h : InD d) (hd' : d'.InStandardRange)
    (hch : d'.characteristic = d.characteristic) (hTS : lieOrder d' ∣ lieOrder d) :
    d'.fieldExponent ≤ 3 * d.fieldExponent := by
  obtain ⟨q, hq, -, a3, -⟩ := InD.data h
  have hJ := J1_ge d' hd' (by rw [hch, a3]; exact hq)
  have h1 := InD.a_le h hd' hch hTS
  have f0 := d.fieldExponent_pos
  have h2 : d'.fieldExponent * 2 ≤ d'.fieldExponent * TD.J1 d' := Nat.mul_le_mul_left _ hJ
  rcases le_max_iff.1 h1 with h | h <;> omega

theorem pow_big : ∀ x : ℕ, 11 ≤ x → 51 * x ^ 4 < 2 ^ (3 * x + 4) := by
  intro x hx
  induction x, hx using Nat.le_induction with
  | base => norm_num
  | succ x hx ih =>
    have h1 : (2 * (x + 1)) ^ 4 ≤ (3 * x) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    rw [mul_pow, mul_pow] at h1
    rw [show 3 * (x + 1) + 4 = 3 * x + 4 + 3 by ring, pow_add]
    omega

/-- 4.2, case `r ≠ p`, for the numbers: the number of the other class does not divide `a`. -/
theorem InD.other {d d' : LieTypeIndex} (h : InD d) (hv : d'.Valid) (hTS : lieOrder d' ∣ lieOrder d)
    {c : ℕ} (hc : c = dS d.fieldOrder ∧ d.fieldOrder % 4 = 3 ∨ c = dT d.fieldOrder ∧ d.fieldOrder % 4 = 1)
    (hca : c ∣ d'.fieldExponent) : False := by
  obtain ⟨b9, b12, -⟩ := d_B d h
  obtain ⟨-, -, -, -, -, -, hpr, hv'⟩ := d_0 d h
  obtain ⟨q, g, M, m, n, hq, a2, a3, a4, hst, ht, h3, ho, hM, hM', hS⟩ := InD.form h
  have a0 := d'.fieldExponent_pos
  have hcle := Nat.le_of_dvd a0 hca
  by_cases hch : d'.characteristic = d.characteristic
  · have ha := InD.a_le' h hv.1 hch hTS
    have key : ∀ j, 3 ≤ j → ∀ v : ℕ, v.Prime → orderOf (d.characteristic : ZMod v) = j * d.fieldExponent →
        v ∣ c → False := by
      intro j hj v hv1 hv2 hv3
      have h1 := Nat.le_of_dvd (by have := hv1.two_le; omega)
        (primitive_prime_dvd hv1 (Nat.mul_pos (by omega) d.fieldExponent_pos) hv2)
      have h2 := Nat.le_of_dvd a0 (hv3.trans hca)
      have h4 : 3 * d.fieldExponent ≤ j * d.fieldExponent := Nat.mul_le_mul_right _ hj
      have := hv1.two_le
      omega
    rcases hc with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · obtain ⟨v, hv1, hv2, hv3, -⟩ := hv' 6 (by simp)
      exact key 6 (by norm_num) v hv1 hv2 ((hpr v hv1).1.2 hv3)
    · obtain ⟨v, hv1, hv2, hv3, -⟩ := hv' 3 (by simp)
      exact key 3 (by norm_num) v hv1 hv2 ((hpr v hv1).2.1.2 hv3)
  · have hr := d'.characteristic_prime
    set r := d'.characteristic with hrd
    have hS0 := (order_pos d hst).ne'
    have hN := lieN_pos d' hv
    have hrX : r ^ (d'.fieldExponent * lieN d') ≤ rPart r (lieOrder d) := by
      rw [← TD.rPart_char d' hv.1]; exact rPart_mono hr hS0 hTS
    have hX1 : 2 ^ d'.fieldExponent ≤ rPart r (lieOrder d) :=
      ((Nat.pow_le_pow_left hr.two_le _).trans (Nat.pow_le_pow_right hr.pos
        (Nat.le_mul_of_pos_right _ hN))).trans hrX
    rw [a2] at b9 b12 hc
    -- `X ≤ 51 q⁴`
    have hq34 : (q.card : ℝ) ^ 3 ≤ (q.card : ℝ) ^ 4 :=
      pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ q.card)) (by norm_num)
    have hq30 : (0 : ℝ) ≤ (q.card : ℝ) ^ 3 := by positivity
    have hX2 : rPart r (lieOrder d) ≤ 51 * q.card ^ 4 := by
      have : ((rPart r (lieOrder d) : ℕ) : ℝ) ≤ 51 * (q.card : ℝ) ^ 4 := by
        rcases hM' with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · obtain ⟨-, -, c1, c2⟩ := b9 hM
          by_cases hr2 : r = 2
          · rw [hr2]; linarith
          · have := c2 r hr hr2 hch; linarith
        · obtain ⟨-, -, c1, c2⟩ := b12 hM
          by_cases hr2 : r = 2
          · rw [hr2]; linarith
          · have := c2 r hr hr2 hch; linarith
      exact_mod_cast this
    have hX3 : 2 ^ c ≤ 51 * q.card ^ 4 := ((Nat.pow_le_pow_right two_pos hcle).trans hX1).trans hX2
    by_cases h11 : 11 ≤ q.card
    · obtain ⟨-, -, -, s4⟩ := dS_facts h3 ho
      obtain ⟨-, -, -, t4⟩ := dT_facts h3 ho
      have g1 := Nat.gcd_le_left (q.card + 1) (show 0 < 3 by norm_num)
      have g2 := Nat.gcd_le_left (q.card - 1) (show 0 < 3 by norm_num)
      have hQQ : 11 * q.card ≤ q.card ^ 2 := by nlinarith
      have h5 : 3 * q.card + 4 ≤ c := by
        rcases hc with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · have : dS q.card * Nat.gcd 3 (q.card + 1) ≤ dS q.card * 3 := Nat.mul_le_mul_left _ g1
          omega
        · have : dT q.card * Nat.gcd 3 (q.card - 1) ≤ dT q.card * 3 := Nat.mul_le_mul_left _ g2
          omega
      have h6 := pow_big _ h11
      have h7 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) h5
      omega
    · have h9 : q.card = 3 ∨ q.card = 5 ∨ q.card = 7 ∨ q.card = 9 := by omega
      rcases h9 with h9 | h9 | h9 | h9 <;> rw [h9] at hc hX3
      · -- `q = 3`
        obtain rfl : c = 7 := by
          rcases hc with ⟨rfl, -⟩ | ⟨-, h⟩
          · decide
          · omega
        have hX7 : r ^ (7 * 1) ≤ rPart r (lieOrder d) :=
          (Nat.pow_le_pow_right hr.pos (Nat.mul_le_mul hcle hN)).trans hrX
        have hr2 : r = 2 := by
          by_contra hr2
          have hr3 : 3 ≤ r := by have := hr.two_le; omega
          have h10 := (Nat.pow_le_pow_left hr3 (7 * 1)).trans hX7
          have h11' : (2187 : ℝ) ≤ (rPart r (lieOrder d) : ℕ) := by
            have : 2187 ≤ rPart r (lieOrder d) := le_trans (by norm_num) h10
            exact_mod_cast this
          rcases hM' with ⟨rfl, -⟩ | ⟨rfl, -⟩
          · have := (b9 hM).2.2.2 r hr hr2 hch
            rw [h9] at this; norm_num at this; linarith
          · have := (b12 hM).2.2.2 r hr hr2 hch
            rw [h9] at this; norm_num at this; linarith
        have hy : rPart 2 (q.card ^ 2 - 1) = 2 ^ 3 := by
          rw [h9]; exact rPart_of_form Nat.prime_two (m := 1) (by norm_num) (by norm_num)
        have h12 : d'.fieldExponent * lieN d' ≤ 12 := by
          rw [hr2] at hrX
          have h13 : rPart 2 (lieOrder d) ≤ 2 ^ 12 := by
            rcases hM' with ⟨rfl, -⟩ | ⟨rfl, -⟩
            · rw [(b9 hM).2.1, hy]; norm_num
            · rw [(b12 hM).2.1, hy]; norm_num
          exact (Nat.pow_le_pow_iff_right (by norm_num)).1 (hrX.trans h13)
        have ha7 : d'.fieldExponent = 7 := by
          obtain ⟨k, hk⟩ := hca
          have : d'.fieldExponent ≤ 12 := (Nat.le_mul_of_pos_right _ hN).trans h12
          have : k ≠ 0 := by rintro rfl; omega
          omega
        have hN1 : lieN d' = 1 := by rw [ha7] at h12; omega
        obtain ⟨q', rfl⟩ := (lieN_eq_one_iff d' hv).1 hN1
        have hq' : q'.card = 2 ^ 7 := by
          rw [q'.card_def]
          have h14 : q'.p = 2 := hr2
          have h15 : q'.exponent = 7 := ha7
          rw [h14, h15]
        have h16 : lieOrder (.A 1 q') = 2 ^ 7 * ((2 ^ 7) ^ 2 - 1) := by
          have : lieOrder (.A 1 q') = q'.card ^ (1 * (1 + 1) / 2) *
            (∏ i ∈ Finset.Icc 2 (1 + 1), (q'.card ^ i - 1)) / Nat.gcd (1 + 1) (q'.card - 1) := rfl
          rw [this, hq']; decide
        have h17 : 127 ∣ lieOrder d * g := by
          refine (Dvd.dvd.trans ?_ hTS).mul_right _
          rw [h16]; norm_num
        rw [hS, h9] at h17
        have p127 : Nat.Prime 127 := by norm_num
        have w : ∀ {a b : ℕ}, ¬ 127 ∣ a → ¬ 127 ∣ a ^ b := fun ha h ↦ ha (p127.dvd_of_dvd_pow h)
        exact ndm p127 (w (by norm_num)) (ndm p127 (ndm p127 (w (by norm_num)) (w (by norm_num)))
          (by norm_num)) h17
      · obtain rfl : c = 31 := by
          rcases hc with ⟨-, h⟩ | ⟨rfl, -⟩
          · omega
          · decide
        norm_num at hX3
      · obtain rfl : c = 43 := by
          rcases hc with ⟨rfl, -⟩ | ⟨-, h⟩
          · decide
          · omega
        norm_num at hX3
      · obtain rfl : c = 91 := by
          rcases hc with ⟨-, h⟩ | ⟨rfl, -⟩
          · omega
          · decide
        norm_num at hX3

end TrackE

theorem d_42 : D_42 := by
  intro hC hO hS hOut hFT hCA d hd G _ hG
  haveI := finite_lie hO d
  have hGo := inOmega_of_inCl hG
  haveI := hGo.finite
  have h32 := d_32 hO hS d hd G hG
  obtain ⟨hAS, h41⟩ := d_41 hO hS hFT hCA d hd G hG
  have hT := nonabSimple_soc hAS
  haveI := hT.1
  obtain ⟨-, -, hc, -, -, -, hpr, -⟩ := d_0 d.val hd
  obtain ⟨p1, -⟩ := InD.prod_dvd hd
  obtain ⟨q, hq, a2, a3, -, -, -, h3, ho, -⟩ := InD.data hd
  have hcR := card_Rbar_dvd hO hGo
  -- a prime of `c_s c_t c_w` divides `|G/K|`
  have hR : ∀ v : ℕ, v.Prime → v ∣ dS d.val.fieldOrder ∨ v ∣ dT d.val.fieldOrder ∨
      v ∣ dW d.val.fieldOrder → v ∣ Nat.card (Rbar G) := fun v hv h ↦ by
    refine (hv.dvd_mul.1 ?_).resolve_right (h32 v hv ?_)
    · rw [card_Rbar, hG.1, hO d]; exact InD.dvd hd hv h
    · rcases h with h | h | h
      · exact (h.mul_right _).mul_right _
      · exact (h.mul_left _).mul_right _
      · exact h.mul_left _
  have other : ∀ c : ℕ, c = dS d.val.fieldOrder ∧ d.val.fieldOrder % 4 = 3 ∨
      c = dT d.val.fieldOrder ∧ d.val.fieldOrder % 4 = 1 →
      ∃ s : ℕ, s.Prime ∧ s ∣ c ∧ s ∣ Nat.card (Soc G) := by
    intro c hcc
    by_contra hcon
    push Not at hcon
    have hcs : c ∣ dS d.val.fieldOrder * dT d.val.fieldOrder ∧ c ≠ 1 ∧
        ∀ r : ℕ, r.Prime → r ∣ c → 5 ≤ r := by
      rcases hcc with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact ⟨dvd_mul_right _ _, (hc _ (by simp)).1.ne', fun r hr h ↦ by
          have := ((hpr r hr).2.2.2.1 h).1; omega⟩
      · exact ⟨dvd_mul_left _ _, (hc _ (by simp)).1.ne', fun r hr h ↦ by
          have := ((hpr r hr).2.2.2.2.1 h).1; omega⟩
    obtain ⟨v, hv, hvc⟩ := Nat.exists_prime_and_dvd hcs.2.1
    have hvR := hR v hv (((hv.dvd_mul.1 (hvc.trans hcs.1))).imp_right .inl)
    obtain ⟨k, k1, k2⟩ := index_gen hT (MulEquiv.refl _)
    rw [k1] at hvR
    have hvk := (hv.dvd_mul.1 hvR).resolve_left (hcon v hv hvc)
    obtain ⟨d', ⟨e⟩, -⟩ := out_prime hC hOut hT hv (hcs.2.2 v hv hvc) (hvk.trans k2)
    obtain ⟨k', k3, k4⟩ := index_lie hO hS hOut d' e
    have hcT : Nat.card (Soc G) = lieOrder d'.val := by rw [Nat.card_congr e.toEquiv, hO d']
    have hcR' : c ∣ Nat.card (Rbar G) := by
      refine Nat.Coprime.dvd_of_dvd_mul_right (n := Nat.card (solvableRadical G)) ?_ ?_
      · exact Nat.coprime_of_dvd fun r hr h5 h6 ↦ h32 r hr ((h5.trans hcs.1).mul_right _) h6
      · rw [card_Rbar, hG.1, hO d]; exact (hcs.1.trans (dvd_mul_right _ _)).trans p1
    have hck : c ∣ k' := by
      refine Nat.Coprime.dvd_of_dvd_mul_left (m := lieOrder d'.val) ?_ (k3 ▸ hcR')
      exact Nat.coprime_of_dvd fun r hr h5 h6 ↦ hcon r hr h5 (hcT ▸ h6)
    exact InD.other hd d'.2 ((k3 ▸ dvd_mul_right _ _ : lieOrder d'.val ∣ Nat.card (Rbar G)).trans hcR) hcc
      (out_field (fun r hr h ↦ ⟨hcs.2.2 r hr h, fun h' ↦ hcon r hr h (hcT ▸ h')⟩) (hck.trans k4))
  have same : ∀ c : ℕ, c = dU d.val.fieldOrder → 1 < c →
      ∃ s : ℕ, s.Prime ∧ s ∣ c ∧ s ∣ Nat.card (Soc G) := by
    rintro c rfl h1
    obtain ⟨s, hs, hsc⟩ := Nat.exists_prime_and_dvd h1.ne'
    exact ⟨s, hs, hsc, h41 s hs hsc⟩
  have h4 : d.val.fieldOrder % 4 = 1 ∨ d.val.fieldOrder % 4 = 3 := by rw [a2]; omega
  refine ⟨?_, ?_, fun d' ⟨e⟩ hch v j hv hj hvo ↦ ?_⟩
  · rcases h4 with h4 | h4
    · exact same _ (by rw [dU, if_pos h4]) (hc _ (by simp)).1
    · exact other _ (.inl ⟨rfl, h4⟩)
  · rcases h4 with h4 | h4
    · exact other _ (.inr ⟨rfl, h4⟩)
    · exact same _ (by rw [dU, if_neg (by omega)]) (hc _ (by simp)).1
  · -- characteristic `p`
    by_contra hnd
    have hf := d.val.fieldExponent_pos
    have oj : orderOf (d.val.fieldOrder : ZMod v) = j := by
      rw [LieTypeIndex.fieldOrder_eq_characteristic_pow, Nat.cast_pow, orderOf_pow' _ hf.ne', hvo,
        Nat.gcd_eq_right (dvd_mul_left _ _), Nat.mul_div_cancel _ hf]
    have hvR := hR v hv (by
      rcases hj with rfl | rfl | rfl
      · exact .inl ((hpr v hv).1.2 oj)
      · exact .inr (.inl ((hpr v hv).2.1.2 oj))
      · exact .inr (.inr ((hpr v hv).2.2.1.2 oj)))
    obtain ⟨k', k3, k4⟩ := index_lie hO hS hOut d' e
    have hcT : Nat.card (Soc G) = lieOrder d'.val := by rw [Nat.card_congr e.toEquiv, hO d']
    rw [k3] at hvR
    have hvk := (hv.dvd_mul.1 hvR).resolve_left (fun h ↦ hnd (hcT ▸ h))
    have hj3 : 3 * d.val.fieldExponent ≤ j * d.val.fieldExponent := Nat.mul_le_mul_right _ (by omega)
    have hv5 := five_le hv (x := (d.val.characteristic : ZMod v)) (by omega)
    have hva := out_field (c := v) (fun r hr h ↦ by
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr hv).1 h
      exact ⟨hv5, fun h ↦ hnd (hcT ▸ h)⟩) (hvk.trans k4)
    have h5 := Nat.le_of_dvd d'.val.fieldExponent_pos hva
    have h6 := InD.a_le' hd d'.2.1 hch
      ((k3 ▸ dvd_mul_right _ _ : lieOrder d'.val ∣ Nat.card (Rbar G)).trans hcR)
    have h7 := Nat.le_of_dvd (by omega) (primitive_prime_dvd hv (by omega) hvo)
    omega

namespace TrackE

theorem fin_add {K W : Type} [Field K] [Finite K] [AddCommGroup W] [Module K W] [Finite W] {k : ℕ}
    (hk : Nat.card W = Nat.card K ^ k) : Nonempty (W ≃+ (Fin k → K)) := by
  haveI : Module.Finite K W := Module.Finite.of_finite
  have h2 : Module.finrank K W = k := by
    rw [Module.natCard_eq_pow_finrank (K := K)] at hk
    exact Nat.pow_right_injective (Finite.one_lt_card (α := K)) hk
  exact ⟨(Module.finBasisOfFinrankEq K W h2).equivFun.toAddEquiv⟩

theorem elem_add {W : Type} [AddCommGroup W] [Finite W] {r k : ℕ} [hrp : Fact r.Prime]
    (hr : ∀ a : W, r • a = 0) (hk : Nat.card W = r ^ k) : Nonempty (W ≃+ (Fin k → ZMod r)) := by
  haveI : NeZero r := ⟨hrp.out.ne_zero⟩
  exact @fin_add (ZMod r) W (ZMod.instField r) inferInstance _ (AddCommGroup.zmodModule hr) _ k
    (by rw [Nat.card_zmod]; exact hk)

/-- An elementary abelian group of order `r^k` is `(ℤ/r)^k`. -/
theorem elem_equiv {V : Type} [Group V] [Finite V] {r k : ℕ} [Fact r.Prime]
    (hc : ∀ a b : V, a * b = b * a) (hr : ∀ a : V, a ^ r = 1) (hk : Nat.card V = r ^ k) :
    Nonempty (V ≃* (Fin k → Multiplicative (ZMod r))) := by
  letI : CommGroup V := { ‹Group V› with mul_comm := hc }
  haveI : Finite (Additive V) := ‹Finite V›
  obtain ⟨e⟩ := elem_add (W := Additive V) (r := r) (k := k)
    (fun x ↦ congrArg Additive.ofMul (hr x.toMul)) hk
  exact ⟨{ toFun := fun v i ↦ .ofAdd (e (.ofMul v) i)
           invFun := fun w ↦ (e.symm fun i ↦ (w i).toAdd).toMul
           left_inv := fun v ↦ by simp
           right_inv := fun w ↦ by ext i; simp
           map_mul' := fun a b ↦ by ext i; simp }⟩

end TrackE

theorem d_43 : D_43 := by
  intro hC hO hS hOut hFT hCA d hd G _ hG A B hA hB hBA hAK r j hr hrp hj hpow hcomm
  haveI := finite_lie hO d
  have hGo := inOmega_of_inCl hG
  haveI := hGo.finite
  haveI := Fact.mk hr
  have h32 := d_32 hO hS d hd G hG
  obtain ⟨hAS, -⟩ := d_41 hO hS hFT hCA d hd G hG
  obtain ⟨⟨s, hs, hsd, hsT⟩, ⟨t, ht, htd, htT⟩, -⟩ := d_42 hC hO hS hOut hFT hCA d hd G hG
  have key : ∀ g : G, (∀ a ∈ A, g * a * g⁻¹ * a⁻¹ ∈ B) → g ∈ solvableRadical G := by
    intro g hg
    rcases (d_13 hO hS d hd).2.1 r hr hrp with ⟨-, h⟩ | ⟨-, h⟩
    · exact iii_centralizer G hAS r s hr hs hsT (h32 s hs ((hsd.mul_right _).mul_right _))
        (hGo.nonadjacent (h s hs hsd)) A B hA hB hBA hAK j hj g hg
    · exact iii_centralizer G hAS r t hr ht htT (h32 t ht ((htd.mul_left _).mul_right _))
        (hGo.nonadjacent (h t ht htd)) A B hA hB hBA hAK j hj g hg
  refine ⟨key, ?_⟩
  haveI := hA
  haveI := hB
  obtain ⟨V, hVd⟩ : ∃ V, V = A.map (QuotientGroup.mk' B) := ⟨_, rfl⟩
  haveI hVn : V.Normal := hVd ▸ hA.map _ (QuotientGroup.mk'_surjective B)
  have hVc : Nat.card V = r ^ j := by rw [hVd]; exact (card_map_mk_eq_relIndex hBA.le).trans hj
  obtain ⟨e⟩ := elem_equiv (V := V) (r := r) (k := j) (by
      rintro ⟨a, ha⟩ ⟨b, hb⟩
      rw [hVd] at ha hb
      obtain ⟨x, hx, rfl⟩ := ha
      obtain ⟨y, hy, rfl⟩ := hb
      refine Subtype.ext ?_
      have h1 := (QuotientGroup.eq_one_iff _).2 (hcomm x hx y hy)
      change QuotientGroup.mk' B x * QuotientGroup.mk' B y = QuotientGroup.mk' B y * QuotientGroup.mk' B x
      have h2 : QuotientGroup.mk' B x * QuotientGroup.mk' B y * (QuotientGroup.mk' B x)⁻¹ *
          (QuotientGroup.mk' B y)⁻¹ = 1 := h1
      rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h2
      exact h2) (by
      rintro ⟨a, ha⟩
      rw [hVd] at ha
      obtain ⟨x, hx, rfl⟩ := ha
      refine Subtype.ext ?_
      exact (QuotientGroup.eq_one_iff _).2 (hpow x hx)) hVc
  obtain ⟨ρ, hρ⟩ := exists_hom_GL V e
  let ψ := ρ.comp (QuotientGroup.mk' B)
  have hker : ψ.ker ≤ solvableRadical G := by
    intro g hg
    refine key g ?_
    have h1 : QuotientGroup.mk' B g ∈ ρ.ker := hg
    rw [hρ, hVd] at h1
    exact (mem_secCentralizer (A := A) (B := B) (g := g)).1 h1
  have h1 : (solvableRadical G).index ∣ ψ.ker.index := Subgroup.index_dvd_of_le hker
  rw [Subgroup.index_ker] at h1
  exact h1.trans (Subgroup.card_subgroup_dvd_card _)

theorem d_44 : D_44 := by
  intro hC hO hS hOut hFT hCA hU hCC hQ d hd G _ hG
  haveI := finite_lie hO d
  have hGo := inOmega_of_inCl hG
  haveI := hGo.finite
  have h32 := d_32 hO hS d hd G hG
  obtain ⟨hAS, -⟩ := d_41 hO hS hFT hCA d hd G hG
  obtain ⟨⟨s, hs, hsd, hsT⟩, ⟨t, ht, htd, htT⟩, -⟩ := d_42 hC hO hS hOut hFT hCA d hd G hG
  have h35 := d_35 hO hS hU hCC hQ d hd G hG
  obtain ⟨b9, b12, -⟩ := d_B d.val hd
  obtain ⟨q, g, M, m₁, n, hq, a2, a3, a4, hst, htt, h3, ho, hM, hM', hSS⟩ := InD.form hd
  have hcG : Nat.card G = lieOrder d.val := by rw [hG.1, hO d]
  have hS0 := (order_pos d.val hst).ne'
  have hp := d.val.characteristic_prime
  have hK0 : Nat.card (solvableRadical G) ≠ 0 := Nat.card_pos.ne'
  have hR0 : Nat.card (Rbar G) ≠ 0 := Nat.card_pos.ne'
  have hpp : rPart d.val.characteristic (Nat.card (Rbar G)) *
      rPart d.val.characteristic (Nat.card (solvableRadical G)) = d.val.fieldOrder ^ M := by
    rw [← TD.rPart_mul hR0 hK0, card_Rbar, hcG, lie_charPart d.val hst htt, hM]
  have hQ0 : 0 < d.val.fieldOrder := by rw [a2]; omega
  have hno : NoCommonNbr d.Group s t := by
    intro r hr _ _
    by_cases hrp : r = d.val.characteristic
    · obtain ⟨w, hw, hwd⟩ := Nat.exists_prime_and_dvd
        ((d_0 d.val hd).2.2.1 (dW d.val.fieldOrder) (by simp)).1.ne'
      exact .inl (hrp ▸ ((d_13 hO hS d hd).1 s t w hs ht hw hsd htd hwd).1)
    · rcases (d_13 hO hS d hd).2.1 r hr hrp with ⟨-, h⟩ | ⟨-, h⟩
      · exact .inl (h s hs hsd)
      · exact .inr (h t ht htd)
  -- the bound for a prime `r ≠ p` of `|K|`
  have main : ∀ r, r.Prime → r ≠ d.val.characteristic → r ∣ Nat.card (solvableRadical G) →
      ∃ m, 1 ≤ m ∧ r ^ m ≤ rPart r (lieOrder d.val) ∧
        rPart d.val.characteristic (Nat.card (Rbar G)) ≤
          rPart d.val.characteristic (Nat.card (GL (Fin m) (ZMod r))) := by
    intro r hr hrp hrK
    haveI := Fact.mk hr
    obtain ⟨m, m1, m2, m3⟩ := chief_GL hG hAS hs ht hr hsT htT
      (h32 s hs ((hsd.mul_right _).mul_right _)) (h32 t ht ((htd.mul_left _).mul_right _)) hno hrK
    refine ⟨m, m1, ?_, rPart_mono hp Nat.card_pos.ne' m3⟩
    refine Nat.pow_le_pow_right hr.pos ((hr.pow_dvd_iff_le_factorization hS0).1 ?_)
    rw [← hcG]; exact m2.trans (card_subgroup_dvd_card _)
  have hp2 : d.val.characteristic ≠ 2 := by rw [a3]; exact hq
  -- `r` odd
  have odd : ∀ r, r.Prime → r ≠ 2 → r ≠ d.val.characteristic → ¬ r ∣ Nat.card (solvableRadical G) := by
    intro r hr hr2 hrp hrK
    obtain ⟨m, m1, m2, m3⟩ := main r hr hrp hrK
    have h1 := (m3.trans_lt (t1_6 _ _ m hp hr hp2 hr2 hrp.symm m1)).trans_le m2
    have h2 : d.val.fieldOrder ^ (M - 6) ≤ rPart d.val.characteristic (Nat.card (Rbar G)) := by
      have h4 : rPart d.val.characteristic (Nat.card (solvableRadical G)) ≤ d.val.fieldOrder ^ 6 := by
        rcases h35 with h | h <;> rw [h]
        exact Nat.one_le_pow _ _ hQ0
      have h5 : d.val.fieldOrder ^ (M - 6) * d.val.fieldOrder ^ 6 ≤
          rPart d.val.characteristic (Nat.card (Rbar G)) * d.val.fieldOrder ^ 6 := by
        rw [← pow_add, show M - 6 + 6 = M by
          rcases hM' with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl, ← hpp]
        exact Nat.mul_le_mul_left _ h4
      exact Nat.le_of_mul_le_mul_right h5 (by positivity)
    have h6 : ((d.val.fieldOrder ^ (M - 6) : ℕ) : ℝ) < (rPart r (lieOrder d.val) : ℕ) := by
      exact_mod_cast h2.trans_lt h1
    have hQ1 : (1 : ℝ) ≤ d.val.fieldOrder := by exact_mod_cast hQ0
    rcases hM' with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · have h7 := (b9 hM).2.2.2 r hr hr2 hrp
      push_cast at h6
      have : (0 : ℝ) < (d.val.fieldOrder : ℝ) ^ 3 := by positivity
      norm_num at h6; linarith
    · have h7 := (b12 hM).2.2.2 r hr hr2 hrp
      push_cast at h6
      have h8 : (d.val.fieldOrder : ℝ) ^ 4 ≤ (d.val.fieldOrder : ℝ) ^ 6 :=
        pow_le_pow_right₀ hQ1 (by norm_num)
      have : (0 : ℝ) < (d.val.fieldOrder : ℝ) ^ 4 := by positivity
      norm_num at h6; linarith
  rcases h35 with h35 | h35
  · left
    rw [← Subgroup.card_eq_one]
    by_contra h1
    obtain ⟨r, hr, hrK⟩ := Nat.exists_prime_and_dvd h1
    have hpK : ¬ d.val.characteristic ∣ Nat.card (solvableRadical G) := fun h ↦ by
      have h2 := (hp.dvd_iff_one_le_factorization hK0).1 h
      have h4 := Nat.pow_le_pow_right hp.pos h2
      rw [pow_one] at h4
      have := hp.two_le
      rw [rPart] at h35; omega
    have hrp : r ≠ d.val.characteristic := by rintro rfl; exact hpK hrK
    obtain rfl : r = 2 := by
      by_contra hr2; exact odd r hr hr2 hrp hrK
    obtain ⟨m, m1, m2, m3⟩ := main 2 hr hrp hrK
    rw [h35, mul_one] at hpp
    rw [hpp] at m3
    have h4 := gl_rPart_14 _ 2 m hp Nat.prime_two hp2 hp2 m1
    -- `q^{5M} < 2^{7m} ≤ y^{7 m₁}`
    have h5 : (d.val.fieldOrder ^ M) ^ 5 < 2 ^ (7 * m) := by
      have h4' : ((rPart d.val.characteristic (Nat.card (GL (Fin m) (ZMod 2))) : ℕ) : ℝ) <
          (2 : ℝ) ^ (1.4 * m : ℝ) := by exact_mod_cast h4
      have m3' : ((d.val.fieldOrder ^ M : ℕ) : ℝ) ≤
          (rPart d.val.characteristic (Nat.card (GL (Fin m) (ZMod 2))) : ℕ) := by exact_mod_cast m3
      have h6 := m3'.trans_lt h4'
      have h7 := pow_lt_pow_left₀ h6 (by positivity) (by norm_num : 5 ≠ 0)
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
        show (1.4 * m : ℝ) * ((5 : ℕ) : ℝ) = ((7 * m : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast] at h7
      exact_mod_cast h7
    have h6 : 2 ^ (7 * m) ≤ rPart 2 (lieOrder d.val) ^ 7 := by
      rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left m2 7
    have hy : 3 * rPart 2 (q.card ^ 2 - 1) ≤ 8 * q.card := by have := y_le h3 ho; omega
    have h7 := h5.trans_le h6
    rw [a2] at h7 b9 b12
    have hQ3 : ∀ k, 3 ^ k ≤ q.card ^ k := fun k ↦ Nat.pow_le_pow_left h3 k
    rcases hM' with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · rw [(b9 hM).2.1] at h7
      have h8 := Nat.pow_le_pow_left hy 21
      rw [mul_pow, mul_pow] at h8
      have h9 : 3 ^ 21 * (q.card ^ 9) ^ 5 < 8 ^ 21 * q.card ^ 21 := by
        refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h7 (by positivity)) ?_
        rw [← pow_mul]; exact h8
      have h10 : 3 ^ 21 * (q.card ^ 9) ^ 5 = (3 ^ 21 * q.card ^ 24) * q.card ^ 21 := by ring
      rw [h10] at h9
      have h11 := Nat.lt_of_mul_lt_mul_right h9
      have h12 := Nat.mul_le_mul_left (3 ^ 21) (hQ3 24)
      norm_num at h11 h12; omega
    · rw [(b12 hM).2.1] at h7
      have h8 := Nat.pow_le_pow_left hy 28
      rw [mul_pow, mul_pow] at h8
      have h9 : 3 ^ 28 * (q.card ^ 12) ^ 5 < 8 ^ 28 * q.card ^ 28 := by
        refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h7 (by positivity)) ?_
        rw [← pow_mul]; exact h8
      have h10 : 3 ^ 28 * (q.card ^ 12) ^ 5 = (3 ^ 28 * q.card ^ 32) * q.card ^ 28 := by ring
      rw [h10] at h9
      have h11 := Nat.lt_of_mul_lt_mul_right h9
      have h12 := Nat.mul_le_mul_left (3 ^ 28) (hQ3 32)
      norm_num at h11 h12; omega
  · right
    obtain ⟨m, hm1, hm2⟩ : ∃ m, Nat.card (solvableRadical G) = d.val.fieldOrder ^ 6 * m ∧
        ¬ d.val.characteristic ∣ m := by
      refine ⟨_, ?_, Nat.not_dvd_ordCompl hp hK0⟩
      rw [← h35]; exact (Nat.ordProj_mul_ordCompl_eq_self _ _).symm
    have hm0 : m ≠ 0 := by rintro rfl; exact hK0 (by rw [hm1, mul_zero])
    have h9 := Nat.eq_prime_pow_of_unique_prime_dvd (p := 2) hm0 fun {r} hr h ↦ by
      by_contra hr2
      exact odd r hr hr2 (by rintro rfl; exact hm2 h) (hm1 ▸ h.mul_left _)
    exact ⟨_, hm1.trans (congrArg (d.val.fieldOrder ^ 6 * ·) h9)⟩

end Kourovka.Blueprint
