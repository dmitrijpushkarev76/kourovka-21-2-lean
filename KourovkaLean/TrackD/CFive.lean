import KourovkaLean.TrackD.CNum
import KourovkaLean.TrackD.CForty
import KourovkaLean.TrackD.CExc
import KourovkaLean.TrackD.COne
import KourovkaLean.TrackD.CLowMain
import KourovkaLean.TrackD.PSLGrp

/-!
# TEXT C: `C_5`, `C_61` (from `III_centralizers_A`, which `TrackB/CentA.lean` proves)
-/

namespace Kourovka.Blueprint.TD

open Allowed Subgroup
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

/-- The `p`-part of `|S|` divides `|G/K|`. -/
theorem c5_pdvd (hO : Ext_Orders) (hA : III_centralizers_A) {d : ValidLieTypeIndex} {n : ℕ}
    {q : PrimePower} (h : TypeA d.val n q) (hP : InPSL d.val) {G : Type} [Group G]
    (hG : InOmega G d.Group) : q.p ^ (q.exponent * (n * (n + 1) / 2)) ∣ Nat.card (Rbar G) := by
  have hpK := psl_31 hA hO d hP G hG
  rw [(ordBase_abs h).2.2.1] at hpK
  have hco : Nat.Coprime (q.p ^ (q.exponent * (n * (n + 1) / 2))) (Nat.card (solvableRadical G)) :=
    Nat.Coprime.pow_left _ (q.prime_p.coprime_iff_not_dvd.2 hpK)
  refine hco.dvd_of_dvd_mul_right ?_
  obtain ⟨m, hm, -⟩ := card_form hO h hG
  rw [card_Rbar, hm]
  exact dvd_mul_right _ _

/-- (0.2) for `G/K`. -/
theorem c5_pbound (hO : Ext_Orders) {d : ValidLieTypeIndex} {n : ℕ} {q : PrimePower}
    (h : TypeA d.val n q) {G : Type} [Group G] (hG : InOmega G d.Group) :
    PBound (Rbar G) q.p (Nat.clog q.p (n + 1)) := by
  haveI := finite_lie hO d
  haveI := hG.finite
  intro x hx
  have hxp : ∃ k, orderOf x = q.p ^ k := by
    refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (orderOf_pos x).ne' fun {r} hr h1 ↦ hx r hr h1⟩
  obtain ⟨k, hk⟩ := hxp
  obtain ⟨y, j, hy, hyj⟩ := lift_pow (QuotientGroup.mk' (solvableRadical G)) q.prime_p
    (QuotientGroup.mk'_surjective _) (x := x) (k := k) (by rw [← hk, pow_orderOf_eq_one])
  obtain ⟨s, hs⟩ := hG.2 y
  have h1 := p_order h s (k := j) (by
    rw [← orderOf_dvd_iff_pow_eq_one, hs]; exact orderOf_dvd_of_pow_eq_one hyj)
  rw [← hy]
  refine (orderOf_map_dvd _ y).trans ?_
  rw [← hs]; exact orderOf_dvd_of_pow_eq_one h1

theorem c_5 (hA : III_centralizers_A) : C_5 := by
  intro hC hO hS hOut hFT hCA hDi hCT d hd G _ hG
  haveI := finite_lie hO d
  haveI := hG.finite
  obtain ⟨n, q, hn, hq, h⟩ := InC.typeA hd
  obtain ⟨-, b1, b2, -, -, -, b6⟩ := ordBase_abs h
  have hP := InC.inPSL hd
  obtain ⟨-, hAS, -⟩ := psl_41 hA hO hFT hCA d hP G hG
  have hT := nonabSimple_soc hAS
  haveI := hT.1
  haveI := hT.2.1
  have hpr := q.prime_p
  have f0 := q.exponent_pos
  have hdv := c5_pdvd hO hA h hP hG
  set e := q.exponent * (n * (n + 1) / 2) with he
  have hM10 : 10 ≤ n * (n + 1) / 2 := by
    rw [Nat.le_div_iff_mul_le two_pos]; nlinarith
  have he10 : 10 ≤ e := hM10.trans (Nat.le_mul_of_pos_left _ f0)
  have hcG : Nat.card (Rbar G) ∣ lieOrder d.val := by
    rw [← hO d, ← hG.1]; exact ⟨_, (card_Rbar G).symm⟩
  have hTS : Nat.card (Soc G) ∣ lieOrder d.val := (card_subgroup_dvd_card _).trans hcG
  have hS0 := order_pos d.val d.2.1
  -- `|T| < |P|^{2.4}`
  have hlt : ((Nat.card (Soc G) : ℕ) : ℝ) < ((q.p ^ e : ℕ) : ℝ) ^ (2.4 : ℝ) := by
    have h1 := c_01 d.val hd
    rw [b1, b6, q.card_def, ← pow_mul] at h1
    exact lt_of_le_of_lt (by exact_mod_cast Nat.le_of_dvd hS0 hTS) h1
  have hp2 : ∀ k, Nat.Coprime (q.p ^ e) (2 ^ k) := fun k ↦
    Nat.Coprime.pow _ _ ((Nat.coprime_primes hpr Nat.prime_two).2 hq)
  have hlie : ∀ d' : ValidLieTypeIndex, Nonempty (Soc G ≃* d'.Group) →
      d'.val.characteristic = d.val.characteristic := by
    rintro d' ⟨i⟩
    by_contra hne
    have hne' : q.p ≠ d'.val.characteristic := fun h1 ↦ hne (by rw [← h1, b2])
    obtain ⟨k, h1, h2⟩ := index_lie hO hS hOut d' i
    have h3 : Nat.card (Soc G) = lieOrder d'.val := by rw [Nat.card_congr i.toEquiv, hO d']
    by_cases hlow : IsCyclicCase d'.val ∨ IsRankTwoCase d'.val
    · set k₀ := Nat.clog q.p (n + 1) with hk₀
      have h4 := c_53_low hA hO hS hOut hDi hCT (Rbar G) hAS d' ⟨i⟩ q.p k₀ hpr hq hne'
        (c5_pbound hO h hG)
      have h5 := le_rPart hpr Nat.card_pos.ne' hdv
      have hk1 : 1 ≤ k₀ := Nat.clog_pos hpr.one_lt (by omega)
      have h6 : q.p ^ (k₀ - 1) < n + 1 := by
        have := Nat.pow_pred_clog_lt_self q.p (x := n + 1) (by omega)
        rwa [Nat.pred_eq_sub_one] at this
      have hp3 : 3 ≤ q.p := by have := hpr.two_le; omega
      have hMe : n * (n + 1) / 2 ≤ e := Nat.le_mul_of_pos_left _ f0
      have hnn : (n + 1) * (n + 1 - 1) / 2 = n * (n + 1) / 2 := by
        rw [Nat.add_sub_cancel, mul_comm]
      rcases hlow with hl | hl
      · have h7 := h5.trans (h4.1 hl)
        have h8 : e ≤ 2 * k₀ := (Nat.pow_le_pow_iff_right hpr.one_lt).1 h7
        have h9 := Item3.textC_53_i (n + 1) q.p (by omega) hp3
        rw [hnn] at h9
        have h10 : q.p ^ (n * (n + 1) / 2 - 2) ≤ (q.p ^ (k₀ - 1)) ^ 2 := by
          rw [← pow_mul]; exact Nat.pow_le_pow_right hpr.pos (by omega)
        have h11 := Nat.pow_lt_pow_left h6 two_ne_zero
        omega
      · have h7 := h5.trans (h4.2 hl)
        have h8 : e ≤ 3 * k₀ + 1 := (Nat.pow_le_pow_iff_right hpr.one_lt).1 h7
        have h9 := Item3.textC_53_ii (n + 1) q.p (by omega) hp3
        rw [hnn] at h9
        have h10 : q.p ^ (n * (n + 1) / 2 - 4) ≤ (q.p ^ (k₀ - 1)) ^ 3 := by
          rw [← pow_mul]; exact Nat.pow_le_pow_right hpr.pos (by omega)
        have h11 := Nat.pow_lt_pow_left h6 three_ne_zero
        omega
    · push Not at hlow
      have h4 := c_53 d'.val d'.2.1 hlow.1 hlow.2 q.p e hpr hq hne' he10
        (hdv.trans (h1 ▸ Nat.mul_dvd_mul_left _ h2))
      rw [h3] at hlt
      exact absurd h4 (not_le.2 hlt)
  refine ⟨?_, hlie⟩
  rcases hC (Soc G) with ⟨hcy, -⟩ | ⟨m, hm5, ⟨i⟩⟩ | h' | ⟨s, hs⟩
  · obtain ⟨-, -, a, b, hab⟩ := hT
    exact absurd ((IsCyclic.commGroup (α := Soc G)).mul_comm a b) hab
  · exfalso
    have hN : NonabSimple (alternatingGroup (Fin m)) := by
      refine ⟨inferInstance, isSimpleGroup_congr i.symm hT.2.1, ?_⟩
      obtain ⟨-, -, x, y, hxy⟩ := hT
      exact ⟨i x, i y, fun h ↦ hxy (i.injective (by rw [map_mul, map_mul, h]))⟩
    obtain ⟨k, h2, h3⟩ := index_gen hN i
    rw [hOut.2 m hm5] at h3
    have hcA : Nat.card (alternatingGroup (Fin m)) = m.factorial / 2 := card_Alt m (by omega)
    have h4 : k ∣ 2 ^ 2 := by split_ifs at h3 <;> [exact h3; exact h3.trans (by norm_num)]
    have h6 : q.p ^ e ∣ m.factorial / 2 := by
      refine (hp2 2).dvd_of_dvd_mul_right ?_
      rw [← hcA]
      exact (h2 ▸ hdv).trans (Nat.mul_dvd_mul_left _ h4)
    have h7 := c_51 q.p e m hpr hq he10 hm5
      (h6.trans (Nat.div_dvd_of_dvd (Nat.dvd_factorial two_pos (by omega))))
    rw [Nat.card_congr i.toEquiv, hcA] at hlt
    exact absurd h7 (not_le.2 hlt)
  · exact h'
  · exfalso
    obtain ⟨k, h2, h3⟩ := index_gen hT (MulEquiv.refl _)
    rw [hs.2.1] at h3
    have h4 : k ∣ 2 ^ 1 := h3.trans (by cases s <;> decide)
    have h6 : q.p ^ e ∣ sporadicOrder s := by
      refine (hp2 1).dvd_of_dvd_mul_right ?_
      rw [← hs.1]
      exact (h2 ▸ hdv).trans (Nat.mul_dvd_mul_left _ h4)
    have h7 := c_52 q.p e s hpr hq he10 h6
    rw [hs.1] at hlt
    exact absurd h7 (not_le.2 hlt)

theorem c_61 (hA : III_centralizers_A) : C_61 := by
  intro hC hO hS hOut hFT hCA hDi hCT hQ d hd G _ hG u hu
  haveI := finite_lie hO d
  haveI := hG.finite
  have hP := InC.inPSL hd
  obtain ⟨-, hAS, -⟩ := psl_41 hA hO hFT hCA d hP G hG
  have hT := nonabSimple_soc hAS
  have hup : u.Prime := hu.elim (·.1) (·.1)
  obtain ⟨u5, -, u2, u3⟩ := (psl_primes d.val hP).2.2 u hu
  by_contra hnd
  -- an element of order `u` of `G/K`
  have h1 : u ∣ Nat.card (Rbar G) := by
    refine (hup.dvd_mul.1 ?_).resolve_right (psl_32 hA hO d hP G hG u hu)
    rw [card_Rbar, hG.1, hO d]; exact u3
  haveI := Fact.mk hup
  haveI := Fact.mk d.val.characteristic_prime
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' u h1
  have h2 : orderOf (MulAut.conjNormal x : MulAut (Soc G)) = u := by
    rw [← hx]; exact orderOf_injective _ hAS.conjNormal_injective x
  obtain ⟨d', hd', -, h3⟩ := c_40 hCA hS hQ (Soc G) hT u (MulAut.conjNormal x) hup u5 hnd h2
  rw [(c_5 hA hC hO hS hOut hFT hCA hDi hCT d hd G hG).2 d' hd'] at h3
  let C : Subgroup (Soc G) :=
    MonoidHom.eqLocus (MulAut.conjNormal x : MulAut (Soc G)).toMonoidHom (MonoidHom.id _)
  have h4 : d.val.characteristic ∣ Nat.card C := h3
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' d.val.characteristic h4
  have ht1 : orderOf (((t : Soc G)) : Rbar G) = d.val.characteristic := by
    rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe, ht]
  have h5 : x * ((t : Soc G) : Rbar G) * x⁻¹ = ((t : Soc G) : Rbar G) :=
    congrArg Subtype.val (show (MulAut.conjNormal x : MulAut (Soc G)) (t : Soc G) = t from t.2)
  have hcomm : Commute x (((t : Soc G)) : Rbar G) := mul_inv_eq_iff_eq_mul.1 h5
  have h6 : Nonadjacent d.Group d.val.characteristic u := by
    have h7 := (psl_13 hA d hP).1
    obtain ⟨⟨s, hs, -⟩, ⟨t, ht, -⟩, -⟩ := psl_primes d.val hP
    rcases hu with hu | hu
    · exact (h7 u t hu ht).2.1
    · exact (h7 s u hs hu).2.2.1
  refine ((hG.nonadjacent h6).quotient (solvableRadical G)) ⟨((t : Soc G) : Rbar G) * x, ?_⟩
  rw [hcomm.symm.orderOf_mul_eq_mul_orderOf_of_coprime (by
    rw [ht1, hx]; exact (Nat.coprime_primes d.val.characteristic_prime hup).2 u2.symm), ht1, hx]

end Kourovka.Blueprint.TD
