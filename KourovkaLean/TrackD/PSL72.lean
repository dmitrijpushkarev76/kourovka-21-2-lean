import KourovkaLean.TrackD.PSLGrp
import KourovkaLean.TrackD.Val

/-!
# `PSL_72`: `S = PSL(n,v²)`, `T = PΩ⁻_{2n}(v)` does not occur (from `III_centralizers_A`, which `TrackB/CentA.lean` proves)
-/

namespace Kourovka.Blueprint.TD

open Allowed Subgroup Finset
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

/-- `|S| d_S (v² - 1) = |T| d_T (v^N - 1)`, `N = n + 1`. -/
theorem order_72 {n : ℕ} {q v : PrimePower} (hn : 3 ≤ n) (h : q.card = v.card ^ 2) :
    lieOrder (.A n q) * diagNumber (.A n q) * (v.card ^ 2 - 1) =
      lieOrder (.twistedD (n + 1) v) * diagNumber (.twistedD (n + 1) v) * (v.card ^ (n + 1) - 1) := by
  rw [order_mul_diag _ (by rw [LieTypeIndex.inStandardRange_iff]; constructor <;> omega),
    order_mul_diag _ (by rw [LieTypeIndex.inStandardRange_iff]; omega)]
  simp only [inndiagOrder, h, Nat.add_sub_cancel]
  set x := v.card with hx
  have h1 : 1 ≤ x := one_le_two.trans (two_le_card v)
  have e1 : (x ^ 2) ^ (n * (n + 1) / 2) = x ^ ((n + 1) * n) := by
    rw [← pow_mul, Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd, mul_comm n]
  have e2 : (∏ i ∈ Icc 2 (n + 1), ((x ^ 2) ^ i - 1)) * (x ^ 2 - 1) =
      ∏ i ∈ Icc 1 (n + 1), (x ^ (2 * i) - 1) := by
    have h5 : Icc 1 (n + 1) = insert 1 (Icc 2 (n + 1)) := by
      ext i; simp only [mem_insert, mem_Icc]; omega
    rw [h5, prod_insert (by simp), mul_one, mul_comm]
    congr 1
    exact prod_congr rfl fun i _ ↦ by rw [← pow_mul]
  have e3 : x ^ (2 * (n + 1)) - 1 = (x ^ (n + 1) + 1) * (x ^ (n + 1) - 1) := by
    rw [mul_comm 2, pow_mul]
    simpa using Nat.sq_sub_sq (x ^ (n + 1)) 1
  rw [e1, mul_assoc, e2, prod_Icc_succ_top (by omega), e3]
  ring

/-- `v^{N-2} > 2 a N` for `N ≥ 4`, `v = p^a`, `p ≥ 3`. -/
theorem num_72 {v : PrimePower} (hv : v.p ≠ 2) {n : ℕ} (hn : 3 ≤ n) :
    2 * v.exponent * (n + 1) < v.card ^ (n - 1) := by
  have hp : 3 ≤ v.p := by have := v.prime_p.two_le; omega
  have a0 := v.exponent_pos
  have h1 : 3 * v.exponent ≤ v.card := by
    rw [v.card_def]
    refine le_trans ?_ (Nat.pow_le_pow_left hp _)
    generalize v.exponent = a at a0
    induction a, a0 using Nat.le_induction with
    | base => norm_num
    | succ a ha ih => rw [pow_succ]; omega
  have h3 : 3 ≤ v.card := by omega
  have h2 : n + 1 ≤ 3 ^ (n - 2) + 1 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    rw [show m + 3 - 2 = m + 1 by omega]
    clear hn
    induction m with
    | zero => norm_num
    | succ m ih => rw [pow_succ]; omega
  have h4 : 3 ^ 1 ≤ 3 ^ (n - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc 2 * v.exponent * (n + 1) ≤ 2 * v.exponent * (3 ^ (n - 2) + 1) := Nat.mul_le_mul_left _ h2
    _ < 3 * v.exponent * 3 ^ (n - 2) := by nlinarith
    _ ≤ v.card * v.card ^ (n - 2) := Nat.mul_le_mul h1 (Nat.pow_le_pow_left h3 _)
    _ = _ := by rw [← pow_succ']; congr 1; omega

variable (hA : III_centralizers_A)
include hA

theorem psl_72 : PSL_72 := by
  rintro hO hS hOut d d' n q v hn hq hd hd' hqv G _ hG hAS ⟨e⟩
  haveI := finite_lie hO d
  haveI := hG.finite
  have h : TypeA d.val n q := .inl hd
  have hP : InPSL d.val := ⟨n, q, hn, hq, h⟩
  obtain ⟨-, b1, b2, b3, b4, b5, b6⟩ := ordBase_abs h
  have hp := q.prime_p
  -- `v` is a power of `p` too
  have hvp : v.p = q.p ∧ q.exponent = 2 * v.exponent := by
    have h1 := hqv
    rw [q.card_def, v.card_def, ← pow_mul] at h1
    have h2 : q.p = v.p := by
      have : q.p ∣ v.p ^ (v.exponent * 2) := h1 ▸ dvd_pow_self _ q.exponent_pos.ne'
      exact (Nat.prime_dvd_prime_iff_eq hp v.prime_p).1 (hp.dvd_of_dvd_pow this)
    rw [h2] at h1
    exact ⟨h2.symm, by rw [Nat.pow_right_injective v.prime_p.two_le h1]; ring⟩
  have hv2 : v.p ≠ 2 := hvp.1 ▸ hq
  have hv3 : 3 ≤ v.card := three_le_card hv2
  have hcG : Nat.card G = lieOrder d.val := by rw [hG.1, hO d]
  -- `|K| k = I`
  obtain ⟨k, hk, hko⟩ := index_lie hO hS hOut d' e
  have hT : Nat.card (Soc G) = lieOrder d'.val := by rw [Nat.card_congr e.toEquiv, hO d']
  have hT0 := order_pos d'.val d'.2.1
  have hKk : Nat.card (solvableRadical G) * k * (diagNumber d.val * (v.card ^ 2 - 1)) =
      diagNumber d'.val * (v.card ^ (n + 1) - 1) := by
    have h1 := order_72 (n := n) hn hqv
    rw [← hd, ← hd', ← hcG, ← card_Rbar, hk] at h1
    refine Nat.eq_of_mul_eq_mul_left hT0 ?_
    calc _ = lieOrder d'.val * k * Nat.card (solvableRadical G) * diagNumber d.val *
          (v.card ^ 2 - 1) := by ring
      _ = _ := by rw [h1]; ring
  have hdS := diag_pos d.val
  have hdT : diagNumber d'.val ≤ 4 := by rw [hd']; exact Nat.gcd_le_left _ (by norm_num)
  have hdT0 := diag_pos d'.val
  have hK0 : 0 < Nat.card (solvableRadical G) := Nat.card_pos
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun h ↦ by
    rw [h, mul_zero] at hk; exact Nat.card_pos.ne' hk
  have hlo : lieOut d'.val = diagNumber d'.val * (2 * v.exponent) := by
    rw [hd']; simp only [lieOut, fieldNumber, graphNumber, mul_one]
  have hv9 : 8 ≤ v.card ^ 2 - 1 := by
    have := Nat.pow_le_pow_left hv3 2; omega
  have hpK := psl_31 hA hO d hP G hG
  rw [b2] at hpK
  by_cases hK : solvableRadical G = ⊥
  · -- the conclusion
    rw [hK, Subgroup.card_bot, one_mul] at hKk
    have h1 : k ≤ diagNumber d'.val * (2 * v.exponent) :=
      hlo ▸ Nat.le_of_dvd (lieOut_pos _) hko
    have hdS' : diagNumber d.val ≤ n + 1 := by rw [hd]; exact Nat.gcd_le_left _ (by omega)
    have h2 : diagNumber d'.val * (v.card ^ (n + 1) - 1) ≤
        diagNumber d'.val * (2 * v.exponent * (n + 1) * (v.card ^ 2 - 1)) := by
      rw [← hKk]
      calc _ ≤ diagNumber d'.val * (2 * v.exponent) * ((n + 1) * (v.card ^ 2 - 1)) :=
            Nat.mul_le_mul h1 (Nat.mul_le_mul_right _ hdS')
        _ = _ := by ring
    have h3 := Nat.le_of_mul_le_mul_left h2 hdT0
    have h4 := num_72 hv2 hn
    have h5 : v.card ^ (n - 1) * (v.card ^ 2 - 1) ≤ v.card ^ (n + 1) - 1 := by
      rw [Nat.mul_sub, mul_one, ← pow_add, show n - 1 + 2 = n + 1 by omega]
      have : 1 ≤ v.card ^ (n - 1) := Nat.one_le_pow _ _ (by omega)
      omega
    have h6 := Nat.lt_of_mul_lt_mul_right ((Nat.mul_lt_mul_of_pos_right h4 (by omega :
      0 < v.card ^ 2 - 1)).trans_le (h5.trans h3))
    omega
  · -- a minimal normal subgroup
    obtain ⟨hKn, hKs, -⟩ := solvableRadicalSpec G
    obtain ⟨V, hV, hVK⟩ := Subgroup.exists_isMinimalNormal_le hK
    haveI := hV.normal
    haveI := hKs
    haveI : Group.IsSolvable V := Group.isSolvable_of_isSolvable_injective (inclusion_injective hVK)
    obtain ⟨r, hr, c, ⟨f⟩⟩ := hV.exists_prime_mulEquiv_pi_zmod
    haveI := Fact.mk hr
    have hc : Nat.card V = r ^ c := by
      rw [Nat.card_congr f.toEquiv, Nat.card_fun]
      simp [Nat.card_congr Multiplicative.toAdd]
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact absurd (Subgroup.card_eq_one.1 (by simpa using hc)) hV.ne_bot
    have hVd : Nat.card V ∣ Nat.card (solvableRadical G) := Subgroup.card_dvd_of_le hVK
    have hrK : r ∣ Nat.card (solvableRadical G) := (dvd_pow_self r hc0).trans (hc ▸ hVd)
    have hrp : q.p ≠ r := by rintro rfl; exact hpK hrK
    -- a prime `x` of `π_s ∪ π_t` with `r !~ x`, `x ∣ |T|`
    obtain ⟨⟨s, hs, hos⟩, ⟨t, ht, hot⟩, h4⟩ := psl_primes d.val hP
    have n32 := psl_32 hA hO d hP G hG
    have hx : ∃ x, (IsU1 d.val x ∨ IsU2 d.val x) ∧ Nonadjacent d.Group r x ∧
        ∃ j, 3 ≤ j ∧ orderOf (q.p : ZMod x) = j * q.exponent := by
      rw [b2, b3] at hos hot
      rcases (psl_13 hA d hP).2 r hr (fun h ↦ n32 r (.inl h) hrK) (fun h ↦ n32 r (.inr h) hrK)
        with h5 | h5
      · exact ⟨s, .inl hs, h5 s hs, _, eIdx_ge hP (by rw [b4]; omega), hos⟩
      · exact ⟨t, .inr ht, h5 t ht, _, eIdx_ge hP (by rw [b5]; omega), hot⟩
    obtain ⟨x, hx, hrx, j, hj, hox⟩ := hx
    obtain ⟨x5, -, x2, x3⟩ := h4 x hx
    have hxp : x.Prime := hx.elim (·.1) (·.1)
    have hxK := n32 x hx
    have hxT : x ∣ Nat.card (Soc G) := by
      have h5 : x ∣ lieOrder d'.val * k := by
        rw [← hk]
        refine (hxp.dvd_mul.1 ?_).resolve_right hxK
        rw [card_Rbar, hcG]; exact x3
      rw [hT]
      refine (hxp.dvd_mul.1 h5).resolve_right fun h6 ↦ ?_
      have h7 := h6.trans hko
      rw [hlo] at h7
      rcases hxp.dvd_mul.1 h7 with h8 | h8
      · have := Nat.le_of_dvd hdT0 h8; omega
      · have h9 := Nat.le_of_dvd (by have := v.exponent_pos; omega) h8
        haveI := Fact.mk hxp
        have h10 : (q.p : ZMod x) ≠ 0 := by
          intro h0; rw [h0, orderOf_zero] at hox
          have := Nat.mul_pos (by omega : 0 < j) q.exponent_pos; omega
        have h11 := Nat.le_of_dvd (by omega) (ZMod.orderOf_dvd_card_sub_one h10)
        rw [hox] at h11
        have h12 := Nat.mul_le_mul_right q.exponent hj
        have := q.exponent_pos
        omega
    -- `C_G(V) ≤ K`
    have hC : centralizer (V : Set G) ≤ solvableRadical G := by
      intro g hg
      refine iii_centralizer G hAS r x hr hxp hxT hxK (hG.nonadjacent hrx) V ⊥ hV.normal
        inferInstance hV.ne_bot.bot_lt hVK c (by rw [relIndex_bot_left, hc]) g fun a ha ↦ ?_
      rw [Subgroup.mem_bot, mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
      exact (mem_centralizer_iff.1 hg a ha).symm
    obtain ⟨ρ, hρ⟩ := exists_hom_GL V f
    obtain ⟨m, hm, -⟩ := card_form hO h hG
    set M := q.exponent * (n * (n + 1) / 2) with hM
    have h5 : q.p ^ M ∣ Nat.card (GL (Fin c) (ZMod r)) := by
      have h6 : (centralizer (V : Set G)).index ∣ Nat.card (GL (Fin c) (ZMod r)) := by
        rw [← hρ, Subgroup.index_ker]; exact card_subgroup_dvd_card _
      refine Dvd.dvd.trans ?_ h6
      refine ((hp.coprime_iff_not_dvd.2 fun h7 ↦ hpK (h7.trans (card_dvd_of_le hC))).pow_left
        M).dvd_of_dvd_mul_left ?_
      rw [Subgroup.card_mul_index, hm]; exact dvd_mul_right _ _
    have h6 := gl_rPart_14 q.p r c hp hr hq hrp (by omega)
    have h7 : q.p ^ M ≤ rPart q.p (Nat.card (GL (Fin c) (ZMod r))) :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero (pow_ne_zero _ hp.ne_zero))
        (pow_dvd_rPart hp Nat.card_pos.ne' h5)
    -- `r^c ≤ v^N`
    have h8 : r ^ c ≤ v.card ^ (n + 1) := by
      have h9 : r ^ c ≤ Nat.card (solvableRadical G) := hc ▸ Nat.le_of_dvd hK0 hVd
      have h10 : Nat.card (solvableRadical G) * 8 ≤ 4 * (v.card ^ (n + 1) - 1) := by
        calc _ ≤ Nat.card (solvableRadical G) * k * (diagNumber d.val * (v.card ^ 2 - 1)) :=
              Nat.mul_le_mul (Nat.le_mul_of_pos_right _ hk0)
                (hv9.trans (Nat.le_mul_of_pos_left _ hdS))
          _ = _ := hKk
          _ ≤ _ := Nat.mul_le_mul_right _ hdT
      omega
    have h9 : (q.p ^ M) ^ 10 < (r ^ c) ^ 14 := by
      have h10 : ((q.p ^ M : ℕ) : ℝ) < (r : ℝ) ^ (1.4 * c : ℝ) :=
        lt_of_le_of_lt (by exact_mod_cast h7) h6
      have h11 := pow_lt_pow_left₀ h10 (by positivity) (n := 10) (by norm_num)
      rw [← Real.rpow_natCast ((r : ℝ) ^ (1.4 * c : ℝ)), ← Real.rpow_mul (by positivity),
        show (1.4 * c : ℝ) * ((10 : ℕ) : ℝ) = ((c * 14 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, pow_mul (r : ℝ)] at h11
      have h12 : (((q.p ^ M) ^ 10 : ℕ) : ℝ) < (((r ^ c) ^ 14 : ℕ) : ℝ) := by
        rw [Nat.cast_pow (q.p ^ M) 10, Nat.cast_pow (r ^ c) 14, Nat.cast_pow r c]; exact h11
      exact Nat.cast_lt.1 h12
    have h10 : q.p ^ M = v.card ^ (n * (n + 1)) := by
      have h11 : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
      rw [v.card_def, ← pow_mul, hvp.1, hM, hvp.2]
      congr 1
      calc 2 * v.exponent * (n * (n + 1) / 2) = v.exponent * (2 * (n * (n + 1) / 2)) := by ring
        _ = _ := by rw [h11]
    rw [h10] at h9
    have h11 := h9.trans_le (Nat.pow_le_pow_left h8 14)
    rw [← pow_mul, ← pow_mul] at h11
    have h12 := (Nat.pow_lt_pow_iff_right (by omega : 1 < v.card)).1 h11
    nlinarith

end Kourovka.Blueprint.TD
