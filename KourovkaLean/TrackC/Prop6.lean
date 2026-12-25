import KourovkaLean.TrackC.Pairs

/-!
# Vol. II, Part VII, Proposition 6, numerical part: `T` sporadic or the Tits group
-/

namespace Kourovka.Blueprint

open TauCeti Allowed Finset

/-- The primes that divide the orders of the sporadic groups and of the Tits group. -/
def spPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 59, 67, 71]

/-- The orders `mf` that are left: "mf is in {8,10,12,14,18,20,28,36,58,66}". -/
theorem mf_mem {u v : ℕ} (hu : u ∈ spPrimes) (h : orderOf (2 : ZMod u) = v) (h8 : 8 ≤ v)
    (he : Even v) : v ∈ [8, 10, 12, 14, 18, 20, 28, 36, 58, 66] := by
  have key : ∀ x ∈ [(3, 2), (5, 4), (7, 3), (11, 10), (13, 12), (17, 8), (19, 18), (23, 11),
      (29, 28), (31, 5), (37, 36), (41, 20), (43, 14), (47, 23), (59, 58), (67, 66), (71, 35)],
      0 < x.2 ∧ 2 ^ x.2 % x.1 = 1 % x.1 ∧ ∀ k < x.2, 0 < k → 2 ^ k % x.1 ≠ 1 % x.1 := by
    decide +kernel
  have key2 : ∀ x ∈ [(3, 2), (5, 4), (7, 3), (11, 10), (13, 12), (17, 8), (19, 18), (23, 11),
      (29, 28), (31, 5), (37, 36), (41, 20), (43, 14), (47, 23), (59, 58), (67, 66), (71, 35)],
      8 ≤ x.2 → x.2 % 2 = 0 → x.2 ∈ [8, 10, 12, 14, 18, 20, 28, 36, 58, 66] := by decide +kernel
  have key3 : ∀ u ∈ spPrimes, u = 2 ∨ ∃ x ∈ [(3, 2), (5, 4), (7, 3), (11, 10), (13, 12), (17, 8),
      (19, 18), (23, 11), (29, 28), (31, 5), (37, 36), (41, 20), (43, 14), (47, 23), (59, 58),
      (67, 66), (71, 35)], x.1 = u := by decide +kernel
  rcases key3 u hu with rfl | ⟨x, hx, rfl⟩
  · have h0 : (2 : ZMod 2) = 0 := by decide
    rw [h0, orderOf_zero] at h
    omega
  · obtain ⟨h1, h2, h3⟩ := key x hx
    have h4 : orderOf (2 : ZMod x.1) = x.2 := by
      have := orderOf_of_check h1 h2 h3
      simpa using this
    rw [← h, h4]
    exact key2 x hx (by omega) (Nat.even_iff.1 (by rw [← h4, h]; exact he))

/-- The check for one group of order `t` with `|Out| = o`: for `mf ≤ 20` either `w ∤ |T|`, or
`|T| ∤ |S|`, or one of the primes 17, 31, 73 contradicts (K-). -/
def spCheck (t o : ℕ) : Bool :=
  sList.all fun S ↦ decide (20 < S.1.m S.2.1 * S.2.2) ||
    (!decide (wtab (S.1.m S.2.1 * S.2.2) ∣ t) || (!decide (t ∣ S.1.order S.2.1 S.2.2) ||
      [17, 31, 73].any fun r ↦ [1, 2].any fun a ↦
        decide (¬ r ∣ gapC S.1 S.2.1 S.2.2 ∧ ¬ r ∣ t ∧ ¬ r ∣ o ∧ r ^ a ∣ S.1.order S.2.1 S.2.2 ∧
          ¬ r ^ (a + 1) ∣ S.1.order S.2.1 S.2.2 ∧
          ∀ k ∈ Icc 1 a, r ^ k % wtab (S.1.m S.2.1 * S.2.2) ≠ 1 % wtab (S.1.m S.2.1 * S.2.2))))

theorem not_numCond (hZ : Ext_Zsigmondy) {E : EvenFamily} {n f : ℕ} (h : GapRange E n f) {t o : ℕ}
    (h1 : t ∣ spPrimes.prod ^ 46) (h2 : ¬ 113 ∣ t ∧ ¬ 109 ∣ t ∧ ¬ 3033169 ∣ t ∧ ¬ 20857 ∣ t)
    (h3 : spCheck t o = true) : ¬ NumCond E n f t o := by
  rintro ⟨a1, a2, -, -, a5⟩
  obtain ⟨b3, hf, b6, b7, b8, he⟩ := range_bounds h
  obtain ⟨u, hu, ho2, ho, -⟩ := gap_prime hZ E n f h
  have hut := a1 u hu ho
  have hmem : u ∈ spPrimes := by
    obtain ⟨p, hp, hd⟩ := (hu.prime.dvd_prod_iff).1 (hu.dvd_of_dvd_pow (hut.trans h1))
    have hpr : ∀ p ∈ spPrimes, p.Prime := by decide +kernel
    rwa [(Nat.prime_dvd_prime_iff_eq hu (hpr p hp)).1 hd]
  have hv := mf_mem hmem ho2 (mf_ge h) (he.mul_right f)
  -- a second primitive prime
  have big : ∀ w v : ℕ, w.Prime → 0 < v → 2 ^ v % w = 1 % w →
      (∀ k < v, 0 < k → 2 ^ k % w ≠ 1 % w) → E.m n * f = v → w ∣ t := by
    intro w v hw hv0 c1 c2 hmf
    refine a1 w hw (orderOf_two_pow hf ?_)
    rw [hmf]
    simpa using orderOf_of_check hv0 c1 c2
  have hle : E.m n * f ≤ 20 := by
    by_contra hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with hv | hv | hv | hv | hv | hv | hv | hv | hv | hv
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact h2.1 (big 113 28 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) hv)
    · exact h2.2.1 (big 109 36 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) hv)
    · exact h2.2.2.1 (big 3033169 58 (by norm_num) (by norm_num) (by decide +kernel)
        (by decide +kernel) hv)
    · exact h2.2.2.2 (big 20857 66 (by norm_num) (by norm_num) (by decide +kernel)
        (by decide +kernel) hv)
  have hS := mem_sList h (by omega)
  obtain ⟨w1, w2⟩ := wtab_spec hS
  have hwt := a1 _ w1 w2
  have h4 := List.all_eq_true.1 h3 _ hS
  have hle' : ¬ 20 < E.m n * f := by omega
  simp only [hle', hwt, a2, decide_true, decide_false, Bool.not_true, Bool.false_or] at h4
  obtain ⟨r, hr, h5⟩ := List.any_eq_true.1 h4
  obtain ⟨a, ha, h6⟩ := List.any_eq_true.1 h5
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := of_decide_eq_true h6
  have hr' : r.Prime ∧ r ≠ 2 := by
    have : ∀ r ∈ [17, 31, 73], r.Prime ∧ r ≠ 2 := by decide +kernel
    exact this r hr
  have ha' : 1 ≤ a := by
    have : ∀ a ∈ [1, 2], 1 ≤ a := by decide
    exact this a ha
  exact a5 ⟨r, kills_of_check (by omega) hf w1 w2 hr'.1 hr'.2 c1 c2 c3 ha' c4 c5 c6⟩

theorem prop6_num : Prop6_num := by
  intro hZ E n f h
  refine ⟨fun s ↦ ?_, ?_⟩
  · have key : ∀ s : SporadicName, sporadicOrder s ∣ spPrimes.prod ^ 46 ∧
        (¬ 113 ∣ sporadicOrder s ∧ ¬ 109 ∣ sporadicOrder s ∧ ¬ 3033169 ∣ sporadicOrder s ∧
          ¬ 20857 ∣ sporadicOrder s) ∧ spCheck (sporadicOrder s) (sporadicOut s) = true := by
      intro s; cases s <;> decide +kernel
    obtain ⟨k1, k2, k3⟩ := key s
    exact not_numCond hZ h k1 k2 k3
  · exact not_numCond hZ h (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Kourovka.Blueprint
