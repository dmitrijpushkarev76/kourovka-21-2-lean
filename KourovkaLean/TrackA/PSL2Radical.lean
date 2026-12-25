import KourovkaLean.TrackA.PSL2
import TauCeti.GroupTheory.NormalSubgroup.MinimalNormal
import TauCeti.GroupTheory.NormalSubgroup.Lattice

/-!
# Vol. II, Part I, section I.2: Lemma I.4
-/

namespace Kourovka.Blueprint

open Allowed Subgroup

/-- An element of prime order `u` that commutes with no nonidentity element of the normal subgroup
`V` has `|V| ≡ 1 mod u`. -/
theorem card_modEq_one {G : Type*} [Group G] [Finite G] (V : Subgroup G) [V.Normal] {u : ℕ}
    (hu : u.Prime) (y : G) (hy : orderOf y = u) (h : ∀ v ∈ V, y * v = v * y → v = 1) :
    Nat.card V ≡ 1 [MOD u] := by
  haveI : Fact u.Prime := ⟨hu⟩
  letI : MulAction (zpowers y) V :=
    MulAction.compHom V ((MulAut.conjNormal : G →* MulAut V).comp (zpowers y).subtype)
  have hp : IsPGroup u (zpowers y) := IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hy, pow_one])
  have h1 := hp.card_modEq_card_fixedPoints V
  have h2 : Nat.card (MulAction.fixedPoints (zpowers y) V) = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    have key : ∀ v ∈ MulAction.fixedPoints (zpowers y) V, v = 1 := by
      intro v hv
      have h3 := congrArg (Subtype.val : V → G) (hv ⟨y, mem_zpowers y⟩)
      have h4 : y * v * y⁻¹ = v := h3
      exact Subtype.ext (h v v.2 (mul_inv_eq_iff_eq_mul.1 h4))
    refine ⟨⟨fun a b ↦ Subtype.ext ((key a a.2).trans (key b b.2).symm)⟩, ⟨⟨1, fun g ↦ ?_⟩⟩⟩
    exact map_one ((MulAut.conjNormal : G →* MulAut V) (g : G))
  rwa [h2] at h1

theorem lemma_I4 : Lemma_I4 := by
  intro hD hZ F _ _ h G _ hG
  obtain ⟨p, hchar⟩ := CharP.exists F
  haveI := hchar
  haveI hpf : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have hp := hpf.out
  have hNS := nonabSimple_PSL2 F h
  haveI := hNS.1
  haveI := InCl.finite hG
  obtain ⟨f, hf⟩ : ∃ n : ℕ, Nat.card F = p ^ n := by
    haveI := Fintype.ofFinite F
    obtain ⟨n, -, hn⟩ := FiniteField.card F p
    exact ⟨n, by rw [Nat.card_eq_fintype_card, hn]⟩
  have hf0 : f ≠ 0 := by rintro rfl; rw [pow_zero] at hf; omega
  obtain ⟨ho, ⟨hn1, hn2, hc1, hc2, hc3⟩, hpi, hnc, hSyl⟩ := lemma_I3 hD F p h G hG
  have hnm := nMinus_mul (F := F)
  have hnp := nPlus_mul h
  have hcard : Nat.card G = Nat.card F * (nMinus F * nPlus F * Nat.gcd 2 (Nat.card F - 1)) :=
    hG.1.trans (card_PSL2' h)
  by_contra hK
  obtain ⟨hKn, hKs, -⟩ := solvableRadicalSpec G
  haveI := hKn
  obtain ⟨V, hV, hVK⟩ := Subgroup.exists_isMinimalNormal_le hK
  haveI := hV.normal
  haveI := hKs
  haveI : Group.IsSolvable V := Group.isSolvable_of_isSolvable_injective (inclusion_injective hVK)
  set r := Monoid.exponent V with hrdef
  have hr : r.Prime := hV.prime_exponent
  haveI : Fact r.Prime := ⟨hr⟩
  have hexp : ∀ v ∈ V, v ^ r = 1 := fun v hv ↦
    congrArg Subtype.val (Monoid.pow_exponent_eq_one (⟨v, hv⟩ : V))
  have hord : ∀ v ∈ V, v ≠ 1 → orderOf v = r := fun v hv h1 ↦ orderOf_eq_prime (hexp v hv) h1
  have hpg : IsPGroup r V := fun v ↦ ⟨1, by rw [pow_one]; exact Monoid.pow_exponent_eq_one v⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 hpg
  have hVcard : Nat.card V ∣ Nat.card G := V.card_subgroup_dvd_card
  have hVne : Nat.card V ≠ 1 := fun e ↦ hV.ne_bot (Subgroup.card_eq_one.1 e)
  have hk0 : k ≠ 0 := by rintro rfl; exact hVne (by rw [hk, pow_zero])
  -- `V` is not a full Sylow subgroup
  have hnotSyl : r ∣ V.index := by
    by_contra hidx
    exact hV.ne_bot ((lemma_I1 _ _ hNS hG).2.2.1 r (hpg.toSylow hidx) hr hV.normal)
  have hci : Nat.card V * V.index = Nat.card G := V.card_mul_index
  -- a prime in another component acts without fixed points
  have hmod : ∀ u : ℕ, u.Prime → u ∣ Nat.card G → ¬ SameComp F p u r → Nat.card V ≡ 1 [MOD u] := by
    intro u hu hd hs
    haveI : Fact u.Prime := ⟨hu⟩
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' u hd
    refine card_modEq_one V hu y hy fun v hv hyv ↦ ?_
    by_contra hv1
    exact hnc y v u r hu hr (hy ▸ dvd_rfl) (hord v hv hv1 ▸ dvd_rfl) hs hyv
  have hpq : p ∣ Nat.card F := hf ▸ dvd_pow_self p hf0
  have hp1 : ¬ p ∣ Nat.card F - 1 := by
    intro hd
    have h1 := Nat.dvd_sub hpq hd
    rw [show Nat.card F - (Nat.card F - 1) = 1 by omega] at h1
    exact hp.one_lt.ne' (Nat.dvd_one.1 h1)
  have hc1' := hp.coprime_iff_not_dvd.1 hc1
  have hc2' := hp.coprime_iff_not_dvd.1 hc2
  set W := nMinus F * nPlus F * Nat.gcd 2 (Nat.card F - 1) with hWdef
  have hpW : p.Coprime W := by
    have e : W = (Nat.card F - 1) * nPlus F := by rw [← hnm, hWdef]; ring
    rw [e]; exact (hp.coprime_iff_not_dvd.2 hp1).mul_right hc2
  have hWpos : 0 < W := Nat.pos_of_ne_zero fun e ↦ by
    rw [e, mul_zero] at hcard; exact Nat.card_pos.ne' hcard
  by_cases hrp : r = p
  · -- `r = p`
    rw [hrp] at hk hnotSyl hmod
    have hkf : k < f := by
      have h1 : p ^ k ∣ p ^ f * W := by rw [← hf, ← hcard, ← hk]; exact hVcard
      have h2 : k ≤ f := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1
        ((hpW.pow_left k).dvd_of_dvd_mul_right h1)
      refine lt_of_le_of_ne h2 fun e ↦ ?_
      rw [hk, hcard, hf, e] at hci
      exact hp.coprime_iff_not_dvd.1 hpW
        (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos f) hci ▸ hnotSyl)
    have hsame : ∀ u : ℕ, u ≠ p → ¬ SameComp F p u p := by
      rintro u hup (⟨h1, -⟩ | ⟨-, h1⟩ | ⟨-, h1⟩)
      · exact hup h1
      · exact hc1' h1
      · exact hc2' h1
    by_cases h23 : p = 2 ∧ f = 3
    · obtain ⟨rfl, rfl⟩ := h23
      have hq8 : Nat.card F = 8 := by rw [hf]; norm_num
      have hn7 : nMinus F = 7 := by rw [nMinus, hq8]; norm_num
      have h7 := hmod 7 (by norm_num) ((hpi 7 (by norm_num)).2 (.inr (.inl (by rw [hn7]))))
        (hsame 7 (by norm_num))
      rw [hk] at h7
      have hk3 : k = 1 ∨ k = 2 := by omega
      rcases hk3 with e | e <;> rw [e] at h7 <;> exact absurd h7 (by decide)
    · obtain ⟨u, hu, hou⟩ := hZ p (2 * f) hp.two_le (by omega) (by intro e; simp at e)
        (by intro e; simp at e; exact h23 ⟨e.1, by omega⟩) (by rintro m ⟨e, -⟩; omega)
      haveI : Fact u.Prime := ⟨hu⟩
      have h1 : (p : ZMod u) ^ f = -1 := by
        have h2 : ((p : ZMod u) ^ f) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm, ← hou]; exact pow_orderOf_eq_one _
        refine (sq_eq_one_iff.1 h2).resolve_left fun h3 ↦ ?_
        have := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h3)
        omega
      have hup1 : u ∣ Nat.card F + 1 := by
        rw [← CharP.cast_eq_zero_iff (ZMod u) u, hf]; push_cast; rw [h1, neg_add_cancel]
      have hu2 : u ≠ 2 := by
        rintro rfl
        have h3 : (p : ZMod 2) ^ f = 1 := by rw [h1]; exact ZMod.neg_eq_self_mod_two 1
        have := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h3)
        omega
      have hun : u ∣ nPlus F := by
        rw [← hnp] at hup1
        refine (hu.dvd_mul.1 hup1).resolve_right fun h3 ↦ hu2 ?_
        exact (Nat.prime_dvd_prime_iff_eq hu Nat.prime_two).1 (h3.trans (Nat.gcd_dvd_left _ _))
      have h4 := hmod u hu ((hpi u hu).2 (.inr (.inr hun)))
        (hsame u (by rintro rfl; exact hc2' hun))
      rw [hk, ← ZMod.natCast_eq_natCast_iff] at h4
      push_cast at h4
      have := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h4)
      omega
  · have hsame : ¬ SameComp F p p r := by
      rintro (⟨-, h1⟩ | ⟨h1, -⟩ | ⟨h1, -⟩)
      · exact hrp h1
      · exact hc1' h1
      · exact hc2' h1
    have hpG : p ∣ Nat.card G := (hpi p hp).2 (.inl rfl)
    by_cases hf2 : 2 ≤ f
    · -- a noncyclic subgroup of order `p²`
      obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
      obtain ⟨hPc, hPe⟩ := hSyl P
      obtain ⟨E, hE, hEP⟩ := Sylow.exists_subgroup_card_pow_prime_le hp (n := 2) (P : Subgroup G)
        (by rw [show Nat.card (P : Subgroup G) = p ^ f from hPc.trans hf]; exact pow_dvd_pow p hf2)
      haveI : IsMulCommutative V := hV.isMulCommutative
      haveI : Nontrivial V := (nontrivial_iff_ne_bot V).2 hV.ne_bot
      letI : CommGroup V :=
        { (inferInstance : Group V) with mul_comm := (IsMulCommutative.is_comm (M := V)).comm }
      obtain ⟨e, he, v, hv, hev⟩ := lemma_I2 E V p r
        ((MulAut.conjNormal : G →* MulAut V).comp E.subtype) hp hr hrp hE
        (fun e ↦ Subtype.ext (hPe e (hEP e.2))) (fun v ↦ Subtype.ext (hexp v v.2))
      have h1 : (e : G) * v * (e : G)⁻¹ = v := congrArg (Subtype.val : V → G) hev
      have he' : orderOf (e : G) = p :=
        orderOf_eq_prime (hPe e (hEP e.2)) fun h2 ↦ he (Subtype.ext h2)
      have hv' : orderOf (v : G) = r := hord v v.2 fun h2 ↦ hv (Subtype.ext h2)
      exact hnc e v p r hp hr (he' ▸ dvd_rfl) (hv' ▸ dvd_rfl) hsame (mul_inv_eq_iff_eq_mul.1 h1)
    · -- `q = p`
      have hf1 : f = 1 := by omega
      rw [hf1, pow_one] at hf
      have h1 := hmod p hp hpG hsame
      have hVp : p + 1 ≤ r ^ k := by
        rw [hk] at h1 hVne
        have h2 : 1 ≤ r ^ k := Nat.one_le_pow _ _ hr.pos
        have h3 := (Nat.modEq_iff_dvd' h2).1 h1.symm
        have := Nat.le_of_dvd (by omega) h3
        omega
      have hpodd : p % 2 = 1 := by
        rcases hp.eq_two_or_odd with h2 | h2
        · omega
        · exact h2
      have hg : Nat.gcd 2 (Nat.card F - 1) = 2 := by
        rcases gcd_two_cases (Nat.card F - 1) with ⟨-, h2⟩ | ⟨h2, -⟩
        · omega
        · exact h2
      rw [hg] at hnm hnp hWdef
      have hVW : r ^ k ∣ W := by
        have h2 : r ^ k ∣ p * W := by rw [← hf, ← hcard, ← hk]; exact hVcard
        exact (((Nat.coprime_primes hr hp).2 hrp).pow_left k).dvd_of_dvd_mul_left h2
      have hle : ∀ m : ℕ, 0 < m → m ≤ p → ¬ r ^ k ∣ m := fun m h0 h2 h3 ↦ by
        have := Nat.le_of_dvd h0 h3; omega
      by_cases hr2 : r = 2
      · rw [hr2] at hVW hle hVp hnotSyl hk
        rcases Nat.even_or_odd (nMinus F) with h2 | h2
        · -- `n₊` is odd
          have h3 : (2 : ℕ).Coprime (nPlus F) := by
            rw [Nat.coprime_two_left, Nat.odd_iff]
            have := Nat.even_iff.1 h2; omega
          refine hle (nMinus F * 2) (by omega) (by omega) ?_
          refine (h3.pow_left k).dvd_of_dvd_mul_right (n := nPlus F) ?_
          rw [show nMinus F * 2 * nPlus F = W by rw [hWdef]; ring]; exact hVW
        · have h3 : 2 ^ k ∣ nPlus F * 2 := by
            refine ((Nat.coprime_two_left.2 h2).pow_left k).dvd_of_dvd_mul_left
              (m := nMinus F) ?_
            rw [show nMinus F * (nPlus F * 2) = W by rw [hWdef]; ring]; exact hVW
          have h4 : 2 ^ k = nPlus F * 2 := by
            have := Nat.le_of_dvd (by omega) h3; omega
          have h5 : V.index = p * nMinus F := by
            rw [hk, hcard, h4, hf, hWdef] at hci
            exact Nat.eq_of_mul_eq_mul_left (show 0 < nPlus F * 2 by omega)
              (hci.trans (by ring))
          rw [h5] at hnotSyl
          have h6 : Odd (p * nMinus F) := (Nat.odd_iff.2 hpodd).mul h2
          exact (Nat.not_even_iff_odd.2 h6) (even_iff_two_dvd.2 hnotSyl)
      · have hr2' : r.Coprime 2 := (Nat.coprime_primes hr Nat.prime_two).2 hr2
        have h2 : r ^ k ∣ nMinus F * nPlus F := (hr2'.pow_left k).dvd_of_dvd_mul_right (hWdef ▸ hVW)
        by_cases h3 : r ∣ nMinus F
        · have h4 : r.Coprime (nPlus F) := Nat.Coprime.coprime_dvd_left h3 hc3
          exact hle (nMinus F) (by omega) (by omega) ((h4.pow_left k).dvd_of_dvd_mul_right h2)
        · have h4 : r.Coprime (nMinus F) := hr.coprime_iff_not_dvd.2 h3
          exact hle (nPlus F) (by omega) (by omega) ((h4.pow_left k).dvd_of_dvd_mul_left h2)

end Kourovka.Blueprint
