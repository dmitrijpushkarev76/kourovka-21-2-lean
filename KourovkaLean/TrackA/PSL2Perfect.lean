import KourovkaLean.TrackA.PSL2
import TauCeti.GroupTheory.Solvable.Basic

/-!
# Vol. II, Part I, section I.2: Lemma I.5
-/

namespace Kourovka.Blueprint

open Allowed Subgroup

/-- A finite group that is not perfect has a normal subgroup of prime index. -/
theorem exists_normal_prime_index {G : Type*} [Group G] [Finite G] (h : commutator G ≠ ⊤) :
    ∃ M : Subgroup G, M.Normal ∧ M.index.Prime := by
  haveI : Group.IsSolvable (G ⧸ commutator G) :=
    Group.isSolvable_of_comm fun a b ↦ by
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq, _root_.commutator_def]
      have := commutator_mem_commutator (mem_top b⁻¹) (mem_top a⁻¹)
      rw [commutatorElement_def] at this
      simpa [mul_assoc] using this
  obtain ⟨N, hN, -, hp⟩ := Subgroup.exists_normal_le_index_prime (commutator G) h
  exact ⟨N, hN, hp⟩

/-- The nonidentity elements in the conjugates of `A` number at most `(|A| - 1) |S| / |N(A)|`. -/
theorem card_conj_mul_normalizer {S : Type*} [Group S] [Finite S] (A : Subgroup S) (U : Set S)
    (hU : ∀ u ∈ U, u ≠ 1 ∧ ∃ g : S, g * u * g⁻¹ ∈ A) :
    Nat.card U * Nat.card (normalizer (A : Set S)) ≤ (Nat.card A - 1) * Nat.card S := by
  classical
  have h1 : Nat.card {a : A // a ≠ 1} = Nat.card A - 1 := by
    haveI := Fintype.ofFinite A
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    simpa using Fintype.card_subtype_compl (fun a : A ↦ a = 1)
  choose! g hg using fun u hu ↦ (hU u hu).2
  rw [← h1, ← Nat.card_prod, ← Nat.card_prod]
  refine Nat.card_le_card_of_injective (fun z : U × normalizer (A : Set S) ↦
    ((⟨⟨z.2 * (g z.1 * z.1 * (g z.1)⁻¹) * (z.2 : S)⁻¹,
        (mem_normalizer_iff.1 z.2.2 _).1 (hg z.1 z.1.2)⟩, fun e ↦ (hU z.1 z.1.2).1 ?_⟩,
      (z.2 : S) * g z.1) : {a : A // a ≠ 1} × S)) ?_
  · have e := congrArg Subtype.val e
    exact conj_eq_one_iff.1 (conj_eq_one_iff.1 e)
  · rintro ⟨u, n⟩ ⟨u', n'⟩ h
    have h2 : (n : S) * g u = n' * g u' := congrArg Prod.snd h
    have h3 : (n : S) * (g u * u * (g u)⁻¹) * (n : S)⁻¹ =
        n' * (g u' * u' * (g u')⁻¹) * (n' : S)⁻¹ :=
      congrArg (fun z : {a : A // a ≠ 1} × S ↦ ((z.1.1 : A) : S)) h
    have h4 : (u : S) = u' := by
      have e1 : (n : S) * (g u * u * (g u)⁻¹) * (n : S)⁻¹ = (n * g u) * u * (n * g u)⁻¹ := by group
      have e2 : (n' : S) * (g u' * u' * (g u')⁻¹) * (n' : S)⁻¹ =
          (n' * g u') * u' * (n' * g u')⁻¹ := by group
      rw [e1, e2, ← h2] at h3
      exact mul_left_cancel (mul_right_cancel h3)
    have h5 : u = u' := Subtype.ext h4
    subst h5
    exact Prod.ext rfl (Subtype.ext (mul_right_cancel h2))

theorem lemma_I5 : Lemma_I5 := by
  intro hD F _ _ h G _ hG
  obtain ⟨p, hchar⟩ := CharP.exists F
  haveI := hchar
  haveI hpf : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have hp := hpf.out
  have hNS := nonabSimple_PSL2 F h
  haveI := hNS.1
  haveI := InCl.finite hG
  by_contra hne
  obtain ⟨M, hM, hr⟩ := exists_normal_prime_index hne
  have hcount := (lemma_I1 _ _ hNS hG).2.2.2 _ M hr hM rfl
  obtain ⟨ho, ⟨hn1, hn2, hc1, hc2, hc3⟩, hpi, -, -⟩ := lemma_I3 hD F p h G hG
  set r := M.index with hrdef
  have hrG : r ∣ Nat.card G := M.index_dvd_card
  obtain ⟨A, B, -, -, hA, hB, hNA, hNB, hSyl, hP, hu⟩ := hD F p h
  have hd : 0 < Nat.gcd 2 (Nat.card F - 1) := Nat.gcd_pos_of_pos_left _ (by norm_num)
  have hA' : Nat.card A = nMinus F := Nat.eq_of_mul_eq_mul_right hd (hA.trans nMinus_mul.symm)
  have hB' : Nat.card B = nPlus F := Nat.eq_of_mul_eq_mul_right hd (hB.trans (nPlus_mul h).symm)
  have hSpos : 0 < Nat.card (PSL2 F) := Nat.card_pos
  -- the elements of order divisible by `r`
  let U : Set (PSL2 F) := {x | ¬ (orderOf x).Coprime r}
  have hsplit : Nat.card {y : PSL2 F // (orderOf y).Coprime r} + Nat.card U =
      Nat.card (PSL2 F) := by
    classical
    haveI := Fintype.ofFinite (PSL2 F)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have := Fintype.card_subtype_compl (fun y : PSL2 F ↦ (orderOf y).Coprime r)
    have h2 := Fintype.card_subtype_le (fun y : PSL2 F ↦ (orderOf y).Coprime r)
    change _ + Fintype.card {x : PSL2 F // ¬ (orderOf x).Coprime r} = _
    omega
  have hUr : ∀ x ∈ U, x ≠ 1 ∧ r ∣ orderOf x := by
    intro x hx
    have h1 : r ∣ orderOf x := by
      by_contra hnd
      exact hx ((hr.coprime_iff_not_dvd.2 hnd).symm)
    refine ⟨?_, h1⟩
    rintro rfl
    rw [orderOf_one] at h1; exact hr.one_lt.ne' (Nat.dvd_one.1 h1)
  have hdiv2 : Nat.card (PSL2 F) / r ≤ Nat.card (PSL2 F) / 2 := Nat.div_le_div_left hr.two_le two_pos
  have hconj : ∀ (C : Subgroup (PSL2 F)) (g x : PSL2 F), x ∈ C.map (MulAut.conj g).toMonoidHom →
      g⁻¹ * x * g⁻¹⁻¹ ∈ C := by
    rintro C g x ⟨y, hy, rfl⟩
    simpa [mul_assoc] using hy
  have hord : ∀ (C : Subgroup (PSL2 F)) (g x : PSL2 F), x ∈ C.map (MulAut.conj g).toMonoidHom →
      orderOf x ∣ Nat.card C := by
    rintro C g x ⟨y, hy, rfl⟩
    have : orderOf ((MulAut.conj g).toMonoidHom y) = orderOf y := (MulAut.conj g).orderOf_eq y
    rw [this]; exact Subgroup.orderOf_dvd_natCard C hy
  -- the case of a prime dividing `n_e`
  have key : ∀ C : Subgroup (PSL2 F),
      Nat.card ↥(normalizer (C : Set (PSL2 F))) = 2 * Nat.card C →
      (∀ x ∈ U, ∃ g : PSL2 F, x ∈ C.map (MulAut.conj g).toMonoidHom) → False := by
    intro C hN hx
    have h1 := card_conj_mul_normalizer C U fun x hxU ↦ by
      obtain ⟨g, hg⟩ := hx x hxU
      exact ⟨(hUr x hxU).1, g⁻¹, hconj C g x hg⟩
    rw [hN] at h1
    have hCpos : 0 < Nat.card C := Nat.card_pos
    have h2 : 2 * Nat.card U < Nat.card (PSL2 F) := by
      by_contra hcon
      push Not at hcon
      have h3 : Nat.card (PSL2 F) * Nat.card C ≤ (Nat.card C - 1) * Nat.card (PSL2 F) := by
        refine le_trans ?_ h1
        calc _ ≤ 2 * Nat.card U * Nat.card C := Nat.mul_le_mul_right _ hcon
          _ = _ := by ring
      have h4 : (Nat.card C - 1) * Nat.card (PSL2 F) < Nat.card C * Nat.card (PSL2 F) :=
        Nat.mul_lt_mul_of_pos_right (by omega) hSpos
      rw [mul_comm] at h3; omega
    omega
  rcases (hpi r hr).1 hrG with hrp | hrA | hrB
  · -- `r = p`
    obtain ⟨P⟩ : Nonempty (Sylow p (PSL2 F)) := inferInstance
    have hidx : Nat.card (Sylow p (PSL2 F)) * Nat.card (normalizer (P : Set (PSL2 F))) =
        Nat.card (PSL2 F) := by
      rw [Sylow.card_eq_index_normalizer P, mul_comm]; exact card_mul_index _
    have h1 := card_conj_mul_normalizer (P : Subgroup (PSL2 F)) U fun x hxU ↦ by
      obtain ⟨hx1, hxr⟩ := hUr x hxU
      refine ⟨hx1, ?_⟩
      obtain ⟨H, ⟨hxH, hH⟩, -⟩ := hu x hx1
      rcases hH with ⟨Q, rfl⟩ | ⟨g, rfl⟩ | ⟨g, rfl⟩
      · obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (PSL2 F) Q P
        refine ⟨g, ?_⟩
        have : g * x * g⁻¹ ∈ g • Q := by
          rw [Sylow.smul_def]
          exact ⟨x, hxH, by simp⟩
        rwa [hg] at this
      · exact absurd ((hrp ▸ hxr).trans (hA' ▸ hord A g x hxH)) ((hp.coprime_iff_not_dvd).1 hc1)
      · exact absurd ((hrp ▸ hxr).trans (hB' ▸ hord B g x hxH)) ((hp.coprime_iff_not_dvd).1 hc2)
    have hPq : Nat.card (P : Subgroup (PSL2 F)) = Nat.card F := (hP P).1
    rw [hSyl] at hidx
    have h2 : Nat.card U ≤ (Nat.card F - 1) * (Nat.card F + 1) := by
      have hNpos : 0 < Nat.card (normalizer (P : Set (PSL2 F))) := Nat.card_pos
      apply Nat.le_of_mul_le_mul_right _ hNpos
      refine h1.trans (le_of_eq ?_)
      rw [hPq, ← hidx]; ring
    have h3 := card_PSL2 F
    set q := Nat.card F with hq
    set N := Nat.card (PSL2 F)
    set W := (q - 1) * (q + 1)
    have hWpos : 0 < W := Nat.mul_pos (by omega) (by omega)
    have h4 : N ≤ N / r + W := by omega
    rcases gcd_two_cases (q - 1) with ⟨e, h5⟩ | ⟨e, h5⟩ <;> rw [e] at h3
    · have : 4 * W ≤ q * W := Nat.mul_le_mul_right _ h
      omega
    · -- `q` is odd, so `r = p ≥ 3`
      have hr3 : 3 ≤ r := by
        have := hr.two_le
        rcases this.lt_or_eq with h6 | h6
        · exact h6
        · exfalso
          haveI := Fintype.ofFinite F
          obtain ⟨n, hn, hcard⟩ := FiniteField.card F p
          have h7 : 2 ∣ q := by
            rw [hq, Nat.card_eq_fintype_card, hcard, ← hrp, ← h6]
            exact dvd_pow_self 2 n.ne_zero
          omega
      have h6 : N / r ≤ N / 3 := Nat.div_le_div_left hr3 (by norm_num)
      have : 4 * W ≤ q * W := Nat.mul_le_mul_right _ h
      omega
  · refine key A hNA fun x hxU ↦ ?_
    obtain ⟨hx1, hxr⟩ := hUr x hxU
    obtain ⟨H, ⟨hxH, hH⟩, -⟩ := hu x hx1
    rcases hH with ⟨Q, rfl⟩ | ⟨g, rfl⟩ | ⟨g, rfl⟩
    · have : r ∣ p := hxr.trans (orderOf_dvd_of_pow_eq_one ((hP Q).2.1 x hxH))
      exact absurd (Nat.dvd_one.1 (hc1 ▸ Nat.dvd_gcd this hrA)) hr.one_lt.ne'
    · exact ⟨g, hxH⟩
    · exact absurd (Nat.dvd_one.1 (hc3 ▸ Nat.dvd_gcd hrA (hxr.trans (hB' ▸ hord B g x hxH))))
        hr.one_lt.ne'
  · refine key B hNB fun x hxU ↦ ?_
    obtain ⟨hx1, hxr⟩ := hUr x hxU
    obtain ⟨H, ⟨hxH, hH⟩, -⟩ := hu x hx1
    rcases hH with ⟨Q, rfl⟩ | ⟨g, rfl⟩ | ⟨g, rfl⟩
    · have : r ∣ p := hxr.trans (orderOf_dvd_of_pow_eq_one ((hP Q).2.1 x hxH))
      exact absurd (Nat.dvd_one.1 (hc2 ▸ Nat.dvd_gcd this hrB)) hr.one_lt.ne'
    · exact absurd (Nat.dvd_one.1 (hc3 ▸ Nat.dvd_gcd (hxr.trans (hA' ▸ hord A g x hxH)) hrB))
        hr.one_lt.ne'
    · exact ⟨g, hxH⟩

end Kourovka.Blueprint
