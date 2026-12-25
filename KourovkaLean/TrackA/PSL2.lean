import KourovkaLean.TrackA.General
import KourovkaLean.Item1.Bridge
import KourovkaLean.Item1.SolvableRadical
import KourovkaLean.Lib.Normal
import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Vol. II, Part I, section I.2: Lemma I.3 and the order of `PSL(2,q)`
-/

namespace Kourovka.Blueprint

open Allowed Subgroup

theorem gcd_dvd_succ {q : ℕ} (hq : 4 ≤ q) : Nat.gcd 2 (q - 1) ∣ q + 1 := by
  have h1 := Nat.gcd_dvd_left 2 (q - 1)
  have h2 := Nat.gcd_dvd_right 2 (q - 1)
  have : q + 1 = (q - 1) + 2 := by omega
  rw [this]; exact dvd_add h2 h1

theorem nMinus_mul {F : Type} : nMinus F * Nat.gcd 2 (Nat.card F - 1) = Nat.card F - 1 :=
  Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)

theorem nPlus_mul {F : Type} (h : 4 ≤ Nat.card F) :
    nPlus F * Nat.gcd 2 (Nat.card F - 1) = Nat.card F + 1 :=
  Nat.div_mul_cancel (gcd_dvd_succ h)

theorem gcd_two_cases (m : ℕ) : (Nat.gcd 2 m = 1 ∧ m % 2 = 1) ∨ (Nat.gcd 2 m = 2 ∧ m % 2 = 0) := by
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · exact .inr ⟨Nat.gcd_eq_left (Nat.dvd_of_mod_eq_zero h), h⟩
  · refine .inl ⟨?_, h⟩
    rw [← Nat.coprime_iff_gcd_eq_one, Nat.coprime_two_left]; exact Nat.odd_iff.2 h

theorem one_lt_n {F : Type} (h : 4 ≤ Nat.card F) : 1 < nMinus F ∧ 1 < nPlus F := by
  have h1 := nMinus_mul (F := F)
  have h2 := nPlus_mul h
  rcases gcd_two_cases (Nat.card F - 1) with ⟨e, h3⟩ | ⟨e, h3⟩ <;> rw [e] at h1 h2 <;> omega

theorem coprime_n {F : Type} (h : 4 ≤ Nat.card F) : (nMinus F).Coprime (nPlus F) := by
  have h1 := nMinus_mul (F := F)
  have h2 := nPlus_mul h
  rcases gcd_two_cases (Nat.card F - 1) with ⟨e, h3⟩ | ⟨e, h3⟩ <;> rw [e] at h1 h2
  · have e1 : nPlus F = nMinus F + 2 := by omega
    rw [e1, Nat.coprime_self_add_right, Nat.coprime_two_right, Nat.odd_iff]; omega
  · have e1 : nPlus F = nMinus F + 1 := by omega
    rw [e1]; simp

theorem coprime_char {F : Type} {p f : ℕ} (hp : p.Prime) (hf : f ≠ 0) (hq : Nat.card F = p ^ f)
    (h : 4 ≤ Nat.card F) : p.Coprime (nMinus F) ∧ p.Coprime (nPlus F) := by
  have hd : p ∣ Nat.card F := hq ▸ dvd_pow_self p hf
  constructor
  · rw [hp.coprime_iff_not_dvd]; intro hn
    have h1 : p ∣ Nat.card F - 1 := nMinus_mul (F := F) ▸ hn.mul_right _
    have : p ∣ 1 := by
      have := (Nat.dvd_sub hd h1); rwa [show Nat.card F - (Nat.card F - 1) = 1 by omega] at this
    exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  · rw [hp.coprime_iff_not_dvd]; intro hn
    have h1 : p ∣ Nat.card F + 1 := nPlus_mul h ▸ hn.mul_right _
    exact hp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right hd).1 h1))

theorem exists_sq_ne_one {F : Type} [Field F] [Finite F] (h : 4 ≤ Nat.card F) :
    ∃ a : F, a ≠ 0 ∧ a ^ 2 ≠ 1 := by
  by_contra hc
  push Not at hc
  have : (Set.univ : Set F) ⊆ ({0, 1, -1} : Set F) := by
    intro a _
    by_cases ha : a = 0
    · simp [ha]
    · rcases sq_eq_one_iff.1 (hc a ha) with h1 | h1 <;> simp [h1]
  have h1 := Set.ncard_le_ncard this (Set.toFinite _)
  rw [Set.ncard_univ] at h1
  have h2 : ({0, 1, -1} : Set F).ncard ≤ 3 :=
    (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ ((Set.ncard_insert_le _ _).trans (by simp)))
  omega

/-- `PSL(2,q)`, `q ≥ 4`, is a finite nonabelian simple group. -/
theorem nonabSimple_PSL2 (F : Type) [Field F] [Finite F] (h : 4 ≤ Nat.card F) :
    NonabSimple (PSL2 F) := by
  classical
  have hs : IsSimpleGroup (PSL2 F) :=
    Matrix.ProjectiveSpecialLinearGroup.rank_two_simple h
  refine ⟨inferInstance, hs, ?_⟩
  by_contra hc
  push Not at hc
  have h1 := SL2Simple.PSL_commutator_eq_top (exists_sq_ne_one h)
  have h2 : commutator (PSL2 F) = ⊥ := by
    rw [commutator_def, commutator_eq_bot_iff_le_centralizer]
    intro a _
    rw [mem_centralizer_iff]
    exact fun b _ ↦ hc b a
  exact bot_ne_top (h2.symm.trans h1)

/-- `|PSL(2,q)| · gcd(2,q-1) = q (q-1) (q+1)`. -/
theorem card_PSL2 (F : Type) [Field F] [Finite F] :
    Nat.card (PSL2 F) * Nat.gcd 2 (Nat.card F - 1) =
      Nat.card F * ((Nat.card F - 1) * (Nat.card F + 1)) := by
  classical
  haveI := Fintype.ofFinite F
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  have h1 : Nat.card (Matrix.SpecialLinearGroup (Fin 2) F) =
      Nat.card F * ((Nat.card F - 1) * (Nat.card F + 1)) := by
    rw [Matrix.card_SL_field, Fin.prod_univ_two, ← Nat.card_eq_fintype_card (α := F)]
    obtain ⟨m, hm⟩ : ∃ m, Nat.card F = m + 1 := ⟨Nat.card F - 1, by omega⟩
    rw [hm] at hq ⊢
    apply Nat.div_eq_of_eq_mul_left (by omega)
    have e1 : (m + 1) ^ 2 - (m + 1) ^ ((0 : Fin 2) : ℕ) = m * (m + 2) := by
      apply Nat.sub_eq_of_eq_add; simp; ring
    have e2 : (m + 1) ^ 2 - (m + 1) ^ ((1 : Fin 2) : ℕ) = (m + 1) * m := by
      apply Nat.sub_eq_of_eq_add; simp; ring
    rw [e1, e2]; simp only [Nat.add_sub_cancel]; ring
  have h2 : Nat.card (center (Matrix.SpecialLinearGroup (Fin 2) F)) =
      Nat.gcd 2 (Nat.card F - 1) := by
    rw [Nat.card_congr Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity.toEquiv]
    have := IsCyclic.card_powMonoidHom_ker (G := Fˣ) 2
    rw [Nat.card_units, Nat.gcd_comm] at this
    rw [← this]
    simp [rootsOfUnity]
  rw [← h1, ← h2]
  exact (card_eq_card_quotient_mul_card_subgroup _).symm

theorem card_PSL2' {F : Type} [Field F] [Finite F] (h : 4 ≤ Nat.card F) :
    Nat.card (PSL2 F) = Nat.card F * (nMinus F * nPlus F * Nat.gcd 2 (Nat.card F - 1)) := by
  have h1 := card_PSL2 F
  have hd : 0 < Nat.gcd 2 (Nat.card F - 1) := Nat.gcd_pos_of_pos_left _ (by norm_num)
  apply Nat.eq_of_mul_eq_mul_right hd
  have h2 := nMinus_mul (F := F)
  have h3 := nPlus_mul h
  generalize Nat.gcd 2 (Nat.card F - 1) = e at *
  rw [h1, ← h3, ← h2]; ring

/-- The order of a nonidentity element of `PSL(2,q)`. -/
theorem order_PSL2 (hD : Ext_Dickson) (F : Type) [Field F] [Finite F] (p : ℕ) [Fact p.Prime]
    [CharP F p] (h : 4 ≤ Nat.card F) (x : PSL2 F) (hx : x ≠ 1) :
    orderOf x = p ∨ orderOf x ∣ nMinus F ∨ orderOf x ∣ nPlus F := by
  obtain ⟨A, B, -, -, hA, hB, -, -, -, hP, hu⟩ := hD F p h
  have hd : 0 < Nat.gcd 2 (Nat.card F - 1) := Nat.gcd_pos_of_pos_left _ (by norm_num)
  have hA' : Nat.card A = nMinus F := Nat.eq_of_mul_eq_mul_right hd (hA.trans nMinus_mul.symm)
  have hB' : Nat.card B = nPlus F := Nat.eq_of_mul_eq_mul_right hd (hB.trans (nPlus_mul h).symm)
  have hcj : ∀ (C : Subgroup (PSL2 F)) (g : PSL2 F), x ∈ C.map (MulAut.conj g).toMonoidHom →
      orderOf x ∣ Nat.card C := by
    intro C g hg
    obtain ⟨y, hy, rfl⟩ := hg
    have : orderOf ((MulAut.conj g).toMonoidHom y) = orderOf y := (MulAut.conj g).orderOf_eq y
    rw [this]; exact Subgroup.orderOf_dvd_natCard C hy
  obtain ⟨H, ⟨hxH, hH⟩, -⟩ := hu x hx
  rcases hH with ⟨P, rfl⟩ | ⟨g, rfl⟩ | ⟨g, rfl⟩
  · exact .inl (orderOf_eq_prime ((hP P).2.1 x hxH) hx)
  · exact .inr (.inl (hA' ▸ hcj A g hxH))
  · exact .inr (.inr (hB' ▸ hcj B g hxH))

/-- Commuting elements of distinct prime orders have a product of order the product. -/
theorem orderOf_mul_primes {X : Type*} [Group X] {x y : X} {r s : ℕ} (hr : r.Prime) (hs : s.Prime)
    (hne : r ≠ s) (hx : orderOf x = r) (hy : orderOf y = s) (h : x * y = y * x) :
    orderOf (x * y) = r * s := by
  rw [(show Commute x y from h).orderOf_mul_eq_mul_orderOf_of_coprime
    (by rw [hx, hy]; exact (Nat.coprime_primes hr hs).2 hne), hx, hy]

theorem lemma_I3 : Lemma_I3 := by
  intro hD F _ _ p _ _ h G _ hG
  have hp : p.Prime := Fact.out
  have hNS := nonabSimple_PSL2 F h
  haveI := hNS.1
  haveI := InCl.finite hG
  obtain ⟨hc, f, hf⟩ := id hG
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Nat.card F = p ^ n := by
    haveI := Fintype.ofFinite F
    obtain ⟨n, -, hn⟩ := FiniteField.card F p
    exact ⟨n, by rw [Nat.card_eq_fintype_card, hn]⟩
  have hn0 : n ≠ 0 := by rintro rfl; rw [pow_zero] at hn; omega
  have hcop := coprime_char hp hn0 hn h
  have hone := one_lt_n h
  have ho : ∀ x : G, x ≠ 1 → orderOf x = p ∨ orderOf x ∣ nMinus F ∨ orderOf x ∣ nPlus F := by
    intro x hx
    by_cases hfx : f x = 1
    · exact absurd (orderOf_eq_one_iff.1 (Nat.dvd_one.1 (by simpa [hfx] using hf x))) hx
    rcases order_PSL2 hD F p h (f x) hfx with h1 | h1 | h1
    · refine .inl (((Nat.dvd_prime hp).1 (h1 ▸ hf x)).resolve_left fun h2 ↦ ?_)
      exact hx (orderOf_eq_one_iff.1 h2)
    · exact .inr (.inl ((hf x).trans h1))
    · exact .inr (.inr ((hf x).trans h1))
  have hr : ∀ r : ℕ, r.Prime → ∀ x : G, r ∣ orderOf x → r = p ∨ r ∣ nMinus F ∨ r ∣ nPlus F := by
    intro r hr x hd
    have hx : x ≠ 1 := by rintro rfl; simp at hd; exact hr.one_lt.ne' hd
    rcases ho x hx with h1 | h1 | h1
    · exact .inl ((Nat.prime_dvd_prime_iff_eq hr hp).1 (h1 ▸ hd))
    · exact .inr (.inl (hd.trans h1))
    · exact .inr (.inr (hd.trans h1))
  have hcard : Nat.card G = Nat.card F * (nMinus F * nPlus F * Nat.gcd 2 (Nat.card F - 1)) :=
    hc.trans (card_PSL2' h)
  refine ⟨ho, ⟨hone.1, hone.2, hcop.1, hcop.2, coprime_n h⟩, ?_, ?_, ?_⟩
  · intro r hr'
    constructor
    · intro hd
      haveI : Fact r.Prime := ⟨hr'⟩
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' r hd
      exact hr r hr' x (hx ▸ dvd_rfl)
    · rw [hcard]
      rintro (rfl | h1 | h1)
      · exact (hn ▸ dvd_pow_self r hn0).mul_right _
      · exact ((h1.mul_right _).mul_right _).mul_left _
      · exact ((h1.mul_left _).mul_right _).mul_left _
  · intro x y r s hr' hs hx hy hsc hxy
    have hrs : r ≠ s := by
      rintro rfl
      rcases hr r hr' x hx with h1 | h1 | h1
      · exact hsc (.inl ⟨h1, h1⟩)
      · exact hsc (.inr (.inl ⟨h1, h1⟩))
      · exact hsc (.inr (.inr ⟨h1, h1⟩))
    have h1 := orderOf_mul_primes hr' hs hrs
      (orderOf_pow_orderOf_div (orderOf_pos x).ne' hx)
      (orderOf_pow_orderOf_div (orderOf_pos y).ne' hy)
      ((show Commute x y from hxy).pow_pow _ _)
    have h2 : x ^ (orderOf x / r) * y ^ (orderOf y / s) ≠ 1 := by
      intro e; rw [e, orderOf_one] at h1
      exact hr'.one_lt.ne' (Nat.eq_one_of_mul_eq_one_right h1.symm)
    rcases ho _ h2 with h3 | h3 | h3 <;> rw [h1] at h3
    · exact Nat.not_prime_mul hr'.ne_one hs.ne_one (h3 ▸ hp)
    · exact hsc (.inr (.inl ⟨(Dvd.intro _ rfl).trans h3, (Dvd.intro_left _ rfl).trans h3⟩))
    · exact hsc (.inr (.inr ⟨(Dvd.intro _ rfl).trans h3, (Dvd.intro_left _ rfl).trans h3⟩))
  · intro P
    constructor
    · obtain ⟨Q⟩ : Nonempty (Sylow p (PSL2 F)) := inferInstance
      obtain ⟨-, -, -, -, -, -, -, -, -, hP, -⟩ := hD F p h
      rw [← (hP Q).1, Sylow.card_eq_multiplicity, Sylow.card_eq_multiplicity, hc]
    · intro x hx
      by_cases hx1 : x = 1
      · simp [hx1]
      have hpp : ∃ k, orderOf x = p ^ k := by
        obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.1 P.isPGroup') ⟨x, hx⟩
        exact ⟨k, by simpa using hk⟩
      obtain ⟨k, hk⟩ := hpp
      have hnot : ∀ m, p.Coprime m → ¬ orderOf x ∣ m := by
        intro m hm hd
        have : orderOf x = 1 := by
          rw [hk] at hd ⊢
          exact Nat.eq_one_of_dvd_coprimes (hm.pow_left k) dvd_rfl hd
        exact hx1 (orderOf_eq_one_iff.1 this)
      rcases ho x hx1 with h1 | h1 | h1
      · rw [← h1]; exact pow_orderOf_eq_one x
      · exact absurd h1 (hnot _ hcop.1)
      · exact absurd h1 (hnot _ hcop.2)

end Kourovka.Blueprint
