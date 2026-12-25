import KourovkaLean.TrackA.AltBasics
import KourovkaLean.TrackA.PSL2
import KourovkaLean.Lib.Normal
import KourovkaLean.Item1.Lemma1
import TauCeti.GroupTheory.OrderOfElement.Count
import TauCeti.GroupTheory.Sylow.Basic
import Mathlib.GroupTheory.Perm.Centralizer

/-!
# Vol. II, Part II, section II.1: 1.3 and 1.4
-/

namespace Kourovka.Blueprint

open Allowed Subgroup TauCeti Equiv.Perm

/-- An element whose order is prime to `|Aut U|` and that normalizes `U` centralizes `U`. -/
theorem commute_of_coprime_mulAut {G : Type*} [Group G] [Finite G] (U : Subgroup G) {w : G}
    (hw : w ∈ normalizer (U : Set G)) (h : (orderOf w).Coprime (Nat.card (MulAut U))) :
    ∀ u ∈ U, w * u = u * w := by
  intro u hu
  have h1 : orderOf (U.normalizerMonoidHom ⟨w, hw⟩) = 1 := by
    refine Nat.dvd_one.1 (h ▸ Nat.dvd_gcd ?_ (orderOf_dvd_natCard _))
    exact (orderOf_map_dvd _ _).trans (by rw [Subgroup.orderOf_mk])
  have h2 := congrArg (fun φ : MulAut U ↦ ((φ ⟨u, hu⟩ : U) : G)) (orderOf_eq_one_iff.1 h1)
  have h3 : w * u * w⁻¹ = u := by simpa using h2
  exact mul_inv_eq_iff_eq_mul.1 h3

theorem isCyclic_of_card_prime {U : Type*} [Group U] {r : ℕ} (hr : r.Prime) (h : Nat.card U = r) :
    IsCyclic U := by
  haveI : Fact r.Prime := ⟨hr⟩
  exact isCyclic_of_prime_card h

theorem card_mulAut_prime {U : Type*} [Group U] {r : ℕ} (hr : r.Prime) (h : Nat.card U = r) :
    Nat.card (MulAut U) = r - 1 := by
  haveI := isCyclic_of_card_prime hr h
  haveI : Finite U := Nat.finite_of_card_ne_zero (h ▸ hr.ne_zero)
  rw [IsCyclic.card_mulAut, h, Nat.totient_prime hr]

/-- An element of prime order `t` that normalizes a group of prime order `r`, `t ∤ r - 1`, and
`t ≠ r`, gives an element of order `r t`. -/
theorem exists_order_mul {G : Type*} [Group G] [Finite G] {r t : ℕ} (hr : r.Prime) (ht : t.Prime)
    (hrt : r ≠ t) (htr : ¬ t ∣ r - 1) (U : Subgroup G) (hU : Nat.card U = r) {w : G}
    (hwo : orderOf w = t) (hw : w ∈ normalizer (U : Set G)) : ∃ x : G, orderOf x = r * t := by
  haveI : Fact r.Prime := ⟨hr⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := U) r (by rw [hU])
  have hc := commute_of_coprime_mulAut U hw
    (by rw [hwo, card_mulAut_prime hr hU]; exact (Nat.Prime.coprime_iff_not_dvd ht).2 htr) u u.2
  exact ⟨u * w, orderOf_mul_primes hr ht hrt (by rw [Subgroup.orderOf_coe, hu]) hwo hc.symm⟩

/-- The Sylow count for a Sylow subgroup of prime order. -/
theorem card_order_mul_normalizer {G : Type*} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]
    (P : Sylow p G) (h : Nat.card P = p) :
    Nat.card {x : G // orderOf x = p} * Nat.card (normalizer (P : Set G)) =
      Nat.card G * (p - 1) := by
  classical
  have hv : p ^ (Nat.card G).factorization p = p := by rw [← P.card_eq_multiplicity]; exact h
  let f : {x : G // orderOf x = p} → Sylow p G := fun x ↦
    Sylow.ofCard (zpowers x.1) (by rw [Nat.card_zpowers, x.2, hv])
  have hf : ∀ Q : Sylow p G, Nat.card {x // f x = Q} = p - 1 := by
    intro Q
    have hQ : Nat.card (Q : Subgroup G) = p := Q.card_eq_multiplicity.trans hv
    haveI := isCyclic_of_card_prime (U := (Q : Subgroup G)) hp.out hQ
    rw [← Nat.totient_prime hp.out, ← natCard_orderOf_eq_zpowers_eq_totient (Q : Subgroup G) hQ]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ Sylow.ext_iff)
  haveI := Fintype.ofFinite (Sylow p G)
  have h1 : Nat.card {x : G // orderOf x = p} = Nat.card (Sylow p G) * (p - 1) := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma, Finset.sum_congr rfl
      (fun Q _ ↦ hf Q), Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  rw [h1, P.card_eq_index_normalizer, mul_right_comm, mul_comm (index _), card_mul_index]

theorem orderOf_eq_iff_cycleType {n p : ℕ} (hp : p.Prime) (hn : n < 2 * p)
    (g : Equiv.Perm (Fin n)) : orderOf g = p ↔ g.cycleType = {p} := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := cycleType_prime_order (σ := g) (h ▸ hp)
    have h1 : g.cycleType.sum ≤ n := by simpa using sum_cycleType_le g
    rw [hk, Multiset.sum_replicate, h, smul_eq_mul] at h1
    have : k = 0 := by
      by_contra h0
      have : 2 * p ≤ (k + 1) * p := Nat.mul_le_mul_right p (by omega)
      omega
    rw [hk, this, h]; rfl
  · intro h
    rw [← lcm_cycleType, h]; simp

theorem card_order_Alt {n p : ℕ} (hn : 5 ≤ n) (hp : p ∈ PSet n) :
    Nat.card {s : Alt n // orderOf s = p} * (p * (n - p).factorial) = n.factorial := by
  classical
  obtain ⟨h1, h2, h3⟩ := mem_PSet.1 hp
  have hodd : Odd p := h1.odd_of_ne_two (by omega)
  have e : {s : Alt n // orderOf s = p} ≃ {g : Equiv.Perm (Fin n) // g.cycleType = {p}} :=
    { toFun := fun s ↦ ⟨s.1, (orderOf_eq_iff_cycleType h1 h3 _).1 (by
        rw [Subgroup.orderOf_coe]; exact s.2)⟩
      invFun := fun g ↦ ⟨⟨g.1, by
        rw [Equiv.Perm.mem_alternatingGroup, sign_of_cycleType, g.2]
        exact Even.neg_one_pow (by simpa using hodd.add_one)⟩, by
        rw [Subgroup.orderOf_mk]; exact (orderOf_eq_iff_cycleType h1 h3 _).2 g.2⟩
      left_inv := fun s ↦ rfl
      right_inv := fun g ↦ rfl }
  have hc := card_of_cycleType_singleton (α := Fin n) h1.two_le (by simpa using h2)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype, hc, Fintype.card_fin]
  have h4 := Nat.choose_mul_factorial_mul_factorial h2
  have h5 := Nat.mul_factorial_pred h1.ne_zero
  calc (p - 1).factorial * n.choose p * (p * (n - p).factorial)
      = n.choose p * (p * (p - 1).factorial) * (n - p).factorial := by ring
    _ = n.factorial := by rw [h5, h4]

theorem card_le_of_order {S G : Type} [Group S] [Finite S] [Group G] (h : Item4.InCl G S) {p : ℕ}
    (hp : p.Prime) : Nat.card {s : S // orderOf s = p} ≤ Nat.card {x : G // orderOf x = p} := by
  classical
  haveI := InCl.finite h
  have key : ∀ (X : Type) [Group X] [Finite X],
      Nat.card {x : X // orderOf x ∈ {d | d ∣ p}} = Nat.card {x : X // orderOf x = p} + 1 := by
    intro X _ _
    rw [← Finite.card_option]
    refine Nat.card_congr (Equiv.symm ⟨fun o ↦ o.elim ⟨1, by simp⟩ (fun x ↦ ⟨x.1, by simp [x.2]⟩),
      fun x ↦ if hx : orderOf x.1 = p then some ⟨x.1, hx⟩ else none, ?_, ?_⟩)
    · rintro (_ | x)
      · simp [hp.ne_one.symm]
      · simp [x.2]
    · intro x
      rcases (Nat.dvd_prime hp).1 x.2 with hx | hx
      · have : x.1 = 1 := orderOf_eq_one_iff.1 hx
        apply Subtype.ext
        simp [this, hp.ne_one.symm]
      · simp [hx]
  have := (alt_1_1 S G h).2 {d | d ∣ p} (fun a ha b hb ↦ hb.trans ha)
  rw [key S, key G] at this
  omega

theorem card_eq_of_InCl_Alt {n : ℕ} (hn : 5 ≤ n) {G : Type} [Group G] (hG : Item4.InCl G (Alt n)) :
    2 * Nat.card G = n.factorial := by
  rw [hG.1, two_mul_card_Alt n (by omega)]

theorem PSet.dvd_card {n p : ℕ} (hn : 5 ≤ n) (hp : p ∈ PSet n) {G : Type} [Group G]
    (hG : Item4.InCl G (Alt n)) : p ∣ Nat.card G ∧ ¬ p ^ 2 ∣ Nat.card G := by
  have hc := card_eq_of_InCl_Alt hn hG
  obtain ⟨h1, h2, h3⟩ := mem_PSet.1 hp
  refine ⟨?_, fun h ↦ PSet.sq_not_dvd hn hp (hc ▸ h.mul_left 2)⟩
  have := Nat.dvd_factorial h1.pos h2
  rw [← hc] at this
  refine (h1.dvd_mul.1 this).resolve_left fun h ↦ ?_
  have := Nat.le_of_dvd (by norm_num) h
  omega

theorem alt_1_3 : Alt_1_3 := by
  intro n p hn hp
  have hcA := card_order_Alt hn hp
  obtain ⟨h1, h2, h3⟩ := mem_PSet.1 hp
  haveI : Fact p.Prime := ⟨h1⟩
  refine ⟨hcA, fun G _ hG P ↦ ?_⟩
  haveI := InCl.finite hG
  have hd := PSet.dvd_card hn hp hG
  have hP : Nat.card P = p := Sylow.card_eq_of_dvd_of_not_sq_dvd P hd.1 hd.2
  have hN := card_order_mul_normalizer P hP
  refine ⟨hP, hN, ?_⟩
  have hle := card_le_of_order hG h1
  have hc := card_eq_of_InCl_Alt hn hG
  set A := Nat.card {s : Alt n // orderOf s = p}
  set B := Nat.card {x : G // orderOf x = p}
  set N := Nat.card (normalizer (P : Set G))
  have hA : 0 < A := by
    rcases Nat.eq_zero_or_pos A with h | h
    · rw [h, zero_mul] at hcA; exact absurd hcA.symm n.factorial_ne_zero
    · exact h
  refine Nat.le_of_mul_le_mul_left ?_ hA
  calc A * (2 * N) ≤ B * (2 * N) := Nat.mul_le_mul_right _ hle
    _ = 2 * (B * N) := by ring
    _ = (2 * Nat.card G) * (p - 1) := by rw [hN]; ring
    _ = A * (p * (p - 1) * (n - p).factorial) := by rw [hc, ← hcA]; ring

/-- The Frattini step of 1.4. -/
theorem exists_order_of_normal {G : Type} [Group G] [Finite G] (R : Subgroup G) [R.Normal]
    {r t : ℕ} (hr : r.Prime) (ht : t.Prime) (hrt : r ≠ t) (hrR : r ∣ Nat.card R)
    (hsq : ¬ r ^ 2 ∣ Nat.card G) (htG : t ∣ Nat.card G) (htR : ¬ t ∣ Nat.card R)
    (htr : ¬ t ∣ r - 1) : ∃ x : G, orderOf x = r * t := by
  have h1 : t ∣ Nat.card (G ⧸ R) := by
    rw [R.card_eq_card_quotient_mul_card_subgroup] at htG
    exact (ht.dvd_mul.1 htG).resolve_right htR
  obtain ⟨U, w, hU, hUp, hw, hn⟩ := frattini_step R hr ht hrR h1
  haveI : Fact r.Prime := ⟨hr⟩
  have hUc : Nat.card U = r := by
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 hUp
    have hk2 : k < 2 := by
      by_contra h
      exact hsq ((pow_dvd_pow r (by omega)).trans (hk ▸ card_subgroup_dvd_card U))
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact hU (Subgroup.card_eq_one.1 (by simpa using hk))
    obtain rfl : k = 1 := by omega
    simpa using hk
  refine exists_order_mul hr ht hrt htr U hUc hw ?_
  exact mem_normalizer_fintype hn

theorem alt_1_4 : Alt_1_4 := by
  intro n hn hcard G _ hG p hp hdvd
  haveI := InCl.finite hG
  obtain ⟨t, ht, htp⟩ := Finset.exists_mem_ne (by omega : 1 < (PSet n).card) p
  have hp' := mem_PSet.1 hp
  have ht' := mem_PSet.1 ht
  have nd : ∀ a b : ℕ, a ∈ PSet n → b ∈ PSet n → a ≠ b → ¬ a ∣ b - 1 := by
    intro a b ha hb _ hd
    obtain ⟨a1, a2, a3⟩ := mem_PSet.1 ha
    obtain ⟨b1, b2, b3⟩ := mem_PSet.1 hb
    have oa := a1.odd_of_ne_two (by omega)
    have ob := b1.odd_of_ne_two (by omega)
    obtain ⟨k, hk⟩ := hd
    obtain ⟨x, rfl⟩ := oa
    obtain ⟨y, rfl⟩ := ob
    have : k < 2 := by
      by_contra h
      have : (2 * x + 1) * 2 ≤ (2 * x + 1) * k := Nat.mul_le_mul_left _ (by omega)
      omega
    interval_cases k <;> omega
  have hdt := PSet.dvd_card hn ht hG
  have hdp := PSet.dvd_card hn hp hG
  have fin : ∀ x : G, orderOf x ≠ p * t := by
    intro x hx
    obtain ⟨y, hy⟩ := InCl.exists_order hG x dvd_rfl
    exact (alt_1_2 n p hn hp).2.2.2.2.1 t ht htp ⟨y, hy.trans hx⟩
  obtain ⟨hKn, hKs, -⟩ := solvableRadicalSpec G
  haveI := hKn
  have go : ∀ (R : Subgroup G), R.Normal → p ∣ Nat.card R → ¬ t ∣ Nat.card R → False := by
    intro R hR h1 h2
    obtain ⟨x, hx⟩ := exists_order_of_normal R hp'.1 ht'.1 htp.symm h1 hdp.2 hdt.1 h2
      (nd t p ht hp htp)
    exact fin x hx
  by_cases htK : t ∣ Nat.card (solvableRadical G)
  · obtain ⟨R, hR, -, h1, h2⟩ := exists_normal_coprime _ G (solvableRadical G) hKn hKs rfl t p
      ht'.1 hp'.1 htp.symm (nd p t hp ht htp.symm)
      (fun h ↦ hdt.2 (h.trans (card_subgroup_dvd_card _))) hdvd
    exact go R hR h2 h1
  · exact go _ hKn hdvd htK

end Kourovka.Blueprint
