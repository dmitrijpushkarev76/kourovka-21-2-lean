import KourovkaLean.TrackD.PSLNum
import KourovkaLean.TrackB.LinkA
import KourovkaLean.TrackB.Socle
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.LinearAlgebra.Matrix.CharP

/-!
# `PSL(n,q)`, `PSU(n,q)`, `n ≥ 4`, `q` odd: `PSL_exponent`, `PSL_31`, `PSL_32`, `PSL_41`

The last three are conditional on `III_centralizers_A` (proved in `TrackB/CentA.lean`). `charP_of_card`
repeats a lemma of that file; `matrix_nilpotent`, `pow_clog_matrix`, `lift_pow` repeat lemmas of
`TrackB/Unipotent.lean`, with an arbitrary prime for 2.
-/

namespace Kourovka.Blueprint.TD

open Allowed Subgroup Matrix
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

theorem charP_of_card {F : Type*} [Field F] [Finite F] {p k : ℕ} (hp : p.Prime)
    (h : Nat.card F = p ^ k) : CharP F p := by
  refine (CharP.charP_iff_prime_eq_zero hp).2 ?_
  have h1 : (Nat.card F : F) = 0 := by
    haveI := Fintype.ofFinite F
    rw [Nat.card_eq_fintype_card]; exact FiniteField.cast_card_eq_zero F
  rw [h, Nat.cast_pow] at h1
  exact pow_eq_zero_iff (n := k) (by rintro rfl; simp at h1) |>.1 h1

theorem matrix_nilpotent {F : Type*} [Field F] {N : ℕ} {M : Matrix (Fin N) (Fin N) F}
    (h : IsNilpotent M) : M ^ N = 0 := by
  have h1 := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h
  have h2 : M.charpoly = Polynomial.X ^ N := by
    have := h1.eq_zero
    rw [Fintype.card_fin] at this
    exact sub_eq_zero.1 this
  have h3 := Matrix.aeval_self_charpoly M
  rwa [h2, map_pow, Polynomial.aeval_X] at h3

theorem pow_clog_matrix {F : Type*} [Field F] {p : ℕ} [hp : Fact p.Prime] [CharP F p] {N : ℕ}
    (hN : 1 ≤ N) {M : Matrix (Fin N) (Fin N) F} {k : ℕ} (h : M ^ p ^ k = 1) :
    M ^ p ^ Nat.clog p N = 1 := by
  haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have h1 : ∀ j, (M - 1) ^ p ^ j = M ^ p ^ j - 1 := fun j ↦ by
    rw [sub_pow_char_pow_of_commute (p := p) (h := Commute.one_right M), one_pow]
  have h2 : IsNilpotent (M - 1) := ⟨p ^ k, by rw [h1, h, sub_self]⟩
  have h3 : (M - 1) ^ p ^ Nat.clog p N = 0 :=
    pow_eq_zero_of_le (Nat.le_pow_clog hp.out.one_lt N) (matrix_nilpotent h2)
  rw [h1] at h3
  exact sub_eq_zero.1 h3

/-- A `p`-element of a quotient lifts to a `p`-element. -/
theorem lift_pow {H Q : Type*} [Group H] [Finite H] [Group Q] (f : H →* Q) {p : ℕ} (hp : p.Prime)
    (hf : Function.Surjective f) {x : Q} {k : ℕ} (hx : x ^ p ^ k = 1) :
    ∃ y j, f y = x ∧ y ^ p ^ j = 1 := by
  obtain ⟨g, hg⟩ := hf x
  obtain ⟨j, t, ht, hj⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos g).ne' p hp.ne_one
  have hco : Nat.Coprime (p ^ k) t := Nat.Coprime.pow_left _ (hp.coprime_iff_not_dvd.2 ht)
  obtain ⟨c, h1, h2⟩ := Nat.chineseRemainder hco 1 0
  obtain ⟨s, rfl⟩ := Nat.modEq_zero_iff_dvd.1 h2
  refine ⟨g ^ (t * s), j, ?_, ?_⟩
  · rw [map_pow, hg]
    conv_rhs => rw [← pow_one x]
    exact pow_eq_pow_iff_modEq.2 (h1.of_dvd (orderOf_dvd_of_pow_eq_one hx))
  · rw [← pow_mul, show t * s * p ^ j = p ^ j * t * s by ring, ← hj, pow_mul, pow_orderOf_eq_one,
      one_pow]

theorem pow_clog_SL {F : Type} [Field F] [Finite F] {p : ℕ} [hp : Fact p.Prime] [CharP F p]
    {N : ℕ} {H G : Type} [Group H] [Group G] (j : H →* SpecialLinearGroup (Fin N) F)
    (hj : Function.Injective j) (e : G ≃* H ⧸ center H) (hN : 1 ≤ N) (g : G) {k : ℕ}
    (hg : g ^ p ^ k = 1) : g ^ p ^ Nat.clog p N = 1 := by
  haveI : Finite H := Finite.of_injective j hj
  obtain ⟨y, i, h1, h2⟩ := lift_pow (QuotientGroup.mk' (center H)) hp.out
    (QuotientGroup.mk'_surjective _) (x := e g) (k := k) (by rw [← map_pow, hg, map_one])
  have hval : ∀ m, y ^ m = 1 ↔ (j y : Matrix (Fin N) (Fin N) F) ^ m = 1 := by
    intro m
    have e1 : ((j y ^ m : SpecialLinearGroup (Fin N) F) : Matrix (Fin N) (Fin N) F) =
        (j y : Matrix (Fin N) (Fin N) F) ^ m := Matrix.SpecialLinearGroup.coe_pow (j y) m
    rw [← hj.eq_iff, map_pow, map_one, ← e1]
    exact Subtype.ext_iff
  have h3 := (hval _).2 (pow_clog_matrix hN ((hval _).1 h2))
  refine e.injective ?_
  rw [map_pow, ← h1, ← map_pow, h3, map_one, map_one]

/-- A `p`-element of `PSL^±_{n+1}(q)`, `q` a power of `p`, has order dividing `p^⌈log_p (n+1)⌉`. -/
theorem p_order {d : ValidLieTypeIndex} {n : ℕ} {q : PrimePower} (h : TypeA d.val n q)
    (x : d.Group) {k : ℕ} (hx : x ^ q.p ^ k = 1) : x ^ q.p ^ Nat.clog q.p (n + 1) = 1 := by
  haveI := Fact.mk q.prime_p
  rcases h with h | h
  · obtain ⟨F, _, _, hF, ⟨e⟩⟩ := iii_Link_A d n q h
    haveI := charP_of_card (F := F) q.prime_p (hF.trans q.card_def)
    exact pow_clog_SL (MonoidHom.id _) Function.injective_id e (by omega) x hx
  · obtain ⟨F, _, _, J, H, hF, -, -, ⟨e⟩⟩ := iii_Link_twistedA d n q h
    haveI := charP_of_card (F := F) (k := q.exponent * 2) q.prime_p
      (by rw [hF, q.card_def, pow_mul])
    exact pow_clog_SL H.subtype H.subtype_injective e (by omega) x hx

theorem psl_exponent : PSL_exponent := by
  intro d hP
  haveI : Finite d.Group := inferInstance
  obtain ⟨n, q, hn, hq, h⟩ := hP.typeA
  obtain ⟨-, b1, b2, b3, b4, b5, -⟩ := ordBase_abs h
  rw [b2, b4]
  refine ⟨fun x hx ↦ ?_, Nat.pow_pred_clog_lt_self q.p (by omega)⟩
  have h1 : orderOf x = q.p ^ (orderOf x).primeFactorsList.length :=
    Nat.eq_prime_pow_of_unique_prime_dvd (orderOf_pos x).ne' fun {r} hr hd ↦ by simpa using hx r hr hd
  exact orderOf_dvd_of_pow_eq_one (p_order h x (by rw [← h1, pow_orderOf_eq_one]))

/-! ### The radical -/

section
variable {G : Type} [Group G]

theorem _root_.Kourovka.Blueprint.InOmega.finite {S : Type} [Group S] [Finite S] (h : InOmega G S) : Finite G :=
  Nat.finite_of_card_ne_zero (h.1 ▸ Nat.card_pos.ne')

theorem _root_.Kourovka.Blueprint.InOmega.nonadjacent {S : Type} [Group S] (hG : InOmega G S) {a b : ℕ}
    (h : Nonadjacent S a b) : Nonadjacent G a b := h.of_orders hG.2

theorem inOmega_of_inCl {S : Type} [Group S] [Finite S] (h : Item4.InCl G S) : InOmega G S :=
  ⟨h.1, III_L1_a h⟩

/-- The dimensions of the `r`-chief factors inside a normal solvable `K` are divisible by
`ord_u(r)`, if `r !~ u` and `u` does not divide `|K|`. -/
theorem ord_dvd' [Finite G] {u r : ℕ} (hr : r.Prime) (hu : u.Prime) (hru : r ≠ u)
    (hn : Nonadjacent G r u) (huG : u ∣ Nat.card G) (K : Subgroup G) (hK : K.Normal)
    (hs : Group.IsSolvable K) (huK : ¬ u ∣ Nat.card K) :
    orderOf (r : ZMod u) ∣ (Nat.card K).factorization r :=
  dvd_factorization_card _ G K hK hs rfl r _ hr fun A B hA hB hBA hAK m hm ↦
    iii_L5 G r u hr hu hru huG hn A B hA hB hBA
      (fun hd ↦ huK (hd.trans (card_dvd_of_le (hBA.trans hAK)))) m hm

end

/-- The `p`-part of `|G|`. -/
theorem card_form (hO : Ext_Orders) {d : ValidLieTypeIndex} {n : ℕ} {q : PrimePower}
    (h : TypeA d.val n q) {G : Type} [Group G] (hG : InOmega G d.Group) :
    ∃ m, Nat.card G = q.p ^ (q.exponent * (n * (n + 1) / 2)) * m ∧ ¬ q.p ∣ m := by
  obtain ⟨-, b1, b2, b3, b4, b5, b6⟩ := ordBase_abs h
  have ht : d.val ≠ .tits := by rcases h with h | h <;> rw [h] <;> simp
  obtain ⟨m, h1, h2⟩ := order_form d.val d.2.1
  rw [b2] at h2
  rw [b2, b3, ← topM_eq _ ht, b6, ← hO d, ← hG.1] at h1
  exact ⟨m, h1, h2⟩

variable (hA : III_centralizers_A)
include hA

theorem psl_31 : PSL_31 := by
  intro hO d hP G _ hG hpK
  haveI := finite_lie hO d
  haveI := hG.finite
  obtain ⟨n, q, hn, hq, h⟩ := hP.typeA
  obtain ⟨-, b1, b2, b3, b4, b5, b6⟩ := ordBase_abs h
  obtain ⟨⟨s, hs, hos⟩, ⟨t, ht, hot⟩, h4⟩ := psl_primes d.val hP
  obtain ⟨n1, n2, n3, n4⟩ := (psl_13 hA d hP).1 s t hs ht
  obtain ⟨-, s1, s2, s3⟩ := h4 s (.inl hs)
  obtain ⟨-, t1, t2, t3⟩ := h4 t (.inr ht)
  obtain ⟨m, hm, hpm⟩ := card_form hO h hG
  have hcG : Nat.card G = lieOrder d.val := by rw [hG.1, hO d]
  rw [b2] at hpK n2 n3 s2 t2 hos hot
  rw [b3, b4] at hos
  rw [b3, b5] at hot
  have hp := q.prime_p
  have hpG : q.p ∣ Nat.card G := hpK.trans (solvableRadical G).card_subgroup_dvd_card
  obtain ⟨k1, k2, -⟩ := volI_textI_lemma2 G q.p s t hp hs.1 ht.1 s2.symm t2.symm n1 hpG (hcG ▸ s3)
    (hcG ▸ t3) (hG.nonadjacent n2) (hG.nonadjacent n3) (hG.nonadjacent n4)
  obtain ⟨hKn, hKs, -⟩ := solvableRadicalSpec G
  have o1 := ord_dvd' hp hs.1 s2.symm (hG.nonadjacent n2) (hcG ▸ s3) _ hKn hKs
    (fun h ↦ k1 ⟨hpK, h⟩)
  have o2 := ord_dvd' hp ht.1 t2.symm (hG.nonadjacent n3) (hcG ▸ t3) _ hKn hKs
    (fun h ↦ k2 ⟨hpK, h⟩)
  rw [hos] at o1
  rw [hot] at o2
  have hK0 : Nat.card (solvableRadical G) ≠ 0 := Nat.card_pos.ne'
  have hv1 : 1 ≤ (Nat.card (solvableRadical G)).factorization q.p :=
    (hp.dvd_iff_one_le_factorization hK0).1 hpK
  have hv2 : (Nat.card (solvableRadical G)).factorization q.p ≤ q.exponent * (n * (n + 1) / 2) := by
    have h1 : q.p ^ (Nat.card (solvableRadical G)).factorization q.p ∣
        q.p ^ (q.exponent * (n * (n + 1) / 2)) := by
      refine ((hp.coprime_iff_not_dvd.2 hpm).pow_left _).dvd_of_dvd_mul_right ?_
      rw [← hm]
      exact (Nat.ordProj_dvd _ _).trans (solvableRadical G).card_subgroup_dvd_card
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 h1
  obtain ⟨w, hw⟩ : q.exponent ∣ (Nat.card (solvableRadical G)).factorization q.p :=
    (dvd_mul_left _ _).trans o1
  rw [hw] at o1 o2 hv1 hv2
  have f0 := q.exponent_pos
  rw [mul_comm q.exponent w] at o1 o2
  have h5 := eIdx_lcm hP (Nat.dvd_of_mul_dvd_mul_right f0 o2) (Nat.dvd_of_mul_dvd_mul_right f0 o1)
  have hw0 : 0 < w := Nat.pos_of_ne_zero fun h ↦ by rw [h] at hv1; omega
  have h6 := Nat.le_of_dvd hw0 h5
  have h7 := Nat.le_of_mul_le_mul_left hv2 f0
  have h8 : 0 < n * (n + 1) := by positivity
  omega

theorem psl_32 : PSL_32 := by
  intro hO d hP G _ hG u hu huK
  haveI := finite_lie hO d
  haveI := hG.finite
  obtain ⟨n, q, hn, hq, h⟩ := hP.typeA
  obtain ⟨-, b1, b2, b3, b4, b5, b6⟩ := ordBase_abs h
  have hpK := psl_31 hA hO d hP G hG
  obtain ⟨⟨s, hs, -⟩, ⟨t, ht, -⟩, h4⟩ := psl_primes d.val hP
  obtain ⟨-, -, u2, -⟩ := h4 u hu
  have hup : u.Prime := hu.elim (·.1) (·.1)
  have hnad : Nonadjacent G d.val.characteristic u := hG.nonadjacent <| hu.elim
    (fun hu ↦ ((psl_13 hA d hP).1 u t hu ht).2.1) (fun hu ↦ ((psl_13 hA d hP).1 s u hs hu).2.2.1)
  obtain ⟨m, hm, hpm⟩ := card_form hO h hG
  rw [b2] at hpK u2 hnad
  have hp := q.prime_p
  haveI := Fact.mk hp
  haveI := Fact.mk hup
  set K := solvableRadical G with hK
  haveI hKn : K.Normal := (solvableRadicalSpec G).1
  obtain ⟨U⟩ : Nonempty (Sylow u K) := inferInstance
  set R := (U : Subgroup K).map K.subtype with hR
  have hcR : Nat.card R = Nat.card U := Subgroup.card_map_of_injective K.subtype_injective
  have hsup : normalizer (R : Set G) ⊔ K = ⊤ := U.normalizer_sup_eq_top
  set v := q.exponent * (n * (n + 1) / 2) with hv
  have hpN : q.p ^ v ∣ Nat.card (normalizer (R : Set G)) := by
    have h1 : K.index = K.relIndex (normalizer (R : Set G)) := by
      rw [← relIndex_top_right, ← hsup, relIndex_sup_right]
    refine Dvd.dvd.trans ?_ (h1 ▸ relIndex_dvd_card K _)
    refine ((hp.coprime_iff_not_dvd.2 hpK).pow_left v).dvd_of_dvd_mul_left ?_
    rw [K.card_mul_index, hm]; exact dvd_mul_right _ _
  obtain ⟨Y, hY⟩ := Sylow.exists_subgroup_card_pow_prime q.p hpN
  set P := Y.map (normalizer (R : Set G)).subtype with hPd
  have hcP : Nat.card P = q.p ^ v :=
    (Subgroup.card_map_of_injective (normalizer (R : Set G)).subtype_injective).trans hY
  have hPN : ∀ y ∈ P, y ∈ normalizer (R : Set G) := by
    rintro y ⟨z, -, rfl⟩; exact z.2
  have hUu : u ∣ Nat.card U := U.dvd_card_of_dvd_card huK
  have hRb : R ≠ ⊥ := by
    intro h1
    rw [h1, Subgroup.card_bot] at hcR
    rw [← hcR] at hUu; exact hup.ne_one (Nat.dvd_one.1 hUu)
  have hcyc : IsCyclic P := by
    refine isCyclic_of_fixedPointFree (p := q.p) hq P R (IsPGroup.of_card hcP) hRb ?_ ?_ ?_
    · rw [hcR]; exact fun h1 ↦ hpK (h1.trans (U : Subgroup K).card_subgroup_dvd_card)
    · exact fun y hy r hr ↦ ((mem_normalizer_iff.1 (hPN y hy)) r).1 hr
    · intro y hy hy1 r hr hc
      by_contra hr1
      have hpR : IsPGroup u R := IsPGroup.of_card (hcR.trans U.card_eq_multiplicity)
      obtain ⟨i, hi⟩ := hpR ⟨r, hr⟩
      have h1 : orderOf r ∣ u ^ i := orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hi)
      obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hup).1 h1
      have hj0 : j ≠ 0 := by rintro rfl; exact hr1 (orderOf_eq_one_iff.1 (by simpa using hj))
      have h2 : orderOf (r ^ (orderOf r / u)) = u :=
        orderOf_pow_orderOf_div (orderOf_pos r).ne' (hj ▸ dvd_pow_self u hj0)
      exact adj_of_commute hp hup u2.symm hcP h2 hy hy1
        ((show Commute y r from hc).symm.pow_left _).eq hnad
  obtain ⟨g, hg⟩ := hcyc.exists_generator
  have hog : orderOf (g : G) = q.p ^ v := by
    rw [Subgroup.orderOf_coe, orderOf_eq_card_of_forall_mem_zpowers hg, hcP]
  obtain ⟨y, hy⟩ := hG.2 (g : G)
  have h1 := orderOf_dvd_of_pow_eq_one (p_order h y (k := v) (by rw [← hog, ← hy, pow_orderOf_eq_one]))
  rw [hy, hog] at h1
  have h2 := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 h1
  have h3 := Nat.pow_pred_clog_lt_self q.p (x := n + 1) (by omega)
  have h4 : 2 * n ≤ n * (n + 1) / 2 := by
    rw [Nat.le_div_iff_mul_le two_pos]; nlinarith
  have h5 : n * (n + 1) / 2 ≤ v := Nat.le_mul_of_pos_left _ q.exponent_pos
  have h6 : q.p ^ (2 * n - 1) ≤ q.p ^ (Nat.clog q.p (n + 1)).pred :=
    Nat.pow_le_pow_right hp.pos (by rw [Nat.pred_eq_sub_one]; omega)
  have h7 := Nat.lt_pow_self (n := 2 * n - 1) hp.one_lt
  omega

theorem psl_41 : PSL_41 := by
  intro hO hFT hCA d hP G _ hG
  haveI := finite_lie hO d
  haveI := hG.finite
  obtain ⟨n, q, hn, hq, h⟩ := hP.typeA
  obtain ⟨-, b1, b2, b3, b4, b5, b6⟩ := ordBase_abs h
  have hpK := psl_31 hA hO d hP G hG
  obtain ⟨⟨s, hs, -⟩, ⟨t, ht, -⟩, h4⟩ := psl_primes d.val hP
  have hcG : Nat.card G = lieOrder d.val := by rw [hG.1, hO d]
  have main : ∀ u, IsU1 d.val u ∨ IsU2 d.val u → Nonadjacent d.Group 2 u →
      TauCeti.IsAlmostSimple (Rbar G) ∧ u ∣ Nat.card (Soc G) := by
    intro u hu hn2
    obtain ⟨u1, -, -, u3⟩ := h4 u hu
    have hup : u.Prime := hu.elim (·.1) (·.1)
    refine L4_aux hFT hCA (Rbar G) (solvableRadical_Rbar G) u hup u1 ?_
      ((hG.nonadjacent hn2).quotient _)
    refine (hup.dvd_mul.1 ?_).resolve_right (psl_32 hA hO d hP G hG u hu)
    rw [card_Rbar, hcG]; exact u3
  refine ⟨fun hsol ↦ hpK ?_, ?_, fun u hu hn2 ↦ (main u hu hn2).2⟩
  · have h1 : solvableRadical G = ⊤ := by
      haveI := hsol
      exact top_le_iff.1 ((solvableRadicalSpec G).2.2 ⊤ inferInstance inferInstance)
    obtain ⟨m, hm, -⟩ := card_form hO h hG
    rw [h1, Subgroup.card_top, hm, b2]
    refine (dvd_pow_self _ ?_).mul_right _
    have h2 : 1 ≤ n * (n + 1) / 2 := by
      rw [Nat.le_div_iff_mul_le two_pos]; nlinarith
    exact (Nat.mul_pos q.exponent_pos h2).ne'
  · have h2 : ∀ u, IsU1 d.val u ∨ IsU2 d.val u → u ≠ 2 := fun u hu ↦ by have := (h4 u hu).1; omega
    rcases (psl_13 hA d hP).2 2 Nat.prime_two (fun h ↦ h2 2 (.inl h) rfl)
      (fun h ↦ h2 2 (.inr h) rfl) with h3 | h3
    · exact (main s (.inl hs) (h3 s hs)).1
    · exact (main t (.inr ht) (h3 t ht)).1

end Kourovka.Blueprint.TD
