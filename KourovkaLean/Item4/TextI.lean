import KourovkaLean.Item4.Statements
import KourovkaLean.Item4.Local
import KourovkaLean.Item1.Lemma2
import KourovkaLean.Lib.Hall
import KourovkaLean.Lib.Zsigmondy
import Mathlib.Algebra.BigOperators.Associated

/-!
# TEXT I, (3.1) and (3.2)
-/

universe u v

namespace Kourovka.Item4

open Finset

theorem relIndex_mul_card' {X : Type u} [Group X] [Finite X] {A B : Subgroup X} (h : A ≤ B) :
    A.relIndex B * Nat.card A = Nat.card B := by
  rw [Subgroup.relIndex, mul_comm, ← Nat.card_congr (Subgroup.subgroupOfEquivOfLe h).toEquiv]
  exact Subgroup.card_mul_index _

/-- `|K|` divides `|X : H| |K ∩ H|` for `K` normal. -/
theorem card_dvd_of_normal {X : Type u} [Group X] [Finite X] (K H : Subgroup X) [K.Normal] :
    Nat.card K ∣ H.index * Nat.card (K ⊓ H : Subgroup X) := by
  have h1 : Nat.card (H ⊔ K : Subgroup X) = K.relIndex H * Nat.card K := by
    rw [← Subgroup.relIndex_sup_right]
    exact (relIndex_mul_card' (le_sup_right : K ≤ H ⊔ K)).symm
  have h2 : Nat.card H = K.relIndex H * Nat.card (K ⊓ H : Subgroup X) := by
    rw [← Subgroup.inf_relIndex_right]
    exact (relIndex_mul_card' (inf_le_right : K ⊓ H ≤ H)).symm
  obtain ⟨c, hc⟩ := Subgroup.card_subgroup_dvd_card (H ⊔ K : Subgroup X)
  have h3 := H.card_mul_index
  have h4 : Nat.card H ≠ 0 := Nat.card_pos.ne'
  refine ⟨c, Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h4) ?_⟩
  calc Nat.card H * (H.index * Nat.card (K ⊓ H : Subgroup X))
      = (Nat.card H * H.index) * Nat.card (K ⊓ H : Subgroup X) := by ring
    _ = K.relIndex H * Nat.card K * c * Nat.card (K ⊓ H : Subgroup X) := by rw [h3, hc, h1]
    _ = (K.relIndex H * Nat.card (K ⊓ H : Subgroup X)) * (Nat.card K * c) := by ring
    _ = Nat.card H * (Nat.card K * c) := by rw [← h2]

/-! ### Arithmetic of the index -/

theorem dvd_pow_sub_one {a r : ℕ} (ha : 0 < a) (i : ℕ) :
    r ∣ a ^ i - 1 ↔ orderOf ((a : ℕ) : ZMod r) ∣ i := by
  rw [orderOf_dvd_iff_pow_eq_one, ← ZMod.natCast_eq_zero_iff,
    Nat.cast_sub (Nat.one_le_pow _ _ ha)]
  push_cast
  exact sub_eq_zero

theorem two_mul_succ_le (n : ℕ) : 2 * n + 1 ≤ 3 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [pow_succ]; omega

section

variable {F : Family} {p f n : ℕ} (h : Range F p f n)
include h

theorem Range.three_le : 3 ≤ p := by have := h.prime.two_le; have := h.odd; omega

theorem Range.n_ge : 4 ≤ n := by
  have := h.n_range
  cases F
  · exact this
  · exact le_trans (by norm_num) this.1

theorem Range.L_ge : n - 1 ≤ L F n ∧ L F n ≤ n ∧ 4 ≤ L F n := by
  have := h.n_range
  cases F
  · exact ⟨Nat.sub_le _ _, le_rfl, this⟩
  · have h1 := this.1
    refine ⟨le_rfl, Nat.sub_le _ _, ?_⟩
    change 4 ≤ n - 1
    omega

/-- A primitive prime of class `k`. -/
theorem exists_class {k : ℕ} (hk : 3 ≤ k) : ∃ x : ℕ, x.Prime ∧ index p f x = k ∧
    orderOf (p : ZMod x) = k * f ∧ k * f + 1 ≤ x := by
  have hf := h.f_pos
  have hkf : 3 ≤ k * f := le_trans hk (Nat.le_mul_of_pos_right k hf)
  obtain ⟨x, hx, hox⟩ := exists_primitive_prime h.three_le hkf
  refine ⟨x, hx, ?_, hox, ?_⟩
  · rw [index, Nat.cast_pow, orderOf_pow' _ (by omega), hox, Nat.gcd_eq_right (dvd_mul_left f k),
      Nat.mul_div_cancel _ hf]
  · have h1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hx.one_lt)
      (primitive_prime_dvd hx (by omega) hox)
    have := hx.one_lt
    omega

theorem index_self : index p f p = 0 := by
  have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.2 h.prime.ne_one
  have hf := h.f_pos
  rw [index, Nat.cast_pow, ZMod.natCast_self, zero_pow (by omega), orderOf_zero]

/-- A prime of positive index `k ≥ 3` is at least 5 and different from `p`. -/
theorem index_facts {r : ℕ} (hr : r.Prime) (h3 : 3 ≤ index p f r) :
    r ≠ p ∧ 3 < r ∧ ¬ r ∣ p - 1 := by
  have := Fact.mk hr
  have hp0 := h.prime.pos
  have h1 : index p f r ∣ r - 1 := by
    refine ZMod.orderOf_dvd_card_sub_one fun h0 ↦ ?_
    rw [index, h0, orderOf_zero] at h3
    omega
  have h2 := Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) h1
  refine ⟨?_, by omega, fun h4 ↦ ?_⟩
  · rintro rfl
    rw [index_self h] at h3; omega
  · have h5 : ((p : ℕ) : ZMod r) = 1 := by
      have := (ZMod.natCast_eq_zero_iff _ _).2 h4
      rw [Nat.cast_sub h.prime.one_le, Nat.cast_one] at this
      exact sub_eq_zero.1 this
    rw [index, Nat.cast_pow, h5, one_pow, orderOf_one] at h3
    omega

variable {S : Type v} [Group S] [Finite S] (hS : SFacts F p f n S)
include hS

/-- Primes of class `k ∣ 2i`, `1 ≤ i ≤ L`, divide `|S|`. -/
theorem class_dvd_card {r i : ℕ} (hr : r.Prime) (h3 : 3 ≤ index p f r) (hi : 1 ≤ i)
    (hiL : i ≤ L F n) (hk : index p f r ∣ 2 * i) : r ∣ Nat.card S := by
  have hq : 0 < p ^ f := pow_pos h.prime.pos f
  have h1 : r ∣ (p ^ f) ^ (2 * i) - 1 := (dvd_pow_sub_one hq _).2 hk
  have h2 := (index_facts h hr h3).2.1
  have ho := hS.order
  cases F
  · have h4 : r ∣ Nat.card S * 2 := by
      rw [ho]
      exact dvd_mul_of_dvd_right (h1.trans (dvd_prod_of_mem
        (fun i ↦ (p ^ f) ^ (2 * i) - 1) (mem_Icc.2 ⟨hi, hiL⟩))) _
    exact (hr.dvd_mul.1 h4).resolve_right fun h5 ↦ by
      have := Nat.le_of_dvd (by norm_num) h5; omega
  · have h4 : r ∣ Nat.card S * 4 := by
      rw [ho]
      exact dvd_mul_of_dvd_right (h1.trans (dvd_prod_of_mem
        (fun i ↦ (p ^ f) ^ (2 * i) - 1) (mem_Icc.2 ⟨hi, hiL⟩))) _
    exact (hr.dvd_mul.1 h4).resolve_right fun h5 ↦ by
      have h6 : r ∣ 2 ^ 2 := h5
      have := Nat.le_of_dvd (by norm_num) (hr.dvd_of_dvd_pow h6); omega

/-- `|S|_p = q^{nL}`. -/
theorem factorization_card : (Nat.card S).factorization p = f * (n * L F n) := by
  have hp := h.prime
  have hf := h.f_pos
  have hn := h.n_ge
  have hc : Nat.card S ≠ 0 := Nat.card_pos.ne'
  have hq1 : 1 < p ^ f := Nat.one_lt_pow (by omega) hp.one_lt
  have hnd : ∀ m, 0 < m → ¬ p ∣ (p ^ f) ^ m - 1 := by
    intro m hm h1
    have h2 : p ∣ (p ^ f) ^ m := dvd_pow (dvd_pow_self p (by omega)) (by omega)
    have h3 : 1 ≤ (p ^ f) ^ m := Nat.one_le_pow _ _ (by omega)
    have h4 := (Nat.dvd_sub h2 h1)
    rw [Nat.sub_sub_self h3] at h4
    exact hp.one_lt.ne' (Nat.dvd_one.1 h4)
  have hprod : ∀ m, ¬ p ∣ ∏ i ∈ Icc 1 m, ((p ^ f) ^ (2 * i) - 1) := by
    intro m h1
    obtain ⟨i, hi, h2⟩ := Prime.exists_mem_finset_dvd hp.prime h1
    exact hnd _ (by have := mem_Icc.1 hi; omega) h2
  have h2 : ¬ p ∣ 2 := fun h1 ↦ h.odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h1)
  have key : ∀ (c a R : ℕ), ¬ p ∣ c → ¬ p ∣ R → Nat.card S * c = (p ^ f) ^ a * R →
      (Nat.card S).factorization p = f * a := by
    intro c a R hc' hR e
    have hc0 : c ≠ 0 := by rintro rfl; exact hc' (dvd_zero _)
    have hR0 : R ≠ 0 := by rintro rfl; exact hR (dvd_zero _)
    have e1 := congrArg (fun m ↦ m.factorization p) e
    simp only [← pow_mul] at e1
    rw [Nat.factorization_mul hc hc0, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hR0,
      add_apply, add_apply, Nat.factorization_eq_zero_of_not_dvd hc',
      Nat.factorization_eq_zero_of_not_dvd hR, hp.factorization_pow, Finsupp.single_eq_same] at e1
    simpa using e1
  have ho := hS.order
  cases F
  · rw [key 2 (n ^ 2) _ h2 (hprod n) ho, sq]; rfl
  · refine key 4 (n * (n - 1)) (((p ^ f) ^ n - 1) * ∏ i ∈ Icc 1 (n - 1), ((p ^ f) ^ (2 * i) - 1))
      ?_ ?_ (by rw [ho, mul_assoc])
    · intro h1
      exact h2 (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from h1))
    · intro h1
      rcases hp.dvd_mul.1 h1 with h3 | h3
      · exact hnd n (by omega) h3
      · exact hprod _ h3

end

section

variable {F : Family} {p f n : ℕ} (h : Range F p f n) {G : Type u} {S : Type v} [Group G]
  [Group S] [Finite G] [Finite S] (hS : SFacts F p f n S) (hcl : InCl G S)

include hcl in
/-- `ω(G) ⊆ ω(S)`. -/
theorem InCl.orders (x : G) : ∃ y : S, orderOf y = orderOf x := by
  obtain ⟨-, φ, hφ⟩ := hcl
  exact ⟨φ x ^ (orderOf (φ x) / orderOf x), orderOf_pow_orderOf_div (orderOf_pos _).ne' (hφ x)⟩

include h hS hcl

/-- Lemma F for `G ∈ cl(S)`. -/
theorem not_dvd_normal {t : ℕ} (ht : t.Prime) (htp : t ≠ p) (npt : Nonadjacent G p t)
    (R : Subgroup G) (hR : R.Normal) (hpR : ¬ p ∣ Nat.card R) : ¬ t ∣ Nat.card R := by
  intro htR
  have hp := h.prime
  have := Fact.mk hp
  have := Fact.mk ht
  obtain ⟨g, hg⟩ := lemmaF h.odd htp R hpR htR npt
  obtain ⟨y, hy⟩ := hcl.orders g
  have h1 := hS.p_elements y _ (hy.trans hg)
  have hL := h.L_ge
  have hn := h.n_ge
  have hf := h.f_pos
  rw [hcl.1, factorization_card h hS] at h1
  have h2 : n + 1 ≤ f * (n * L F n) := by
    have : n * 4 ≤ n * L F n := Nat.mul_le_mul_left n hL.2.2
    nlinarith
  have h3 : p ^ (n + 1) ≤ p ^ (f * (n * L F n)) := Nat.pow_le_pow_right hp.pos h2
  have h4 : p * (2 * n + 1) ≤ p ^ (n + 1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left p ((two_mul_succ_le n).trans (Nat.pow_le_pow_left h.three_le n))
  omega

/-- (3.1), the case `L` even, i.e. (BC) with `n` even: no prime `s` of index `2n` divides `|K|`. -/
theorem case_even (hF : F = .BC) (hneven : Even n) (hpK : p ∣ Nat.card (solvableRadical G)) {s : ℕ}
    (hs : s.Prime) (hidx : index p f s = 2 * n) : ¬ s ∣ Nat.card (solvableRadical G) := by
  classical
  intro hsK
  subst hF
  have hp := h.prime
  have := Fact.mk hp
  have := Fact.mk hs
  have hn := h.n_ge
  have hf := h.f_pos
  set K := solvableRadical G with hKdef
  obtain ⟨hKn, hKs, -⟩ := solvableRadicalSpec G
  have adj : ∀ {a b : ℕ}, Nonadjacent S a b → Nonadjacent G a b := fun h' ↦
    h'.of_orders hcl.orders
  have hLn : L Family.BC n = n := rfl
  -- `x` of class `2n - 2`
  obtain ⟨x, hx, hxi, hxo, hxl⟩ := exists_class h (k := 2 * n - 2) (by omega)
  have := Fact.mk hx
  have hJ2n : 2 * n ∈ J Family.BC n := by
    have : ¬ Odd (2 * n) := by rw [Nat.not_odd_iff_even]; exact even_two_mul n
    simp only [J, eta, this, ite_false, Set.mem_ofPred_eq, hLn]; omega
  have hJx : 2 * n - 2 ∈ J Family.BC n := by
    have e : 2 * n - 2 = 2 * (n - 1) := by omega
    have : ¬ Odd (2 * n - 2) := by rw [Nat.not_odd_iff_even, e]; exact even_two_mul _
    simp only [J, eta, this, ite_false, Set.mem_ofPred_eq, hLn]; omega
  -- a third class
  obtain ⟨k, hk3, hkJ, hk1, hk2, i, hi1, hin, hki⟩ : ∃ k, 3 ≤ k ∧ k ∈ J Family.BC n ∧ k ≠ 2 * n ∧
      k ≠ 2 * n - 2 ∧ ∃ i, 1 ≤ i ∧ i ≤ n ∧ k ∣ 2 * i := by
    by_cases h4 : n = 4
    · subst h4
      refine ⟨3, le_rfl, ?_, by norm_num, by norm_num, 3, by norm_num, by norm_num, by norm_num⟩
      have : Odd 3 := by decide
      simp only [J, eta, this, ite_true, Set.mem_ofPred_eq, hLn]; omega
    · obtain ⟨m, hm⟩ := hneven
      refine ⟨2 * n - 4, by omega, ?_, by omega, by omega, n - 2, by omega, by omega,
        by rw [Nat.mul_sub]⟩
      have e : 2 * n - 4 = 2 * (n - 2) := by omega
      have : ¬ Odd (2 * n - 4) := by rw [Nat.not_odd_iff_even, e]; exact even_two_mul _
      simp only [J, eta, this, ite_false, Set.mem_ofPred_eq, hLn]; omega
  obtain ⟨z, hz, hzi, -, -⟩ := exists_class h hk3
  have hsG : s ∣ Nat.card G := hsK.trans (Subgroup.card_subgroup_dvd_card K)
  have hxG : x ∣ Nat.card G := hcl.1 ▸ class_dvd_card h hS hx (by omega) (i := n - 1)
    (by omega) (by rw [hLn]; omega) (by rw [hxi, Nat.mul_sub])
  have hzG : z ∣ Nat.card G := hcl.1 ▸ class_dvd_card h hS hz (by omega) hi1 hin (by rwa [hzi])
  have nsx : Nonadjacent G s x := adj (hS.classes s x hs hx (by rw [hidx]; exact hJ2n)
    (by rw [hxi]; exact hJx) (by omega))
  have nsz : Nonadjacent G s z := adj (hS.classes s z hs hz (by rw [hidx]; exact hJ2n)
    (by rwa [hzi]) (by omega))
  have nxz : Nonadjacent G x z := adj (hS.classes x z hx hz (by rw [hxi]; exact hJx)
    (by rwa [hzi]) (by omega))
  have hsx : s ≠ x := by rintro rfl; omega
  have hsz : s ≠ z := by rintro rfl; omega
  have hxz : x ≠ z := by rintro rfl; omega
  have hxK : ¬ x ∣ Nat.card K := fun hxK ↦
    (volI_textI_lemma2 G s x z hs hx hz hsx hsz hxz hsG hxG hzG nsx nsz nxz).1 ⟨hsK, hxK⟩
  obtain ⟨hsp, -, hsp1⟩ := index_facts h hs (by omega)
  obtain ⟨hxp, -, hxp1⟩ := index_facts h hx (by omega)
  have nps : Nonadjacent G p s := adj (hS.p_classes s hs (.inl hidx))
  have hno : Nonadjacent G (p ^ 2) x := adj (hS.no_p_sq rfl x hx hxi)
  -- `ord_s(p) = 2n h`, `h ∣ f`, is prime to `x`
  set o := orderOf (p : ZMod s) with ho
  obtain ⟨g, hgf, hog⟩ : ∃ g, g ∣ f ∧ o = 2 * n * g := by
    refine ⟨Nat.gcd o f, Nat.gcd_dvd_right _ _, ?_⟩
    rw [index, Nat.cast_pow, orderOf_pow' _ (by omega), ← ho] at hidx
    rw [← hidx, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
  have hg0 : 0 < g := Nat.pos_of_dvd_of_pos hgf hf
  have hxbig : (2 * n - 2) * f + 1 ≤ x := hxl
  have hxn : n < x := by
    have : 2 * n - 2 ≤ (2 * n - 2) * f := Nat.le_mul_of_pos_right _ hf
    omega
  have hxf : f < x := by
    have : 1 * f ≤ (2 * n - 2) * f := Nat.mul_le_mul_right f (by omega)
    omega
  have hco : Nat.Coprime x o := by
    refine (Nat.Prime.coprime_iff_not_dvd hx).2 fun h1 ↦ ?_
    rw [hog] at h1
    rcases hx.dvd_mul.1 h1 with h2 | h2
    · rcases hx.dvd_mul.1 h2 with h3 | h3
      · have := Nat.le_of_dvd (by norm_num) h3; omega
      · have := Nat.le_of_dvd (by omega) h3; omega
    · have := Nat.le_of_dvd hf (h2.trans hgf); omega
  -- the solvable group `X = K⟨y⟩` and a Hall `{p,s,x}`-subgroup `H` of it
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' x hxG
  let X := K ⊔ Subgroup.zpowers y
  have hXs : Group.IsSolvable X := isSolvable_sup K _ hKs inferInstance
  have hKX : K ≤ X := le_sup_left
  have hxX : x ∣ Nat.card X := by
    rw [← hy, ← Nat.card_zpowers]; exact Subgroup.card_dvd_of_le le_sup_right
  obtain ⟨H, hH1, hH2⟩ := exists_hall (fun r ↦ r = p ∨ r = s ∨ r = x) _ X hXs rfl
  let KX : Subgroup X := K.subgroupOf X
  have hKXc : Nat.card KX = Nat.card K := Nat.card_congr (Subgroup.subgroupOfEquivOfLe hKX).toEquiv
  let K' : Subgroup H := KX.subgroupOf H
  have hK'c : Nat.card K' = Nat.card (KX ⊓ H : Subgroup X) := by
    rw [← Subgroup.subgroupOf_map_subtype, Subgroup.card_map_of_injective H.subtype_injective]
  have hK'dvd : Nat.card K' ∣ Nat.card K := by
    rw [← hKXc, hK'c]
    exact Subgroup.card_dvd_of_le inf_le_left
  -- the `p`- and `s`-parts of `|K|` survive in `K'`
  have hpart : ∀ r k : ℕ, r.Prime → (r = p ∨ r = s ∨ r = x) → r ^ k ∣ Nat.card K →
      r ^ k ∣ Nat.card K' := by
    intro r k hr hrπ hrk
    have h1 : Nat.card KX ∣ H.index * Nat.card K' := by
      exact card_dvd_of_normal KX H |>.trans (by rw [hK'c])
    rw [hKXc] at h1
    exact (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hr).2
      fun h2 ↦ hH2 r hr h2 hrπ)).dvd_of_dvd_mul_left (hrk.trans h1)
  have hxH : x ∣ Nat.card H := by
    rw [← H.card_mul_index] at hxX
    exact (hx.dvd_mul.1 hxX).resolve_right fun h2 ↦ hH2 x hx h2 (.inr (.inr rfl))
  have hxK' : x ∣ Nat.card (H ⧸ K') := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup K'] at hxH
    exact (hx.dvd_mul.1 hxH).resolve_right fun h2 ↦ hxK (h2.trans hK'dvd)
  have hsK' : s ∣ Nat.card K' := by simpa using hpart s 1 hs (.inr (.inl rfl)) (by simpa using hsK)
  have hpK' : p ∣ Nat.card K' := by simpa using hpart p 1 hp (.inl rfl) (by simpa using hpK)
  have sub : ∀ {a b : ℕ}, Nonadjacent G a b → Nonadjacent H a b := fun h' ↦
    (h'.subgroup X).subgroup H
  have hK'1 : K' ≠ ⊥ := by
    intro h1
    rw [h1, Subgroup.card_bot] at hsK'
    exact hs.one_lt.ne' (Nat.dvd_one.1 hsK')
  have hHs : Group.IsSolvable H := inferInstance
  obtain ⟨r, N, hr, hNn, hN, hNK, hNr, hNc⟩ := exists_normal_pGroup_le K' inferInstance hK'1
  have hrK' : r ∣ Nat.card K' := by
    obtain ⟨k, hk⟩ := (@IsPGroup.iff_card r N _ ⟨hr⟩ _).1 hNr
    refine dvd_trans ?_ (Subgroup.card_dvd_of_le hNK)
    rw [hk]
    exact dvd_pow_self r fun h0 ↦ hN (Subgroup.card_eq_one.1 (by rw [hk, h0, pow_zero]))
  have hp2K : ¬ p ^ 2 ∣ Nat.card K := by
    rcases hH1 r hr (hrK'.trans (Subgroup.card_subgroup_dvd_card K')) with rfl | rfl | rfl
    · exfalso
      refine part_a hsp hsx.symm K' N hN hNK hNr hNc hsK' hxK' (sub nps) (sub nsx) hco
        fun m hm ↦ ?_
      -- `m ≤ f n² < 2n x`
      have h1 : r ^ m ∣ Nat.card S := hcl.1 ▸ (hm.trans hK'dvd).trans
        (Subgroup.card_subgroup_dvd_card K)
      have h2 := (hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').1 h1
      rw [factorization_card h hS, hLn] at h2
      rw [← ho, hog]
      have h3 : 2 * n ≤ 2 * n * g := Nat.le_mul_of_pos_right _ hg0
      have h4 : n * n * f < x * (2 * n) := by
        have h5 : n ≤ 2 * (2 * n - 2) := by omega
        have h6 : n * (n * f) ≤ n * (2 * (2 * n - 2) * f) := by gcongr
        nlinarith
      calc m ≤ f * (n * n) := h2
        _ = n * n * f := by ring
        _ < x * (2 * n) := h4
        _ ≤ x * (2 * n * g) := Nat.mul_le_mul_left x h3
    · exact fun h1 ↦ part_b h.odd hsp hxp K' N hN hNr hxK' (sub nps) (sub hno) hxp1
        (hpart p 2 hp (.inl rfl) h1)
    · exact absurd (hrK'.trans hK'dvd) hxK
  obtain ⟨R, hRn, -, hR1, hR2⟩ := exists_normal_coprime _ G K hKn hKs rfl p s hp hs hsp hsp1 hp2K
    hsK
  exact not_dvd_normal h hS hcl hs hsp nps R hRn hR1 hR2

omit hS hcl in
theorem uStar_cases : uStar F p f n = 2 * L F n ∨ (Odd (L F n) ∧ uStar F p f n = L F n) := by
  have hr := h.n_range
  cases F
  · by_cases h1 : Even n ∨ p ^ f % 4 = 1
    · left; simp only [uStar, h1, ite_true]; rfl
    · right
      refine ⟨Nat.not_even_iff_odd.1 fun h2 ↦ h1 (.inl h2), ?_⟩
      simp only [uStar, h1, ite_false]; rfl
  · by_cases h1 : p ^ f % 4 = 1
    · left
      simp only [uStar, h1, ite_true]
      change 2 * n - 2 = 2 * (n - 1)
      omega
    · right
      refine ⟨?_, by simp only [uStar, h1, ite_false]; rfl⟩
      obtain ⟨m, hm⟩ := hr.2
      exact ⟨m - 1, by change n - 1 = _; omega⟩

omit hS hcl in
theorem two_L_mem : 2 * L F n ∈ J F n := by
  have h1 := h.L_ge
  have : ¬ Odd (2 * L F n) := by rw [Nat.not_odd_iff_even]; exact even_two_mul _
  simp only [J, eta, this, ite_false, Set.mem_ofPred_eq]
  omega

omit hS hcl in
theorem L_mem (hL : Odd (L F n)) : L F n ∈ J F n := by
  have h1 := h.L_ge
  simp only [J, eta, hL, ite_true, Set.mem_ofPred_eq]
  omega

/-- (3.1). -/
theorem textI_31_aux (hpK : p ∣ Nat.card (solvableRadical G)) {r : ℕ} (hr : r.Prime)
    (hcls : index p f r = 2 * L F n ∨ (Odd (L F n) ∧ index p f r = L F n)) :
    ¬ r ∣ Nat.card (solvableRadical G) := by
  have hL := h.L_ge
  by_cases hodd : Odd (L F n)
  swap
  · -- `L` even: (BC) with `n` even
    have h2 : index p f r = 2 * L F n := hcls.resolve_right fun h3 ↦ hodd h3.1
    cases F
    · exact case_even h hS hcl rfl (Nat.not_odd_iff_even.1 hodd) hpK hr h2
    · exfalso
      obtain ⟨m, hm⟩ := h.n_range.2
      exact hodd ⟨m - 1, by change n - 1 = _; have := h.n_ge; omega⟩
  -- `L` odd: take a prime `t` of the other class
  intro hrK
  have hrJ : index p f r ∈ J F n := by
    rcases hcls with h1 | h1
    · rw [h1]; exact two_L_mem h
    · rw [h1.2]; exact L_mem h hodd
  obtain ⟨k, hk3, hkJ, hk2L, hkr, hkc⟩ : ∃ k, 3 ≤ k ∧ k ∈ J F n ∧ k ∣ 2 * L F n ∧
      index p f r ≠ k ∧ (k = 2 * L F n ∨ (Odd (L F n) ∧ k = L F n)) := by
    rcases hcls with h1 | h1
    · exact ⟨L F n, by omega, L_mem h hodd, dvd_mul_left _ _, by omega, .inr ⟨hodd, rfl⟩⟩
    · exact ⟨2 * L F n, by omega, two_L_mem h, dvd_rfl, by omega, .inl rfl⟩
  obtain ⟨t, ht, hti, -, -⟩ := exists_class h hk3
  have adj : ∀ {a b : ℕ}, Nonadjacent S a b → Nonadjacent G a b := fun h' ↦
    h'.of_orders hcl.orders
  have hr3 : 3 ≤ index p f r := by rcases hcls with h1 | h1 <;> omega
  have hr2L : index p f r ∣ 2 * L F n := by
    rcases hcls with h1 | h1
    · rw [h1]
    · rw [h1.2]; exact dvd_mul_left _ _
  have hrt : r ≠ t := by rintro rfl; exact hkr hti
  exact (volI_textI_lemma2 G p r t h.prime hr ht (index_facts h hr hr3).1.symm
    (index_facts h ht (by omega)).1.symm hrt (hpK.trans (Subgroup.card_subgroup_dvd_card _))
    (hrK.trans (Subgroup.card_subgroup_dvd_card _))
    (hcl.1 ▸ class_dvd_card h hS ht (by omega) (i := L F n) (by omega) le_rfl (by rwa [hti]))
    (adj (hS.p_classes r hr hcls)) (adj (hS.p_classes t ht (by rwa [hti])))
    (adj (hS.classes r t hr ht hrJ (by rwa [hti]) (by rwa [hti])))).1 ⟨hpK, hrK⟩

/-- (3.2), first half, for any two normal subgroups `B ≤ A ≤ K` with `A/B` a `p`-group. -/
theorem textI_32_section (hpK : p ∣ Nat.card (solvableRadical G)) (A B : Subgroup G) (hA : A.Normal)
    (hB : B.Normal) (hBA : B ≤ A) (hAK : A ≤ solvableRadical G) (m : ℕ)
    (hm : B.relIndex A = p ^ m) : 2 * L F n * f ∣ m := by
  have hp := h.prime
  have := Fact.mk hp
  have hL := h.L_ge
  obtain ⟨s, hs, hsi, hso, -⟩ := exists_class h (k := 2 * L F n) (by omega)
  have := Fact.mk hs
  have hsK := textI_31_aux h hS hcl hpK hs (.inl hsi)
  have hsp := (index_facts h hs (by omega)).1
  have hsG : s ∣ Nat.card G := hcl.1 ▸ class_dvd_card h hS hs (by omega) (i := L F n) (by omega)
    le_rfl (by rw [hsi])
  have nps : Nonadjacent G p s := (hS.p_classes s hs (.inl hsi)).of_orders hcl.orders
  obtain ⟨c, hc⟩ := exists_prime_orderOf_dvd_card' s hsG
  let c' : G ⧸ B := QuotientGroup.mk c
  have hc's : c' ^ s = 1 := by
    change ((c : G ⧸ B)) ^ s = 1
    rw [← QuotientGroup.mk_pow, ← hc, pow_orderOf_eq_one, QuotientGroup.mk_one]
  have hc'1 : c' ≠ 1 := by
    intro h1
    have h2 : c ∈ B := (QuotientGroup.eq_one_iff c).1 h1
    have h3 : s ∣ Nat.card B := by
      rw [← hc, ← Subgroup.orderOf_mk c h2]; exact orderOf_dvd_natCard _
    exact hsK (h3.trans (Subgroup.card_dvd_of_le (hBA.trans hAK)))
  let A' := A.map (QuotientGroup.mk' B)
  have hA'n : A'.Normal := Subgroup.Normal.map hA _ (QuotientGroup.mk'_surjective B)
  have hA'c : Nat.card A' = p ^ m := by
    have h1 := card_map_mk hBA
    rw [← relIndex_mul_card' hBA, hm] at h1
    exact (Nat.eq_of_mul_eq_mul_right Nat.card_pos h1).symm
  have hA'p : IsPGroup p A' := IsPGroup.of_card hA'c
  let C := Subgroup.zpowers c'
  have hCs : IsPGroup s C := by
    refine IsPGroup.of_card (n := 1) ?_
    rw [Nat.card_zpowers, orderOf_eq_prime hc's hc'1, pow_one]
  let act : MulAction C A' :=
    MulAction.compHom A' ((MulAut.conjNormal : G ⧸ B →* MulAut A').comp C.subtype)
  have h1 := hCs.card_modEq_card_fixedPoints A'
  have h2 : Nat.card (MulAction.fixedPoints C A') = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b ↦ ?_⟩, ⟨⟨1, fun g ↦ map_one (MulAut.conjNormal (g : G ⧸ B))⟩⟩⟩
    have key : ∀ a : MulAction.fixedPoints C A', (a : A') = 1 := by
      intro a
      have h3 : MulAut.conjNormal c' (a : A') = a := a.property ⟨c', Subgroup.mem_zpowers c'⟩
      have h4 : c' * ((a : A') : G ⧸ B) * c'⁻¹ = ((a : A') : G ⧸ B) := by
        simpa using congrArg Subtype.val h3
      obtain ⟨i, hi⟩ := hA'p a
      exact Subtype.ext ((nps.quotient B).eq_one_of_commute hp hs hsp.symm (i := i) (j := 1)
        (by simpa using congrArg Subtype.val hi) (by rwa [pow_one]) hc'1
        (mul_inv_eq_iff_eq_mul.1 h4).symm)
    exact Subtype.ext ((key a).trans (key b).symm)
  rw [hA'c, h2] at h1
  rw [← hso, orderOf_dvd_iff_pow_eq_one]
  have h3 := (ZMod.natCast_eq_natCast_iff _ _ _).2 h1
  push_cast at h3
  exact h3

end

/-- **TEXT I, (3.1).** -/
theorem textI_31 : TextI_31.{u, v} := by
  intro F p f n h G S _ _ _ _ hS hcl hpK r hr hcls
  refine textI_31_aux h hS hcl hpK hr ?_
  rcases hcls with h1 | h1 | h1
  · exact .inl h1
  · exact .inr h1
  · rcases uStar_cases h with h2 | h2
    · exact .inl (h1.trans h2)
    · exact .inr ⟨h2.1, h1.trans h2.2⟩

/-- **TEXT I, (3.2).** -/
theorem textI_32 : TextI_32.{u, v} := by
  intro F p f n h G S _ _ _ _ hS hcl hpK
  have hp := h.prime
  have hL := h.L_ge
  have hf := h.f_pos
  obtain ⟨hKn, hKs, -⟩ := solvableRadicalSpec G
  refine ⟨fun A B hAB hAK m hm ↦ textI_32_section h hS hcl hpK A B hAB.normal_top hAB.normal_bot
    hAB.lt.le hAK m hm, ?_⟩
  set K := solvableRadical G with hK
  obtain ⟨j, hj⟩ : 2 * L F n * f ∣ (Nat.card K).factorization p :=
    dvd_factorization_card _ G K hKn hKs rfl p _ hp fun A B hA hB hBA hAK m hm ↦
      textI_32_section h hS hcl hpK A B hA hB hBA hAK m hm
  have h1 : (Nat.card K).factorization p + K.index.factorization p = f * (n * L F n) := by
    rw [← factorization_card h hS, ← hcl.1, ← K.card_mul_index,
      Nat.factorization_mul Nat.card_pos.ne' K.index_ne_zero_of_finite, add_apply]
  have h2 : 1 ≤ (Nat.card K).factorization p :=
    (hp.dvd_iff_one_le_factorization Nat.card_pos.ne').1 hpK
  have hLf : 0 < L F n * f := Nat.mul_pos (by omega) hf
  have hj1 : 1 ≤ j := by
    by_contra h3
    have : j = 0 := by omega
    rw [this, mul_zero] at hj; omega
  have h2j : 2 * j ≤ n := by
    have h4 : (L F n * f) * (2 * j) ≤ (L F n * f) * n := by
      calc (L F n * f) * (2 * j) = 2 * L F n * f * j := by ring
        _ ≤ f * (n * L F n) := by rw [← hj]; omega
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left h4 hLf
  refine ⟨j, hj1, h2j, ?_, ?_⟩
  · rw [hj, ← pow_mul]; congr 1; ring
  · rw [← pow_mul]
    congr 1
    obtain ⟨i, rfl⟩ : ∃ i, n = 2 * j + i := ⟨n - 2 * j, by omega⟩
    rw [hj] at h1
    rw [Nat.add_sub_cancel_left]
    have h5 : f * ((2 * j + i) * L F (2 * j + i)) =
      2 * L F (2 * j + i) * f * j + f * (L F (2 * j + i) * i) := by ring
    omega

end Kourovka.Item4
