import KourovkaLean.TrackB.IV.Cent345
import KourovkaLean.TrackB.IV.Reduction

/-!
# `PSL(3,4)` (`IV_3_four`, `IV_3_four_good`)
-/

namespace Kourovka.Blueprint.TB4

open Allowed Subgroup Module
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

section
variable {F : Type} [Field F] [Finite F]

/-- A matrix of determinant 1 over `F_4` that commutes with `N ≠ 0`, `N² = 0`: `S⁴` is scalar.
(Line 844: "a repeated eigenvalue a …, the third eigenvalue is a^{-2} = a".) -/
theorem scalar_four (hF : ∀ a : F, a ≠ 0 → a ^ 3 = 1) (h2 : (2 : F) = 0)
    {S N : Matrix (Fin 3) (Fin 3) F} (hN : N ≠ 0) (hN2 : N * N = 0) (hc : N * S = S * N)
    (hdet : S.det = 1) : ∃ a : F, S ^ 4 = a • (1 : Matrix (Fin 3) (Fin 3) F) := by
  let n : (Fin 3 → F) →ₗ[F] (Fin 3 → F) := Matrix.toLin' N
  let s : (Fin 3 → F) →ₗ[F] (Fin 3 → F) := Matrix.toLin' S
  have hnn : ∀ x, n (n x) = 0 := fun x ↦ by
    change Matrix.toLin' N (Matrix.toLin' N x) = 0
    rw [← Matrix.toLin'_mul_apply, hN2]; simp
  have hns : ∀ x, n (s x) = s (n x) := fun x ↦ by
    change Matrix.toLin' N (Matrix.toLin' S x) = Matrix.toLin' S (Matrix.toLin' N x)
    rw [← Matrix.toLin'_mul_apply, ← Matrix.toLin'_mul_apply, hc]
  obtain ⟨u, hu⟩ : ∃ u, n u ≠ 0 := by
    by_contra h
    push Not at h
    apply hN
    have : Matrix.toLin' N = 0 := LinearMap.ext h
    exact Matrix.toLin'.injective (this.trans (map_zero _).symm)
  set v := n u with hv
  -- a second vector in the kernel
  obtain ⟨w, hw, hwv⟩ : ∃ w ∈ LinearMap.ker n, w ∉ Submodule.span F {v} := by
    by_contra h
    push Not at h
    have h1 : LinearMap.ker n ≤ Submodule.span F {v} := h
    have h3 : LinearMap.range n ≤ LinearMap.ker n := by
      rintro _ ⟨x, rfl⟩; exact hnn x
    have h4 := LinearMap.finrank_range_add_finrank_ker n
    have h5 := Submodule.finrank_mono h1
    have h6 := Submodule.finrank_mono h3
    have h7 := finrank_span_singleton (K := F) hu
    rw [h7] at h5
    simp at h4
    omega
  have hw0 : n w = 0 := hw
  have hli : LinearIndependent F ![v, w, u] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_three] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Matrix.cons_val] at hg
    have h1 := congrArg n hg
    rw [map_add, map_add, map_smul, map_smul, map_smul, hw0, hnn u, map_zero, smul_zero, smul_zero,
      zero_add, zero_add] at h1
    have g2 : g 2 = 0 := (smul_eq_zero.1 h1).resolve_right hu
    rw [g2, zero_smul, add_zero] at hg
    have g1 : g 1 = 0 := by
      by_contra h
      refine hwv (Submodule.mem_span_singleton.2 ⟨-(g 1)⁻¹ * g 0, ?_⟩)
      have h3 : g 1 • w = -(g 0 • v) := eq_neg_of_add_eq_zero_right hg
      have h4 : w = (g 1)⁻¹ • (g 1 • w) := by rw [smul_smul, inv_mul_cancel₀ h, one_smul]
      rw [h4, h3, smul_neg, smul_smul, neg_mul, neg_smul]
    rw [g1, zero_smul, add_zero] at hg
    have g0 : g 0 = 0 := (smul_eq_zero.1 hg).resolve_right hu
    intro i
    fin_cases i
    exacts [g0, g1, g2]
  let b : Basis (Fin 3) F (Fin 3 → F) := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have b0 : b 0 = v := by simp [b]
  have b1 : b 1 = w := by simp [b]
  have b2 : b 2 = u := by simp [b]
  have hrep : ∀ x, x = b.repr x 0 • v + b.repr x 1 • w + b.repr x 2 • u := by
    intro x
    have h1 := b.sum_repr x
    rw [Fin.sum_univ_three, b0, b1, b2] at h1
    exact h1.symm
  obtain ⟨a, ha⟩ : ∃ a, a = b.repr (s u) 2 := ⟨_, rfl⟩
  have hsv : s v = a • v := by
    rw [hv, ← hns, hrep (s u), map_add, map_add, map_smul, map_smul, map_smul, hw0, ← hv, hnn u,
      smul_zero, smul_zero, zero_add, zero_add, ← ha]
  have hsw : b.repr (s w) 2 = 0 := by
    have h1 : n (s w) = 0 := by rw [hns, hw0, map_zero]
    rw [hrep (s w), map_add, map_add, map_smul, map_smul, map_smul, hw0, hnn u, smul_zero, smul_zero,
      zero_add, zero_add] at h1
    exact (smul_eq_zero.1 h1).resolve_right hu
  obtain ⟨c, hc1⟩ : ∃ c, c = b.repr (s w) 1 := ⟨_, rfl⟩
  -- the determinant is `a² c`
  have hd : a * a * c = 1 := by
    have h1 : LinearMap.det s = 1 := by rw [LinearMap.det_toLin']; exact hdet
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three] at h1
    simp only [LinearMap.toMatrix_apply, b0, b1, b2, hsv, hsw, map_smul, Finsupp.smul_apply] at h1
    rw [← ha, ← hc1, ← b0, b.repr_self] at h1
    simp only [Finsupp.single_apply, smul_eq_mul] at h1
    norm_num at h1
    linear_combination h1
  have ha0 : a ≠ 0 := by rintro rfl; simp at hd
  have hca : c = a := by
    have h1 := hF a ha0
    calc c = a ^ 3 * c := by rw [h1, one_mul]
      _ = a * (a * a * c) := by ring
      _ = a := by rw [hd, mul_one]
  -- `(S - a)³ = 0`
  let t : (Fin 3 → F) →ₗ[F] (Fin 3 → F) := s - a • LinearMap.id
  have ht : ∀ x, t x = s x - a • x := fun x ↦ rfl
  have tv : t v = 0 := by rw [ht, hsv, sub_self]
  have tw : t w = b.repr (s w) 0 • v := by
    rw [ht]; nth_rw 1 [hrep (s w)]
    rw [hsw, ← hc1, hca, zero_smul]; abel
  have tu : t u = b.repr (s u) 0 • v + b.repr (s u) 1 • w := by
    rw [ht]; nth_rw 1 [hrep (s u)]
    rw [← ha]; abel
  have t3 : ∀ x, t (t (t x)) = 0 := by
    intro x
    rw [hrep x]
    simp only [map_add, map_smul, tv, tw, tu, smul_zero, map_zero, add_zero, zero_add]
  have hT : (S - a • 1) ^ 4 = 0 := by
    have h1 : Matrix.toLin' (S - a • 1) = t := by
      rw [map_sub, map_smul, Matrix.toLin'_one]
    apply (Matrix.toLin' (R := F) (n := Fin 3) (m := Fin 3)).injective
    rw [Matrix.toLin'_pow, h1, map_zero]
    refine LinearMap.ext fun x ↦ ?_
    change t (t (t (t x))) = 0
    exact t3 (t x)
  haveI : CharP F 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
  refine ⟨a ^ 4, ?_⟩
  have h4 : Commute S (a • 1) := (Commute.one_right S).smul_right a
  have h5 : (S - a • 1) ^ 2 ^ 2 = S ^ 2 ^ 2 - (a • 1) ^ 2 ^ 2 := by
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact sub_pow_char_pow_of_commute 2 2 h4
  norm_num at h5
  rw [hT] at h5
  rw [sub_eq_zero.1 h5.symm, _root_.smul_pow, one_pow]

/-- No element of order 6 in `PSL(3,4)`. -/
theorem no_six (h4 : Nat.card F = 4) (x : Matrix.ProjectiveSpecialLinearGroup (Fin 3) F) :
    orderOf x ≠ 6 := by
  intro hx
  haveI := Fintype.ofFinite F
  have hF : ∀ a : F, a ≠ 0 → a ^ 3 = 1 := by
    intro a ha
    have := FiniteField.pow_card_sub_one_eq_one a ha
    rwa [← Nat.card_eq_fintype_card, h4] at this
  have h2 : (2 : F) = 0 := by
    have h1 := FiniteField.cast_card_eq_zero F
    rw [← Nat.card_eq_fintype_card, h4] at h1
    have h3 : (2 : F) * 2 = 0 := by norm_num at h1 ⊢; exact h1
    simpa using h3
  obtain ⟨X, rfl⟩ := QuotientGroup.mk_surjective x
  have hcen : ∀ n : ℕ, (QuotientGroup.mk X : Matrix.ProjectiveSpecialLinearGroup (Fin 3) F) ^ n = 1 ↔
      X ^ n ∈ center (Matrix.SpecialLinearGroup (Fin 3) F) := by
    intro n
    rw [← QuotientGroup.mk_pow]; exact QuotientGroup.eq_one_iff _
  have hz3 : ∀ z ∈ center (Matrix.SpecialLinearGroup (Fin 3) F), z ^ 3 = 1 := by
    intro z hz
    obtain ⟨r, hr, hr'⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hz
    refine Subtype.ext ?_
    rw [Matrix.SpecialLinearGroup.coe_pow, ← hr', ← map_pow]
    rw [Fintype.card_fin] at hr
    rw [hr]; simp
  have h6 : X ^ 6 ∈ center (Matrix.SpecialLinearGroup (Fin 3) F) :=
    (hcen 6).1 (hx ▸ pow_orderOf_eq_one _)
  have h9 : X ^ 9 ≠ 1 := by
    intro h
    have h1 : (QuotientGroup.mk X : Matrix.ProjectiveSpecialLinearGroup (Fin 3) F) ^ 9 = 1 := by
      rw [← QuotientGroup.mk_pow, h]; rfl
    have h3 := orderOf_dvd_of_pow_eq_one h1
    rw [hx] at h3; omega
  have h18 : (X ^ 9) * (X ^ 9) = 1 := by
    rw [← pow_add, show 9 + 9 = 6 * 3 by norm_num, pow_mul]; exact hz3 _ h6
  let U : Matrix (Fin 3) (Fin 3) F := ((X ^ 9 : Matrix.SpecialLinearGroup (Fin 3) F) :
    Matrix (Fin 3) (Fin 3) F)
  have hU : U * U = 1 := congrArg Subtype.val h18
  have hcX : U * (X : Matrix (Fin 3) (Fin 3) F) = (X : Matrix (Fin 3) (Fin 3) F) * U :=
    congrArg Subtype.val (((Commute.refl X).pow_left 9).eq)
  obtain ⟨a, ha⟩ := scalar_four hF h2 (S := (X : Matrix (Fin 3) (Fin 3) F)) (N := U - 1)
    (fun h ↦ h9 (Subtype.ext (sub_eq_zero.1 h))) (by
      have h1 : (U - 1) * (U - 1) = U * U - (2 : F) • U + 1 := by
        rw [sub_mul, mul_sub, mul_one, one_mul, two_smul]; abel
      rw [h1, hU, h2, zero_smul, sub_zero, ← two_smul F (1 : Matrix (Fin 3) (Fin 3) F), h2, zero_smul])
    (by rw [sub_mul, mul_sub, hcX, one_mul, mul_one]) X.2
  have h4c : X ^ 4 ∈ center (Matrix.SpecialLinearGroup (Fin 3) F) := by
    rw [mem_center_iff]
    intro g
    refine Subtype.ext ?_
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_pow, ha]
    simp
  have h3 := orderOf_dvd_of_pow_eq_one ((hcen 4).2 h4c)
  rw [hx] at h3; omega
end

/-- `|N(C)| ≤ (m - 1) m`: a conjugate of `x` in `C` is one of the `m - 1` nontrivial elements. -/
theorem ht_norm_le {S : Type} [Group S] [Finite S] {m : ℕ} {x : S} (hx1 : x ≠ 1)
    (hc : Nat.card (centralizer {x}) = m) :
    Nat.card (normalizer (centralizer {x} : Set S)) ≤ (m - 1) * m := by
  classical
  set C := centralizer {x} with hC
  set N := normalizer (C : Set S) with hN
  have hxC : x ∈ C := mem_centralizer_singleton_iff.2 rfl
  have h7 : C ≤ N := le_normalizer
  let f : ↥N ⧸ C.subgroupOf N → {y : C // y ≠ 1} := fun q ↦
    ⟨⟨q.out * x * (q.out : S)⁻¹, (mem_normalizer_iff.1 q.out.2 x).1 hxC⟩, fun h ↦ hx1 (by
      have := congrArg Subtype.val h
      simpa [mul_inv_eq_one] using this)⟩
  have hf : Function.Injective f := by
    intro a b h
    have h1 : (a.out : S) * x * (a.out : S)⁻¹ = b.out * x * (b.out : S)⁻¹ :=
      congrArg (fun z : {y : C // y ≠ 1} ↦ ((z : C) : S)) h
    rw [← a.out_eq', ← b.out_eq']
    refine (QuotientGroup.eq.2 (mem_subgroupOf.2 ?_)).symm
    rw [coe_mul, coe_inv, mem_centralizer_singleton_iff]
    calc ((b.out : S)⁻¹ * a.out) * x = (b.out : S)⁻¹ * (a.out * x * (a.out : S)⁻¹) * a.out := by group
      _ = _ := by rw [h1]; group
  have h6 : Nat.card (↥N ⧸ C.subgroupOf N) ≤ m - 1 := by
    refine (Nat.card_le_card_of_injective f hf).trans ?_
    have h8 : Nat.card (Option {y : C // y ≠ 1}) = Nat.card C := Nat.card_congr (Equiv.optionSubtypeNe (1 : C))
    rw [Finite.card_option, hc] at h8
    omega
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (C.subgroupOf N),
    Nat.card_congr (subgroupOfEquivOfLe h7).toEquiv, hc]
  exact Nat.mul_le_mul_right _ h6

theorem iv_3_four : IV_3_four := by
  intro hO hS d q hd hq
  have hNS := nonabSimple_lie hO hS d
  haveI := hNS.1
  have hcard : Nat.card d.Group = 20160 := by
    rw [hO d, hd, lieOrder, inndiagOrder, diagNumber, hq]; decide +kernel
  have hq2 : q.p = 2 := by
    have h1 : q.p ∣ 2 ^ 2 := by
      rw [show 2 ^ 2 = q.card by rw [hq]; norm_num, q.card_def]; exact dvd_pow_self _ q.exponent_pos.ne'
    exact (Nat.prime_dvd_prime_iff_eq q.prime_p Nat.prime_two).1 (q.prime_p.dvd_of_dvd_pow h1)
  have hcl : InIVcl d.val := by rw [hd]; exact ⟨rfl, hq2, hq.symm.le⟩
  have hm : ivM d.val = 7 := by
    obtain ⟨a, ha, -, -, -, ho⟩ := card_form (k := 2) hq2 hq.symm.le
    obtain ⟨m, D, e1, e2, -, e3, -⟩ := data_A ha ho
    have ha3 : a = 3 := by omega
    subst ha3
    rw [hd, e1]
    rw [e2] at e3
    norm_num at e3; omega
  -- 7
  obtain ⟨c7, i7, n7⟩ := iv_345_centralizer hO hS d hcl
  rw [hm] at i7 n7 c7
  have hv : ivC d.val = 3 := by rw [hd]; rfl
  rw [hv, hcard] at n7
  -- 5
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h5 : ∀ (t : ℕ) (x : d.Group), t.Prime → t ∣ 5 → orderOf x = t →
      IsCyclic (centralizer {x}) ∧ Nat.card (centralizer {x}) = 5 := by
    intro t x ht ht5 hx
    obtain rfl := (Nat.prime_dvd_prime_iff_eq ht (by norm_num)).1 ht5
    have h1 := (iii_centralizers_A d 2 q (.inl hd) 5 x ht hx).2 le_rfl (by
      have hb : ordBase d.val = 4 := by
        rw [hd, show ordBase (.A 2 q) = (q.card : ℤ) from rfl, hq]; rfl
      rw [hb]
      exact orderOf_eq_prime (by decide) (by decide))
    have h2 : (ordBase d.val ^ 2 - 1).natAbs = 15 := by
      rw [hd, show ordBase (.A 2 q) = (q.card : ℤ) from rfl, hq]; norm_num
    have h3 : diagNumber d.val = 3 := by
      rw [hd]; change Nat.gcd 3 (q.card - 1) = 3; rw [hq]; rfl
    rw [h2, h3, show 15 = 5 * 3 by norm_num] at h1
    have h4 := Nat.dvd_of_mul_dvd_mul_right (by norm_num) h1
    have h5 : 5 ∣ Nat.card (centralizer {x}) := by
      have h6 := _root_.orderOf_dvd_natCard (⟨x, mem_centralizer_singleton_iff.2 rfl⟩ : centralizer {x})
      rwa [Subgroup.orderOf_mk, hx] at h6
    have h6 := Nat.dvd_antisymm h4 h5
    exact ⟨isCyclic_of_prime_card h6, h6⟩
  have mc5 : (5 : ℕ).Coprime (Nat.card d.Group / 5) := by rw [hcard]; decide
  have md5 : 5 ∣ Nat.card d.Group := by rw [hcard]; decide
  have i5 := ht_iso h5
  obtain ⟨x5, hx5⟩ := exists_prime_orderOf_dvd_card' 5 md5
  have hx51 : x5 ≠ 1 := by rintro rfl; rw [orderOf_one] at hx5; norm_num at hx5
  have n5 : Nat.card (normalizer (centralizer {x5} : Set d.Group)) = 2 * 5 := by
    have h6 := Subgroup.card_dvd_of_le (Subgroup.le_normalizer (H := centralizer {x5}))
    rw [(h5 5 x5 (by norm_num) dvd_rfl hx5).2] at h6
    obtain ⟨k, hk⟩ := h6
    have h7 := ht_norm_le hx51 (h5 5 x5 (by norm_num) dvd_rfl hx5).2
    have h8 := ht_index (k := k) h5 mc5 md5 (by norm_num) dvd_rfl hx5 (by rw [hk, mul_comm])
    rw [hcard] at h8
    rw [hk] at h7 ⊢
    have h9 : k ≤ 4 := by omega
    have h10 : 4032 % 5 = k % 5 := h8
    omega
  have p5 := ht_count h5 mc5 md5 (by norm_num) dvd_rfl hx5 n5
  rw [hcard] at p5
  -- the counts
  have cnt : ∀ r : ℕ, r.Prime → (∀ x : d.Group, orderOf x = r → Nat.card (centralizer {x}) = r) →
      PiIsolated d.Group (piOf r) →
      Nat.card {y : d.Group // orderOf y = r} = piCount d.Group (piOf r) := by
    intro r hr hcr hi
    refine Nat.card_congr (Equiv.subtypeEquivRight fun y ↦ ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩)
    · refine ⟨fun h1 ↦ hr.ne_one (by rw [← h, h1, orderOf_one]), fun s hs hsy ↦ ?_⟩
      exact h ▸ hsy
    · obtain ⟨s, hs, hsy⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.1 h1)
      obtain rfl : s = r := (Nat.prime_dvd_prime_iff_eq hs hr).1 (h2 s hs hsy)
      have hw : orderOf (y ^ (orderOf y / s)) = s := orderOf_pow_orderOf_div (orderOf_pos y).ne' hsy
      have h3 : y ∈ centralizer {y ^ (orderOf y / s)} := by
        rw [mem_centralizer_singleton_iff]
        exact (Commute.pow_right (Commute.refl y) _).eq
      have h4 := _root_.orderOf_dvd_natCard (⟨y, h3⟩ : centralizer {y ^ (orderOf y / s)})
      rw [Subgroup.orderOf_mk, hcr _ hw] at h4
      exact Nat.dvd_antisymm h4 hsy
  -- no elements of order 6
  obtain ⟨F, iF, iFin, hF, ⟨e⟩⟩ := iii_Link_A d 2 q hd
  have h6 : ∀ y : d.Group, ¬ 6 ∣ orderOf y := by
    intro y h
    have h1 : orderOf (y ^ (orderOf y / 6)) = 6 := orderOf_pow_orderOf_div (orderOf_pos y).ne' h
    exact no_six (hF.trans hq) (e (y ^ (orderOf y / 6))) (by rw [e.orderOf_eq]; exact h1)
  have hdv : ∀ (y : d.Group) (r : ℕ), r.Prime → r ∣ orderOf y → r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 := by
    intro y r hr h
    have h1 : r ∣ 2 ^ 6 * 3 ^ 2 * 5 * 7 := by
      rw [show 2 ^ 6 * 3 ^ 2 * 5 * 7 = Nat.card d.Group by rw [hcard]; norm_num]
      exact h.trans (_root_.orderOf_dvd_natCard y)
    rcases hr.dvd_mul.1 h1 with h1 | h1
    · rcases hr.dvd_mul.1 h1 with h1 | h1
      · rcases hr.dvd_mul.1 h1 with h1 | h1
        · exact .inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow h1))
        · exact .inr (.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).1 (hr.dvd_of_dvd_pow h1)))
      · exact .inr (.inr (.inl ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).1 h1)))
    · exact .inr (.inr (.inr ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).1 h1)))
  have j5 : ∀ y : d.Group, 5 ∣ orderOf y → ∀ r : ℕ, r.Prime → r ∣ orderOf y → r = 5 := fun y h r hr hry ↦
    (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).1 (i5 y ⟨5, dvd_rfl, by norm_num, h⟩ r hr hry)
  have j7 : ∀ y : d.Group, 7 ∣ orderOf y → ∀ r : ℕ, r.Prime → r ∣ orderOf y → r = 7 := fun y h r hr hry ↦
    (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).1 (i7 y ⟨7, dvd_rfl, by norm_num, h⟩ r hr hry)
  have hiso : ∀ y : d.Group, ∀ r t : ℕ, r.Prime → t.Prime → r ∣ orderOf y → t ∣ orderOf y → r = t := by
    intro y r t hr ht hry hty
    have h23 : 2 ∣ orderOf y → 3 ∣ orderOf y → False := fun a b ↦
      h6 y (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) a b)
    rcases hdv y r hr hry with rfl | rfl | rfl | rfl
    · rcases hdv y t ht hty with rfl | rfl | rfl | rfl
      · rfl
      · exact (h23 hry hty).elim
      · exact j5 y hty _ hr hry
      · exact j7 y hty _ hr hry
    · rcases hdv y t ht hty with rfl | rfl | rfl | rfl
      · exact (h23 hty hry).elim
      · rfl
      · exact j5 y hty _ hr hry
      · exact j7 y hty _ hr hry
    · exact (j5 y hry t ht hty).symm
    · exact (j7 y hry t ht hty).symm
  refine ⟨hcard, by norm_num, fun s _ y ⟨t, hts, ht, hty⟩ r hr hry ↦ ?_, ?_, ?_⟩
  · rw [Set.mem_singleton_iff] at hts ⊢
    exact (hiso y r t hr ht hry hty).trans hts
  · have := cnt 5 (by norm_num) (fun x hx ↦ (h5 5 x (by norm_num) dvd_rfl hx).2) i5
    omega
  · have := cnt 7 (by norm_num) (fun x hx ↦ (c7 7 x (by norm_num) dvd_rfl hx).2.1) i7
    omega

theorem iv_3_four_good : IV_3_four_good := by
  intro hO hS hT hGK d q hd hq G _ hG
  have hNS := nonabSimple_lie hO hS d
  haveI := hNS.1
  haveI := InCl.finite hG
  obtain ⟨hcard, -, hiso, n5, n7⟩ := iv_3_four hO hS d q hd hq
  have hcG : Nat.card G = 20160 := hG.1.trans hcard
  have na : ∀ a b : ℕ, a.Prime → b.Prime → a ≠ b → b ∈ ({2, 3, 5, 7} : Set ℕ) → Nonadjacent d.Group a b := by
    rintro a b ha hb hab hb' ⟨y, hy⟩
    exact hab (hiso b hb' y ⟨b, rfl, hb, hy ▸ dvd_mul_left _ _⟩ a ha (hy ▸ dvd_mul_right _ _))
  -- no normal subgroups of prime power order
  have hrad : solvableRadical G = ⊥ := by
    by_contra hK
    obtain ⟨r, N, hr, hN, hN1, -, hp, -⟩ := exists_normal_pGroup_le (solvableRadical G)
      (solvableRadicalSpec G).2.1 hK
    haveI := Fact.mk hr
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 hp
    have hk0 : k ≠ 0 := by rintro rfl; exact hN1 (Subgroup.card_eq_one.1 (by simpa using hk))
    have key := (iv_12 d.Group G hNS hG r k N hr hN hk).2
    have hdvd : r ^ k ∣ 2 ^ 6 * 3 ^ 2 * 5 * 7 := by
      rw [show 2 ^ 6 * 3 ^ 2 * 5 * 7 = Nat.card G by rw [hcG]; norm_num, ← hk]; exact card_subgroup_dvd_card N
    have r5 : rPart 5 (Nat.card d.Group) = 5 := by rw [hcard]; decide +kernel
    have r7 : rPart 7 (Nat.card d.Group) = 7 := by rw [hcard]; decide +kernel
    have h5 : r ≠ 5 → r ^ k % 5 = 1 := fun h ↦ by
      have := key 5 (by norm_num) (Ne.symm h) (na r 5 hr (by norm_num) h (by simp))
      rw [r5] at this; exact this
    have h7 : r ≠ 7 → r ^ k % 7 = 1 := fun h ↦ by
      have := key 7 (by norm_num) (Ne.symm h) (na r 7 hr (by norm_num) h (by simp))
      rw [r7] at this; exact this
    have hk6 : k ≤ 6 := by
      by_contra h
      have h1 : r ^ 7 ∣ 2 ^ 6 * 3 ^ 2 * 5 * 7 := (pow_dvd_pow r (by omega)).trans hdvd
      have h2 := Nat.le_of_dvd (by norm_num) h1
      have h3 : r < 5 := by
        by_contra h3
        have := Nat.pow_le_pow_left (not_lt.1 h3) 7
        norm_num at h2 this; omega
      have := hr.two_le
      interval_cases r <;> revert h1 <;> decide
    have hr7 : r ∣ 2 ^ 6 * 3 ^ 2 * 5 * 7 := (dvd_pow_self r hk0).trans hdvd
    have hrle : r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 := by
      rcases hr.dvd_mul.1 hr7 with h1 | h1
      · rcases hr.dvd_mul.1 h1 with h1 | h1
        · rcases hr.dvd_mul.1 h1 with h1 | h1
          · exact .inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow h1))
          · exact .inr (.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).1 (hr.dvd_of_dvd_pow h1)))
        · exact .inr (.inr (.inl ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).1 h1)))
      · exact .inr (.inr (.inr ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).1 h1)))
    rcases hrle with rfl | rfl | rfl | rfl
    · have a5 := h5 (by norm_num); have a7 := h7 (by norm_num)
      interval_cases k <;> omega
    · have a5 := h5 (by norm_num); have a7 := h7 (by norm_num)
      interval_cases k <;> first | omega | (revert hdvd; decide)
    · have a7 := h7 (by norm_num)
      interval_cases k <;> first | omega | (revert hdvd; decide)
    · have a5 := h5 (by norm_num)
      interval_cases k <;> first | omega | (revert hdvd; decide)
  -- the odd primes
  have hodd : PiIsolated d.Group ({3, 5, 7} : Set ℕ) := by
    rintro y ⟨t, hts, ht, hty⟩ r hr hry
    have h1 : t ∈ ({2, 3, 5, 7} : Set ℕ) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hts ⊢; exact .inr hts
    have h2 : r = t := hiso t h1 y ⟨t, rfl, ht, hty⟩ r hr hry
    rw [h2]; exact hts
  obtain ⟨T, hTn, hTs, hi⟩ := TD.t1_simpleNormal hT hGK G ({3, 5, 7} : Set ℕ)
    (by rw [hcG]; decide) (by simp) ⟨3, by simp, Nat.prime_three, by rw [hcG]; decide⟩
    ((TD.t1_4_isolated d.Group G hG _ hodd).1) hrad
  obtain ⟨-, k2⟩ := TD.t1_4_index d.Group G hG T hTn
  -- all elements of order 5 and 7 are of order prime to the index
  have hcop : ∀ y : d.Group, (orderOf y = 5 ∨ orderOf y = 7) → (orderOf y).Coprime T.index := by
    intro y hy
    refine Nat.coprime_of_dvd fun r hr h1 h2 ↦ hi r hr h2 ?_
    rcases hy with hy | hy <;> rw [hy] at h1
    · rw [(Nat.prime_dvd_prime_iff_eq hr (by norm_num)).1 h1]; simp
    · rw [(Nat.prime_dvd_prime_iff_eq hr (by norm_num)).1 h1]; simp
  have hcount : 8064 + 5760 ≤ Nat.card {y : d.Group // (orderOf y).Coprime T.index} := by
    rw [← n5, ← n7, ← Nat.card_sum]
    refine Nat.card_le_card_of_injective (Sum.elim (fun y ↦ ⟨y.1, hcop y.1 (.inl y.2)⟩)
      (fun y ↦ ⟨y.1, hcop y.1 (.inr y.2)⟩)) ?_
    rintro (⟨a, ha⟩ | ⟨a, ha⟩) (⟨b, hb⟩ | ⟨b, hb⟩) h <;>
      have h1 : a = b := congrArg Subtype.val h
    · subst h1; rfl
    · subst h1; omega
    · subst h1; omega
    · subst h1; rfl
  rw [hcard] at k2
  have hi1 : T.index = 1 := by
    have h1 : T.index ≠ 0 := Subgroup.index_ne_zero_of_finite
    by_contra h2
    have h3 := Nat.mul_le_mul hcount (show 2 ≤ T.index by omega)
    omega
  have hTtop := Subgroup.index_eq_one.1 hi1
  subst hTtop
  exact isSimpleGroup_congr Subgroup.topEquiv.symm hTs.2.1

end Kourovka.Blueprint.TB4
