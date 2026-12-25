import KourovkaLean.TrackB.CentA
import KourovkaLean.TrackB.LinkB
import KourovkaLean.TrackB.LinkD
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.LinearAlgebra.Matrix.CharP

/-!
# Vol. II, Part III: unipotent elements, `|S|_2 > 4E²`
-/

namespace Kourovka.Blueprint

open Allowed Subgroup TauCeti Matrix

theorem matrix_nilpotent {F : Type*} [Field F] {N : ℕ} {M : Matrix (Fin N) (Fin N) F}
    (h : IsNilpotent M) : M ^ N = 0 := by
  have h1 := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h
  have h2 : M.charpoly = Polynomial.X ^ N := by
    have := h1.eq_zero
    rw [Fintype.card_fin] at this
    exact sub_eq_zero.1 this
  have h3 := Matrix.aeval_self_charpoly M
  rwa [h2, map_pow, Polynomial.aeval_X] at h3

theorem orderOf_two_elt {G : Type} [Group G] {g : G} (hg : IsPiElt {2} g) :
    ∃ k, orderOf g = 2 ^ k := by
  have h0 : orderOf g ≠ 0 := by
    intro h
    have := hg 3 Nat.prime_three (by rw [h]; exact dvd_zero _)
    simp at this
  exact ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd h0 fun {r} hr hd ↦ by simpa using hg r hr hd⟩

theorem pow_clog_matrix {F : Type*} [Field F] [CharP F 2] {N : ℕ} (hN : 1 ≤ N)
    {M : Matrix (Fin N) (Fin N) F} {k : ℕ} (h : M ^ 2 ^ k = 1) : M ^ 2 ^ Nat.clog 2 N = 1 := by
  haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  haveI := Fact.mk Nat.prime_two
  have h1 : ∀ j, (M - 1) ^ 2 ^ j = M ^ 2 ^ j - 1 := fun j ↦ by
    rw [sub_pow_char_pow_of_commute (p := 2) (h := Commute.one_right M), one_pow]
  have h2 : IsNilpotent (M - 1) := ⟨2 ^ k, by rw [h1, h, sub_self]⟩
  have h3 : (M - 1) ^ 2 ^ Nat.clog 2 N = 0 :=
    pow_eq_zero_of_le (Nat.le_pow_clog one_lt_two N) (matrix_nilpotent h2)
  rw [h1] at h3
  exact sub_eq_zero.1 h3

theorem iii_unipotent : III_unipotent := by
  refine ⟨fun N F _ _ g hN hg ↦ ?_, fun N hN ↦ ?_⟩
  · obtain ⟨k, hk⟩ := orderOf_two_elt hg
    refine orderOf_dvd_of_pow_eq_one (Units.ext ?_)
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    refine pow_clog_matrix hN (k := k) ?_
    rw [← Units.val_pow_eq_pow_val, ← hk, pow_orderOf_eq_one, Units.val_one]
  · have h1 := Nat.pow_pred_clog_lt_self 2 (x := N) (by omega)
    have h2 := Nat.clog_pos one_lt_two hN
    obtain ⟨c, hc⟩ : ∃ c, Nat.clog 2 N = c + 1 := ⟨Nat.clog 2 N - 1, by omega⟩
    rw [hc] at h1 ⊢
    simp only [Nat.pred_succ, Nat.add_sub_cancel] at h1
    rw [pow_succ]; omega

/-- A 2-element of a quotient lifts to a 2-element. -/
theorem lift_two {H Q : Type*} [Group H] [Finite H] [Group Q] (f : H →* Q)
    (hf : Function.Surjective f) {x : Q} {k : ℕ} (hx : x ^ 2 ^ k = 1) :
    ∃ y j, f y = x ∧ y ^ 2 ^ j = 1 := by
  obtain ⟨g, hg⟩ := hf x
  obtain ⟨j, t, ht, hj⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos g).ne'
  have hco : Nat.Coprime (2 ^ k) t := Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 ht)
  obtain ⟨c, h1, h2⟩ := Nat.chineseRemainder hco 1 0
  obtain ⟨s, rfl⟩ := Nat.modEq_zero_iff_dvd.1 h2
  refine ⟨g ^ (t * s), j, ?_, ?_⟩
  · rw [map_pow, hg]
    conv_rhs => rw [← pow_one x]
    exact pow_eq_pow_iff_modEq.2 (h1.of_dvd (orderOf_dvd_of_pow_eq_one hx))
  · rw [← pow_mul, show t * s * 2 ^ j = 2 ^ j * t * s by ring, ← hj, pow_mul, pow_orderOf_eq_one,
      one_pow]

/-- The bound for `4E²` from a bound for 2-elements by the degree `N`. -/
theorem four_exponent {G : Type} [Group G] [Finite G] {N M : ℕ} (hN : 2 ≤ N)
    (h : ∀ (g : G) (k : ℕ), g ^ 2 ^ k = 1 → g ^ 2 ^ Nat.clog 2 N = 1)
    (hG : rPart 2 (Nat.card G) = 2 ^ M) (hM : 16 * (N - 1) ^ 2 < 2 ^ M) (P : Sylow 2 G) :
    4 * Monoid.exponent P ^ 2 < Nat.card P := by
  haveI := Fact.mk Nat.prime_two
  have h1 : Monoid.exponent P ∣ 2 ^ Nat.clog 2 N := by
    refine Monoid.exponent_dvd_of_forall_pow_eq_one fun g ↦ Subtype.ext ?_
    obtain ⟨k, hk⟩ := P.isPGroup' g
    exact h g k (congrArg Subtype.val hk)
  have h2 := (Nat.le_of_dvd (by positivity) h1).trans (iii_unipotent.2 N hN)
  rw [P.card_eq_multiplicity]
  change _ < rPart 2 (Nat.card G)
  rw [hG]
  refine lt_of_le_of_lt ?_ hM
  calc 4 * Monoid.exponent P ^ 2 ≤ 4 * (2 * (N - 1)) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 2)
    _ = _ := by ring

theorem sq_lt_two_pow (n : ℕ) : n ^ 2 < 2 ^ (n + 2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rcases Nat.lt_or_ge n 3 with h | h
    · interval_cases n <;> norm_num
    · rw [show n + 1 + 2 = n + 2 + 1 by ring, pow_succ 2]; nlinarith

theorem iii_twoExponent : III_twoExponent := by
  intro hO d hd P
  haveI := finite_lie hO d
  have hr := rPart_two hd
  rw [← hO d] at hr
  have hpow : ∀ {N M : ℕ}, N + 6 ≤ M → 16 * N ^ 2 < 2 ^ M := by
    intro N M h
    have h1 := sq_lt_two_pow N
    have h2 : 2 ^ (N + 6) ≤ 2 ^ M := Nat.pow_le_pow_right two_pos h
    have h3 : 2 ^ (N + 6) = 16 * 2 ^ (N + 2) := by ring
    omega
  have hchar : ∀ (F : Type) [Field F] [Finite F] (q : PrimePower), q.p = 2 → Nat.card F = q.card →
      CharP F 2 := fun F _ _ q hq hF ↦ charP_of_card (k := q.exponent) Nat.prime_two (by
        rw [hF, card_eq_two_pow hq])
  have hSL : ∀ (F : Type) [Field F] [Finite F] [CharP F 2] (N : ℕ) (H G : Type) [Group H] [Group G]
      (j : H →* SpecialLinearGroup (Fin N) F) (_ : Function.Injective j) (e : G ≃* H ⧸ center H)
      (_ : 1 ≤ N) (g : G) (k : ℕ), g ^ 2 ^ k = 1 → g ^ 2 ^ Nat.clog 2 N = 1 := by
    intro F _ _ _ N H G _ _ j hj e hN g k hg
    haveI : Finite H := Finite.of_injective j hj
    obtain ⟨y, i, h1, h2⟩ := lift_two (QuotientGroup.mk' (center H)) (QuotientGroup.mk'_surjective _)
      (x := e g) (k := k) (by rw [← map_pow, hg, map_one])
    have hval : ∀ m, y ^ m = 1 ↔ (j y : Matrix (Fin N) (Fin N) F) ^ m = 1 := by
      intro m
      have e1 : ((j y ^ m : SpecialLinearGroup (Fin N) F) : Matrix (Fin N) (Fin N) F) =
          (j y : Matrix (Fin N) (Fin N) F) ^ m := Matrix.SpecialLinearGroup.coe_pow (j y) m
      rw [← hj.eq_iff, map_pow, map_one, ← e1]
      exact Subtype.ext_iff
    have h3 := (hval _).2 (pow_clog_matrix hN ((hval _).1 h2))
    refine e.injective ?_
    rw [map_pow, ← h1, ← map_pow, h3, map_one, map_one]
  obtain ⟨hv, hc⟩ := inA_valid hd
  have hs : ∀ n : ℕ, n * (n + 1) / 2 * 2 = n * (n + 1) := fun n ↦
    Nat.div_mul_cancel (Nat.even_mul_succ_self n).two_dvd
  have hSp : ∀ n q, d.val = .B n q → q.p = 2 → 1 ≤ n → ∀ (g : d.Group) (k : ℕ), g ^ 2 ^ k = 1 →
      g ^ 2 ^ Nat.clog 2 (n + n) = 1 := by
    intro n q hdq hq hn g k hg
    obtain ⟨F, _, _, hF, j, hj⟩ := iii_Link_B d n q hdq hq
    haveI := hchar F q hq hF
    let r := Matrix.reindexAlgEquiv F F (finSumFinEquiv (m := n) (n := n))
    have hval : ∀ m, g ^ m = 1 ↔ r (j g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) ^ m = 1 := by
      intro m
      rw [← hj.eq_iff, map_pow, map_one, ← map_pow r, map_eq_one_iff r r.injective]
      exact Subtype.ext_iff
    exact (hval _).2 (pow_clog_matrix (by omega) ((hval _).1 hg))
  have hOr : ∀ n q, (d.val = .D n q ∨ d.val = .twistedD n q) → q.p = 2 → 1 ≤ n → ∀ (g : d.Group)
      (k : ℕ), g ^ 2 ^ k = 1 → g ^ 2 ^ Nat.clog 2 (2 * n) = 1 := by
    intro n q hdq hq hn g k hg
    obtain ⟨F, _, _, f, hF, -, -, j, hj, -⟩ := iii_Link_D d n q hdq hq
    haveI := hchar F q hq hF
    let r := LinearMap.toMatrixAlgEquiv' (R := F) (n := Fin (2 * n))
    have hval : ∀ m, g ^ m = 1 ↔ r (j g).toLinearMap ^ m = 1 := by
      intro m
      rw [← hj.eq_iff, map_pow, map_one, ← map_pow r, map_eq_one_iff r r.injective]
      constructor
      · intro h
        have := congrArg (fun y : (Fin (2 * n) → F) ≃ₗ[F] (Fin (2 * n) → F) ↦ y.toLinearMap) h
        refine LinearMap.ext fun v ↦ ?_
        have h2 := LinearMap.congr_fun this v
        rw [Module.End.pow_apply]
        rw [LinearEquiv.coe_coe, LinearEquiv.pow_apply] at h2
        exact h2
      · intro h
        refine LinearEquiv.ext fun v ↦ ?_
        have h2 := LinearMap.congr_fun h v
        rw [Module.End.pow_apply] at h2
        rw [LinearEquiv.pow_apply]
        exact h2
    exact (hval _).2 (pow_clog_matrix (by omega) ((hval _).1 hg))
  cases hdv : d.val with
  | A n q =>
    rw [hdv] at hr hd hc
    have hf := q.exponent_pos
    simp only [LieTypeIndex.characteristic_A] at hc
    simp only [LieTypeIndex.fieldExponent_A, lieN] at hr
    have h2 : 3 ≤ n ∧ (n = 3 → 2 ≤ q.exponent) := by
      have h4 := card_eq_two_pow hc
      have h5 : q.exponent = 1 → q.card = 2 := fun h ↦ by rw [h4, h, pow_one]
      simp only [InA, InA', InB, or_false, false_or] at hd
      omega
    obtain ⟨F, _, _, hF, ⟨e⟩⟩ := iii_Link_A d n q hdv
    haveI := hchar F q hc hF
    refine four_exponent (N := n + 1) (by omega) (hSL F (n + 1) _ _ (MonoidHom.id _)
      Function.injective_id e (by omega)) hr ?_ P
    rw [Nat.add_sub_cancel]
    have := hs n
    rcases Nat.lt_or_ge 3 n with h3 | h3
    · refine hpow ?_
      have h5 : 5 * n ≤ n * (n + 1) := by rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
      exact (by omega : n + 6 ≤ 1 * (n * (n + 1) / 2)).trans (Nat.mul_le_mul_right _ hf)
    · obtain rfl : n = 3 := by omega
      exact hpow (by have := h2.2 rfl; norm_num; omega)
  | twistedA n q =>
    rw [hdv] at hr hd hc
    have hf := q.exponent_pos
    simp only [LieTypeIndex.characteristic_twistedA] at hc
    simp only [LieTypeIndex.fieldExponent_twistedA, lieN] at hr
    have h2 : 3 ≤ n ∧ (n = 3 → 2 ≤ q.exponent) := by
      have h4 := card_eq_two_pow hc
      have h5 : q.exponent = 1 → q.card = 2 := fun h ↦ by rw [h4, h, pow_one]
      simp only [InA, InA', InB, or_false, false_or] at hd
      omega
    obtain ⟨F, _, _, J, H, hF, -, -, ⟨e⟩⟩ := iii_Link_twistedA d n q hdv
    haveI : CharP F 2 := charP_of_card (k := q.exponent * 2) Nat.prime_two (by
      rw [hF, card_eq_two_pow hc, pow_mul])
    refine four_exponent (N := n + 1) (by omega) (hSL F (n + 1) _ _ H.subtype
      H.subtype_injective e (by omega)) hr ?_ P
    rw [Nat.add_sub_cancel]
    have := hs n
    rcases Nat.lt_or_ge 3 n with h3 | h3
    · refine hpow ?_
      have h5 : 5 * n ≤ n * (n + 1) := by rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
      exact (by omega : n + 6 ≤ 1 * (n * (n + 1) / 2)).trans (Nat.mul_le_mul_right _ hf)
    · obtain rfl : n = 3 := by omega
      exact hpow (by have := h2.2 rfl; norm_num; omega)
  | B n q =>
    rw [hdv] at hr hd hc
    have hf := q.exponent_pos
    simp only [LieTypeIndex.characteristic_B] at hc
    simp only [LieTypeIndex.fieldExponent_B, lieN] at hr
    have h2 : 3 ≤ n := by
      simp only [InA, InA', InB, or_false, false_or] at hd
      omega
    refine four_exponent (N := n + n) (by omega) (hSp n q hdv hc (by omega)) hr ?_ P
    rcases Nat.lt_or_ge 3 n with h3 | h3
    · refine hpow ?_
      have h5 : 4 * n ≤ n ^ 2 := by nlinarith
      exact (by omega : n + n - 1 + 6 ≤ 1 * n ^ 2).trans (Nat.mul_le_mul_right _ hf)
    · obtain rfl : n = 3 := by omega
      refine lt_of_lt_of_le (by norm_num : 16 * (3 + 3 - 1) ^ 2 < 2 ^ 9)
        (Nat.pow_le_pow_right two_pos (by omega))
  | D n q =>
    rw [hdv] at hr hd hc
    have hf := q.exponent_pos
    simp only [LieTypeIndex.characteristic_D] at hc
    simp only [LieTypeIndex.fieldExponent_D, lieN] at hr
    have h2 : 4 ≤ n := by
      simp only [InA, InA', InB, or_false, false_or] at hd
      omega
    refine four_exponent (N := 2 * n) (by omega) (hOr n q (.inl hdv) hc (by omega)) hr ?_ P
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    rcases Nat.lt_or_ge 4 (k + 1) with h3 | h3
    · exact hpow (by have : 5 * k ≤ (k + 1) * k := by nlinarith
                     have : 2 * (k + 1) + 5 ≤ (k + 1) * k := by omega
                     have := Nat.mul_le_mul hf this
                     omega)
    · obtain rfl : k = 3 := by omega
      refine lt_of_lt_of_le (by norm_num : 16 * (2 * (3 + 1) - 1) ^ 2 < 2 ^ 12)
        (Nat.pow_le_pow_right two_pos (by omega))
  | twistedD n q =>
    rw [hdv] at hr hd hc
    have hf := q.exponent_pos
    simp only [LieTypeIndex.characteristic_twistedD] at hc
    simp only [LieTypeIndex.fieldExponent_twistedD, lieN] at hr
    have h2 : 4 ≤ n := by
      simp only [InA, InA', InB, or_false, false_or] at hd
      omega
    refine four_exponent (N := 2 * n) (by omega) (hOr n q (.inr hdv) hc (by omega)) hr ?_ P
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    rcases Nat.lt_or_ge 4 (k + 1) with h3 | h3
    · exact hpow (by have : 5 * k ≤ (k + 1) * k := by nlinarith
                     have : 2 * (k + 1) + 5 ≤ (k + 1) * k := by omega
                     have := Nat.mul_le_mul hf this
                     omega)
    · obtain rfl : k = 3 := by omega
      refine lt_of_lt_of_le (by norm_num : 16 * (2 * (3 + 1) - 1) ^ 2 < 2 ^ 12)
        (Nat.pow_le_pow_right two_pos (by omega))
  | _ => rw [hdv] at hd; simp only [InA, InA', InB, or_self] at hd

end Kourovka.Blueprint
