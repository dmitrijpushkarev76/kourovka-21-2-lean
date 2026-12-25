import KourovkaLean.TrackA.AltEnd
import KourovkaLean.TrackB.General
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.NumberTheory.Bertrand
import Mathlib.LinearAlgebra.Matrix.CharP

/-!
# Vol. II, Part II, 5.1: the eigenvalue count, the conjugacy of powers, and the numbers
-/

namespace Kourovka.Blueprint

open Allowed Subgroup TauCeti Equiv.Perm Polynomial

/-- A matrix `A ≠ 1` with `A^p = 1` in characteristic `s ≠ p` that is conjugate to all its powers
`A^(i²)` has at least `(p-1)/2` eigenvalues. -/
theorem half_le_of_conj {k p s : ℕ} [Fact s.Prime] (hp : p.Prime) (hsp : s ≠ p)
    (A : GL (Fin k) (ZMod s)) (hA : A ^ p = 1) (hA1 : A ≠ 1)
    (h : ∀ i : ℕ, i.Coprime p → ∃ g : GL (Fin k) (ZMod s), g * A * g⁻¹ = A ^ (i * i)) :
    (p - 1) / 2 ≤ k := by
  classical
  let F := AlgebraicClosure (ZMod s)
  haveI : CharP F s := charP_of_injective_algebraMap (algebraMap (ZMod s) F).injective s
  let j : GL (Fin k) (ZMod s) →* GL (Fin k) F := Matrix.GeneralLinearGroup.map (algebraMap _ F)
  have hj : Function.Injective j := by
    intro a b hab
    apply Units.ext
    exact Matrix.map_injective (algebraMap (ZMod s) F).injective (congrArg Units.val hab)
  set B := j A with hB
  have hB1 : B ≠ 1 := fun h1 ↦ hA1 (hj (by rw [← hB, h1, map_one]))
  have hBp : B ^ p = 1 := by rw [hB, ← map_pow, hA, map_one]
  let M : Matrix (Fin k) (Fin k) F := B
  have hMp : M ^ p = 1 := by
    have := congrArg Units.val hBp
    simpa using this
  haveI : Nonempty (Fin k) := by
    by_contra hk
    rw [not_nonempty_iff] at hk
    exact hB1 (Units.ext (Matrix.ext fun i ↦ isEmptyElim i))
  have hroot : ∀ l ∈ spectrum F M, l ^ p = 1 := by
    intro l hl
    have h1 := spectrum.pow_mem_pow M p hl
    rw [hMp, spectrum.one_eq] at h1
    exact h1
  -- an eigenvalue `≠ 1`
  obtain ⟨l, hl, hl1⟩ : ∃ l ∈ spectrum F M, l ≠ 1 := by
    by_contra hne
    push_neg at hne
    have hr : M.charpoly.roots = Multiset.replicate (Multiset.card M.charpoly.roots) 1 := by
      refine Multiset.eq_replicate.2 ⟨rfl, fun b hb ↦ hne b ?_⟩
      exact Matrix.mem_spectrum_iff_isRoot_charpoly.2 (isRoot_of_mem_roots hb)
    have h1 := (IsAlgClosed.splits M.charpoly).eq_prod_roots_of_monic (Matrix.charpoly_monic M)
    rw [hr, Multiset.map_replicate, Multiset.prod_replicate] at h1
    set t := Multiset.card M.charpoly.roots
    have h2 := Matrix.aeval_self_charpoly M
    rw [h1, map_pow, map_sub, aeval_X, aeval_C, map_one] at h2
    have h3 : (M - 1) ^ s ^ t = 0 := by
      have : t ≤ s ^ t := (Nat.lt_pow_self (Fact.out : s.Prime).one_lt).le
      rw [← Nat.sub_add_cancel this, pow_add, h2, mul_zero]
    rw [sub_pow_char_pow_of_commute s t (Commute.one_right M), one_pow, sub_eq_zero] at h3
    have h4 : B ^ s ^ t = 1 := Units.ext (by simpa using h3)
    have h5 : orderOf B ∣ Nat.gcd (s ^ t) p :=
      Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h4) (orderOf_dvd_of_pow_eq_one hBp)
    have h6 : (s ^ t).Coprime p := Nat.Coprime.pow_left t
      ((Nat.coprime_primes Fact.out hp).2 hsp)
    rw [h6.gcd_eq_one] at h5
    exact hB1 (orderOf_eq_one_iff.1 (Nat.dvd_one.1 h5))
  haveI : Fact p.Prime := ⟨hp⟩
  have hlo : orderOf l = p := orderOf_eq_prime (hroot l hl) hl1
  -- the eigenvalues `l^(i²)`
  have hmem : ∀ i : ℕ, i.Coprime p → l ^ (i * i) ∈ spectrum F M := by
    intro i hi
    obtain ⟨g, hg⟩ := h i hi
    have h1 : j g * B * (j g)⁻¹ = B ^ (i * i) := by
      rw [hB, ← map_mul, ← map_inv, ← map_mul, hg, map_pow]
    have h2 : (j g : Matrix (Fin k) (Fin k) F) * M * ((j g)⁻¹ : GL (Fin k) F) = M ^ (i * i) := by
      have := congrArg Units.val h1
      simpa using this
    have h3 := spectrum.pow_mem_pow M (i * i) hl
    rw [← h2, spectrum.units_conjugate] at h3
    exact h3
  have hsub : (Finset.Icc 1 ((p - 1) / 2)).image (fun i ↦ l ^ (i * i)) ⊆ M.charpoly.roots.toFinset := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
    rw [Finset.mem_Icc] at hi
    rw [Multiset.mem_toFinset, mem_roots (Matrix.charpoly_monic M).ne_zero,
      ← Matrix.mem_spectrum_iff_isRoot_charpoly]
    refine hmem i ((Nat.Prime.coprime_iff_not_dvd hp).2 fun hd ↦ ?_).symm
    have := Nat.le_of_dvd (by omega) hd
    omega
  have hinj : Set.InjOn (fun i ↦ l ^ (i * i)) (Finset.Icc 1 ((p - 1) / 2) : Set ℕ) := by
    have key : ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ (p - 1) / 2 → l ^ (a * a) = l ^ (b * b) → a = b := by
      intro a b h1 h2 h3 h4
      have hl0 : l ≠ 0 := by
        rintro rfl
        rw [orderOf_zero] at hlo
        exact hp.ne_zero hlo.symm
      rw [← Nat.add_sub_cancel' (Nat.mul_le_mul h2 h2), pow_add] at h4
      have h4 := orderOf_dvd_of_pow_eq_one (left_eq_mul₀ (pow_ne_zero _ hl0) |>.1 h4)
      rw [hlo] at h4
      rw [Nat.mul_self_sub_mul_self_eq, hp.dvd_mul] at h4
      by_contra hne
      rcases h4 with h4 | h4
      · have := Nat.le_of_dvd (by omega) h4; omega
      · have := Nat.le_of_dvd (by omega) h4; omega
    intro a ha b hb hab
    rw [Finset.coe_Icc, Set.mem_Icc] at ha hb
    rcases le_total a b with h1 | h1
    · exact key a b ha.1 h1 hb.2 hab
    · exact (key b a hb.1 h1 ha.2 hab.symm).symm
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Nat.card_Icc] at h1
  have h2 := (Multiset.toFinset_card_le M.charpoly.roots).trans (card_roots' _)
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at h2
  omega

/-- In `S_m`, `m < 2p`, an element of order `p` is conjugate to its powers `x^(i²)` by an even
permutation. -/
theorem exists_even_conj {m p i : ℕ} (hp : p.Prime) (hm : m < 2 * p) (σ : Equiv.Perm (Fin m))
    (hσ : orderOf σ = p) (hi : i.Coprime p) :
    ∃ τ ∈ alternatingGroup (Fin m), τ * σ * τ⁻¹ = σ ^ (i * i) := by
  have h1 : orderOf (σ ^ i) = p := by
    rw [Nat.Coprime.orderOf_pow (by rw [hσ]; exact hi.symm), hσ]
  have h2 : IsConj σ (σ ^ i) := isConj_iff_cycleType_eq.2 (by
    rw [(orderOf_eq_iff_cycleType hp hm _).1 hσ, (orderOf_eq_iff_cycleType hp hm _).1 h1])
  obtain ⟨τ, hτ⟩ := isConj_iff.1 h2
  refine ⟨τ * τ, ?_, ?_⟩
  · rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_mul]
    exact Int.units_mul_self _
  · calc τ * τ * σ * (τ * τ)⁻¹ = τ * (τ * σ * τ⁻¹) * τ⁻¹ := by group
      _ = τ * σ ^ i * τ⁻¹ := by rw [hτ]
      _ = (τ * σ * τ⁻¹) ^ i := conj_pow.symm
      _ = σ ^ (i * i) := by rw [hτ, pow_mul]

/-- Conjugacy of `x` and a power of `x` lifts from an image of `G` in which `x` keeps its order. -/
theorem lift_conj {G Q : Type*} [Group G] [Finite G] [Group Q] (φ : G →* Q) {p j : ℕ}
    [hp : Fact p.Prime] (hsq : ¬ p ^ 2 ∣ Nat.card G) {x g : G} (hx : orderOf x = p)
    (hφ : orderOf (φ x) = p) (h : φ (g * x * g⁻¹) = φ x ^ j) : ∃ g', g' * x * g'⁻¹ = x ^ j := by
  let L : Subgroup G := (zpowers (φ x)).comap φ
  have hxL : x ∈ L := mem_comap.2 (mem_zpowers _)
  have hyL : g * x * g⁻¹ ∈ L := mem_comap.2 (h ▸ pow_mem (mem_zpowers _) j)
  have hy : orderOf (g * x * g⁻¹) = p := by
    rw [← hx]; exact (MulAut.conj g).orderOf_eq x
  have hdL : p ∣ Nat.card L := by
    rw [← hx, ← Subgroup.orderOf_mk x hxL]; exact orderOf_dvd_natCard _
  have hv : p ^ (Nat.card L).factorization p = p := by
    have h1 : (Nat.card L).factorization p = 1 := by
      refine le_antisymm ?_ ((hp.out.dvd_iff_one_le_factorization Nat.card_pos.ne').1 hdL)
      by_contra h2
      exact hsq (((hp.out.pow_dvd_iff_le_factorization Nat.card_pos.ne').2 (by omega)).trans
        (card_subgroup_dvd_card L))
    rw [h1, pow_one]
  let P : Sylow p L := Sylow.ofCard (zpowers ⟨x, hxL⟩) (by
    rw [Nat.card_zpowers, Subgroup.orderOf_mk, hx, hv])
  let R : Sylow p L := Sylow.ofCard (zpowers ⟨g * x * g⁻¹, hyL⟩) (by
    rw [Nat.card_zpowers, Subgroup.orderOf_mk, hy, hv])
  obtain ⟨l, hl⟩ := MulAction.exists_smul_eq L R P
  have h1 : l * ⟨g * x * g⁻¹, hyL⟩ * l⁻¹ ∈ (P : Subgroup L) := by
    rw [← hl, Sylow.coe_subgroup_smul]
    exact Subgroup.smul_mem_pointwise_smul (⟨g * x * g⁻¹, hyL⟩ : L) (MulAut.conj l) _
      (mem_zpowers (⟨g * x * g⁻¹, hyL⟩ : L))
  obtain ⟨i, hi⟩ := mem_zpowers_iff.1 (show _ ∈ zpowers (⟨x, hxL⟩ : L) from h1)
  have h2 : x ^ i = l * (g * x * g⁻¹) * (l : G)⁻¹ := by simpa using congrArg Subtype.val hi
  have h3 : φ l * φ x ^ j * (φ l)⁻¹ = φ x ^ j := by
    obtain ⟨c, hc⟩ := mem_zpowers_iff.1 (mem_comap.1 l.2)
    rw [← hc]; group
  have h4 : φ x ^ i = φ x ^ (j : ℤ) := by
    rw [← map_zpow, h2, map_mul, map_mul, h, map_inv, h3, zpow_natCast]
  rw [zpow_eq_zpow_iff_modEq, hφ, ← hx, ← zpow_eq_zpow_iff_modEq, zpow_natCast] at h4
  refine ⟨l * g, ?_⟩
  rw [← h4, h2]; group

/-- The numbers for `n ≤ 29`, as a computation. -/
def smallCheck : Bool :=
  (List.range 30).all fun n ↦ (List.range (n + 1)).all fun p ↦ (List.range (n + 1)).all fun s ↦
    decide (n < 13) || !decide p.Prime || !decide s.Prime ||
      (List.range (n + 1)).any (fun r ↦ decide (p < r) && decide r.Prime) ||
      !decide (s ^ ((p - 1) / 2) * p.factorial ∣ n.factorial)

theorem five_one_small (n : ℕ) (h30 : n < 30) (h13 : 13 ≤ n) (p : ℕ) (hpn : p ≤ n) (hp : p.Prime)
    (hmax : ∀ r ≤ n, r.Prime → r ≤ p) (s : ℕ) (hsn : s ≤ n) (hs : s.Prime) :
    ¬ s ^ ((p - 1) / 2) * p.factorial ∣ n.factorial := by
  have h : smallCheck = true := by decide +kernel
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h n (List.mem_range.2 h30)) p
    (List.mem_range.2 (by omega))) s (List.mem_range.2 (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
    List.any_eq_true, Bool.and_eq_true, List.mem_range] at h1
  rcases h1 with (((h1 | h1) | h1) | ⟨r, h1, h2, h3⟩) | h1
  · omega
  · exact absurd hp h1
  · exact absurd hs h1
  · have := hmax r (by omega) h3; omega
  · exact h1

/-- `s^k p! ∣ n!`, `p` the largest prime `≤ n`, gives `k < (p-1)/2`. -/
theorem five_one_num (hN : Ext_Nagura) {n p s k : ℕ} (hn : 13 ≤ n) (hp : p.Prime) (hpn : p ≤ n)
    (hmax : ∀ r : ℕ, r.Prime → r ≤ n → r ≤ p) (hs : s.Prime)
    (h : s ^ k * p.factorial ∣ n.factorial) : k < (p - 1) / 2 := by
  have h11 : 11 ≤ p := hmax 11 (by norm_num) (by omega)
  by_contra hk
  have hsn : s ≤ n := by
    refine hs.dvd_factorial.1 (Dvd.dvd.trans ?_ h)
    exact (dvd_pow_self s (by omega)).mul_right _
  rcases Nat.lt_or_ge n 30 with hn30 | hn30
  · refine five_one_small n hn30 hn p hpn hp (fun r h1 h2 ↦ hmax r h2 h1) s hsn hs ?_
    exact (Nat.mul_dvd_mul_right (pow_dvd_pow s (by omega)) _).trans h
  · -- Nagura
    have h56 : 5 * n < 6 * p := by
      obtain ⟨r, hr, h1, h2⟩ := hN (5 * n / 6) (by
        have : (30 : ℝ) ≤ n := by exact_mod_cast hn30
        linarith)
      have h3 : r ≤ n := by
        have : (r : ℝ) < n := by linarith
        exact_mod_cast this.le
      have h4 : (r : ℝ) ≤ p := by exact_mod_cast hmax r hr h3
      have : (5 * n : ℝ) < 6 * p := by linarith
      exact_mod_cast this
    haveI : Fact s.Prime := ⟨hs⟩
    have a1 : k + multiplicity s p.factorial ≤ multiplicity s n.factorial := by
      have h1 : s ^ (k + multiplicity s p.factorial) ∣ n.factorial := by
        rw [pow_add]
        exact (Nat.mul_dvd_mul_left _ (pow_multiplicity_dvd s p.factorial)).trans h
      exact (multiplicity_dvd_iff_le n.factorial_ne_zero).1 h1
    have a2 := hs.sub_one_mul_multiplicity_factorial (n := n)
    have a3 := hs.sub_one_mul_multiplicity_factorial (n := p)
    have a4 := Nat.digit_sum_le s p
    have a5 : (s.digits p).sum ≤ (Nat.log 2 n + 1) * (s - 1) := by
      have b1 : (s.digits p).sum ≤ (s.digits p).length * (s - 1) := by
        have := List.sum_le_card_nsmul (s.digits p) (s - 1) fun x hx ↦ by
          have := Nat.digits_lt_base hs.one_lt hx; omega
        simpa using this
      refine b1.trans (Nat.mul_le_mul_right _ ?_)
      rw [Nat.digits_length_le_iff hs.one_lt]
      calc p ≤ n := hpn
        _ < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
        _ ≤ s ^ (Nat.log 2 n + 1) := Nat.pow_le_pow_left hs.two_le _
    have a6 : (s - 1) * k ≤ (s - 1) * (n - p + Nat.log 2 n + 1) := by
      have b2 := Nat.mul_le_mul_left (s - 1) a1
      rw [mul_add, a2, a3] at b2
      have b3 : 1 * (n - p) ≤ (s - 1) * (n - p) :=
        Nat.mul_le_mul_right _ (by have := hs.two_le; omega)
      have b4 : (s - 1) * (n - p + Nat.log 2 n + 1) =
          (s - 1) * (n - p) + (Nat.log 2 n + 1) * (s - 1) := by ring
      omega
    have a7 := Nat.le_of_mul_le_mul_left a6 (by have := hs.two_le; omega)
    -- `4 (log₂ n + 2) ≤ n`
    have a8 : 4 * Nat.log 2 n + 8 ≤ n := by
      rcases Nat.lt_or_ge n 32 with h1 | h1
      · have : Nat.log 2 n < 5 := Nat.log_lt_of_lt_pow (by omega) h1
        omega
      · have h2 : 5 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) h1
        have h3 := Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
        have h4 : ∀ t : ℕ, 5 ≤ t → 4 * t + 8 ≤ 2 ^ t := by
          intro t ht
          induction t, ht using Nat.le_induction with
          | base => norm_num
          | succ t _ ih => rw [pow_succ]; omega
        exact (h4 _ h2).trans h3
    omega

end Kourovka.Blueprint
