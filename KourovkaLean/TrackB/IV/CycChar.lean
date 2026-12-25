import KourovkaLean.Blueprint.PartIV
import KourovkaLean.TrackA.TorusRank
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Characteristic polynomials of matrices with `A^K = q^K`
-/

namespace Kourovka.Blueprint.TB4

open Polynomial Matrix

/-- An irreducible factor of `χ_B` divides every polynomial that kills `B`. -/
theorem eig_dvd {r : ℕ} {B : Matrix (Fin r) (Fin r) ℚ} {h g : ℚ[X]} (hB : aeval B h = 0)
    (hg : Irreducible g) (hgm : g.Monic) (hd : g ∣ B.charpoly) : g ∣ h := by
  have hr : 0 < r := by
    rcases Nat.eq_zero_or_pos r with rfl | h
    · have h1 : B.charpoly = 1 := by
        rw [Matrix.charpoly]; exact Matrix.det_isEmpty
      exact absurd (isUnit_of_dvd_one (h1 ▸ hd)) hg.not_isUnit
    · exact h
  haveI : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ g (degree_pos_of_irreducible hg).ne'
  let C : Matrix (Fin r) (Fin r) ℂ := B.map (algebraMap ℚ ℂ)
  have h1 : (C.charpoly).IsRoot α := by
    rw [show C.charpoly = B.charpoly.map (algebraMap ℚ ℂ) from Matrix.charpoly_map _ _, IsRoot,
      eval_map]
    obtain ⟨c, hc⟩ := hd
    rw [hc, eval₂_mul]
    rw [show eval₂ (algebraMap ℚ ℂ) α g = 0 from hα, zero_mul]
  have h2 : α ∈ spectrum ℂ C := Matrix.mem_spectrum_iff_isRoot_charpoly.2 h1
  have h3 := spectrum.subset_polynomial_aeval C (h.map (algebraMap ℚ ℂ)) ⟨α, h2, rfl⟩
  have h4 : aeval C (h.map (algebraMap ℚ ℂ)) = 0 := by
    rw [aeval_map_algebraMap]
    have h5 := aeval_algHom_apply ((Algebra.ofId ℚ ℂ).mapMatrix (m := Fin r)) B h
    rw [hB, map_zero] at h5
    exact h5
  rw [h4, spectrum.zero_eq, Set.mem_singleton_iff] at h3
  change eval α _ = 0 at h3
  rw [eval_map] at h3
  rw [minpoly.eq_of_irreducible_of_monic hg hα hgm]
  exact minpoly.dvd ℚ α h3

/-- `f` is a product of cyclotomic polynomials, if every irreducible factor divides `X^K - 1`. -/
theorem prod_cyc {K : ℕ} (hK : 0 < K) : ∀ (n : ℕ) (f : ℚ[X]), f.Monic → f.natDegree = n →
    (∀ g : ℚ[X], Irreducible g → g.Monic → g ∣ f → g ∣ X ^ K - 1) →
      ∃ l : Multiset ℕ, (∀ i ∈ l, i ∣ K ∧ cyclotomic i ℚ ∣ f) ∧ (l.map Nat.totient).sum = n ∧
        f = (l.map fun i ↦ cyclotomic i ℚ).prod := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f hf hn hdiv
    by_cases hu : IsUnit f
    · have h1 : f = 1 := hf.eq_one_of_isUnit hu
      subst h1
      exact ⟨0, by simp, by simpa using hn, by simp⟩
    · obtain ⟨g, hgm, hg, hgf⟩ := exists_monic_irreducible_factor f hu
      have h1 := hdiv g hg hgm hgf
      rw [← prod_cyclotomic_eq_X_pow_sub_one hK ℚ] at h1
      obtain ⟨i, hi, h2⟩ := (hg.prime.dvd_finsetProd_iff _).1 h1
      have hiK := Nat.dvd_of_mem_divisors hi
      have hi0 : 0 < i := Nat.pos_of_dvd_of_pos hiK hK
      have h3 : g = cyclotomic i ℚ := eq_of_monic_of_associated hgm (cyclotomic.monic i ℚ)
        (hg.associated_of_dvd (cyclotomic.irreducible_rat hi0) h2)
      obtain ⟨c, hc⟩ := hgf
      have hcm : c.Monic := hgm.of_mul_monic_left (hc ▸ hf)
      have hdeg : f.natDegree = g.natDegree + c.natDegree := by rw [hc, hgm.natDegree_mul hcm]
      have hgd : 0 < g.natDegree := hg.natDegree_pos
      obtain ⟨l, l1, l2, l3⟩ := ih c.natDegree (by omega) c hcm rfl fun g' a b hd ↦
        hdiv g' a b (hc ▸ hd.mul_left g)
      refine ⟨i ::ₘ l, ?_, ?_, ?_⟩
      · intro j hj
        rcases Multiset.mem_cons.1 hj with rfl | hj
        · exact ⟨hiK, h3 ▸ ⟨c, hc⟩⟩
        · exact ⟨(l1 j hj).1, (l1 j hj).2.trans ⟨g, by rw [hc, mul_comm]⟩⟩
      · rw [Multiset.map_cons, Multiset.sum_cons, l2, ← hn, hdeg, h3, natDegree_cyclotomic]
      · rw [Multiset.map_cons, Multiset.prod_cons, ← l3, ← h3]; exact hc

/-- `A^K = q^K` for an integral matrix: `|det(A - 1)|` is a product of values `Φ_i(q)`, and the
inverse of `A/q` has the characteristic polynomial `∏ Φ_i`. -/
theorem det_cyc {r K q : ℕ} (hK : 0 < K) (hq : 0 < q) (A : Matrix (Fin r) (Fin r) ℤ)
    (hA : A ^ K = ((q ^ K : ℕ) : ℤ) • 1) :
    ∃ (l : Multiset ℕ) (B B' : Matrix (Fin r) (Fin r) ℚ), A.map (Int.cast : ℤ → ℚ) = (q : ℚ) • B ∧
      B * B' = 1 ∧ B' * B = 1 ∧ B'.charpoly = (l.map fun i ↦ cyclotomic i ℚ).prod ∧
      (∀ i ∈ l, i ∣ K) ∧ (l.map Nat.totient).sum = r ∧
        (A - 1).det.natAbs = (l.map fun i ↦ cycVal i q).prod := by
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  set A' : Matrix (Fin r) (Fin r) ℚ := (Int.castRingHom ℚ).mapMatrix A with hA'
  have hA'K : A' ^ (k + 1) = ((q : ℚ) ^ (k + 1)) • 1 := by
    rw [hA', ← map_pow, hA]
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> simp
  let B := (q : ℚ)⁻¹ • A'
  have hB : B ^ (k + 1) = 1 := by
    rw [_root_.smul_pow, hA'K, smul_smul, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hq0), one_smul]
  let B' := B ^ k
  have hBB' : B * B' = 1 := by rw [← hB, pow_succ']
  have hB'B : B' * B = 1 := by rw [← hB, pow_succ]
  have hB'K : B' ^ (k + 1) = 1 := by rw [← pow_mul, mul_comm, pow_mul, hB, one_pow]
  obtain ⟨l, l1, l2, l3⟩ := prod_cyc hK r B'.charpoly B'.charpoly_monic (by simp)
    (fun g hg hgm hd ↦ eig_dvd (B := B') (by simp [hB'K]) hg hgm hd)
  have hAB : A' = (q : ℚ) • B := by rw [smul_smul, mul_inv_cancel₀ hq0, one_smul]
  refine ⟨l, B, B', hAB, hBB', hB'B, l3, fun i hi ↦ (l1 i hi).1, l2, ?_⟩
  -- `det(A - 1) = det B · χ_{B'}(q)`
  have h1 : A' - 1 = B * (Matrix.scalar (Fin r) (q : ℚ) - B') := by
    rw [mul_sub, hBB', hAB]
    congr 1
    rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, mul_one]
  have h2 : (A' - 1).det = B.det * B'.charpoly.eval (q : ℚ) := by
    rw [h1, det_mul, Matrix.eval_charpoly]
  have h3 : |B.det| = 1 := by
    have h4 : B.det ^ (k + 1) = 1 := by rw [← det_pow, hB, det_one]
    have h5 : |B.det| ^ (k + 1) = 1 := by rw [← abs_pow, h4, abs_one]
    exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) (by omega)).1 h5
  have h6 : (((A - 1).det : ℤ) : ℚ) = (A' - 1).det := by
    rw [hA', ← map_one ((Int.castRingHom ℚ).mapMatrix), ← map_sub]
    exact (RingHom.map_det (Int.castRingHom ℚ) (A - 1))
  have h7 : (((A - 1).det.natAbs : ℕ) : ℚ) = ((l.map fun i ↦ cycVal i q).prod : ℕ) := by
    rw [Nat.cast_natAbs, Int.cast_abs, h6, h2, abs_mul, h3, one_mul, l3, eval_multiset_prod,
      Nat.cast_multiset_prod, Multiset.map_map, Multiset.map_map]
    rw [show ∀ s : Multiset ℚ, |s.prod| = (s.map abs).prod from fun s ↦
      map_multiset_prod (absHom : ℚ →*₀ ℚ) s, Multiset.map_map]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun i _ ↦ ?_)
    simp only [Function.comp_apply, cycVal]
    rw [Nat.cast_natAbs, Int.cast_abs]
    change |eval (q : ℚ) (cyclotomic i ℚ)| = _
    rw [← map_cyclotomic_int i ℚ, eval_natCast_map]
    rfl
  exact_mod_cast h7

end Kourovka.Blueprint.TB4
