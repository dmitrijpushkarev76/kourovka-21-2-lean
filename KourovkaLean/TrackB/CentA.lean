import KourovkaLean.TrackB.Eigen
import KourovkaLean.TrackB.Primes
import KourovkaLean.TrackB.LinkA
import KourovkaLean.Lib.Normal
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Finite.Basic

/-!
# Vol. II, Part III, III.2: centralizers in `PSL_n(q)`, `PSU_n(q)`
-/

namespace Kourovka.Blueprint

open Allowed Subgroup TauCeti Eigen Matrix

section Embed

variable (F K : Type) [Field F] [Field K] [Algebra F K] (N : ℕ)

/-- A matrix over `F` as an endomorphism of `K^N`. -/
noncomputable def toEnd : SpecialLinearGroup (Fin N) F →* Module.End K (Fin N → K) where
  toFun g := Matrix.mulVecLin ((g : Matrix (Fin N) (Fin N) F).map (algebraMap F K))
  map_one' := by simp [Matrix.map_one]; rfl
  map_mul' g h := by
    change Matrix.mulVecLin (((g : Matrix (Fin N) (Fin N) F) * (h : Matrix (Fin N) (Fin N) F)).map
      (algebraMap F K)) = _
    rw [Matrix.map_mul, Matrix.mulVecLin_mul]; rfl

variable {F K N}

theorem toEnd_apply (g : SpecialLinearGroup (Fin N) F) (v : Fin N → K) :
    toEnd F K N g v = (g : Matrix (Fin N) (Fin N) F).map (algebraMap F K) *ᵥ v := rfl

theorem toEnd_injective : Function.Injective (toEnd F K N) := by
  intro g h hgh
  have h1 : (g : Matrix (Fin N) (Fin N) F).map (algebraMap F K) =
      (h : Matrix (Fin N) (Fin N) F).map (algebraMap F K) :=
    Matrix.toLin'.injective hgh
  exact Subtype.ext (Matrix.map_injective (algebraMap F K).injective h1)

theorem det_toEnd (g : SpecialLinearGroup (Fin N) F) : LinearMap.det (toEnd F K N g) = 1 := by
  change LinearMap.det (Matrix.toLin' ((g : Matrix (Fin N) (Fin N) F).map (algebraMap F K))) = 1
  rw [LinearMap.det_toLin']
  have := (algebraMap F K).map_det (g : Matrix (Fin N) (Fin N) F)
  rw [g.2, map_one] at this
  exact this.symm

/-- The Frobenius map for `SL_N(q)`. -/
theorem je_SL {σ : K →+* K} (hσ : ∀ a : F, σ (algebraMap F K a) = algebraMap F K a)
    (x g : SpecialLinearGroup (Fin N) F) {a b : K} (h : JE (toEnd F K N x) (toEnd F K N g) a b) :
    JE (toEnd F K N x) (toEnd F K N g) (σ a) (σ b) := by
  obtain ⟨v, hv0, h1, h2⟩ := h
  have key : ∀ (y : SpecialLinearGroup (Fin N) F) (c : K), toEnd F K N y v = c • v →
      toEnd F K N y (σ ∘ v) = σ c • (σ ∘ v) := by
    intro y c hy
    rw [toEnd_apply] at hy ⊢
    funext i
    have h3 := congrArg σ (congrFun hy i)
    rw [RingHom.map_mulVec] at h3
    have h4 : ((y : Matrix (Fin N) (Fin N) F).map (algebraMap F K)).map σ =
        (y : Matrix (Fin N) (Fin N) F).map (algebraMap F K) := by
      ext i j; simp [hσ]
    rw [h4] at h3
    rw [h3]
    simp
  refine ⟨σ ∘ v, fun h ↦ hv0 ?_, key x a h1, key g b h2⟩
  funext i
  exact (map_eq_zero σ).1 (congrFun h i)

theorem eigen_ne_zero (g : SpecialLinearGroup (Fin N) F) {v : Fin N → K} (hv : v ≠ 0) {a : K}
    (h : toEnd F K N g v = a • v) : a ≠ 0 := by
  rintro rfl
  have h1 : toEnd F K N g⁻¹ (toEnd F K N g v) = v := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  rw [h, zero_smul, map_zero] at h1
  exact hv h1.symm

/-- The Frobenius map for `SU_N(q)`. -/
theorem je_SU [IsAlgClosed K] {q : ℕ} {σ : K →+* K} (hσ : ∀ a : K, σ a = a ^ q)
    {J : Matrix (Fin N) (Fin N) F} (hJ : IsUnit J.det) {x g : SpecialLinearGroup (Fin N) F}
    (hs : (toEnd F K N x).IsSemisimple) (hc : Commute x g)
    (hx : ((x : Matrix (Fin N) (Fin N) F).map (· ^ q)).transpose * J * x = J)
    (hg : ((g : Matrix (Fin N) (Fin N) F).map (· ^ q)).transpose * J * g = J)
    {a b : K} (h : JE (toEnd F K N x) (toEnd F K N g) a b) :
    JE (toEnd F K N x) (toEnd F K N g) (a ^ (-(q : ℤ))) (b ^ (-(q : ℤ))) := by
  obtain ⟨v, hv0, h1, h2⟩ := h
  set J' := J.map (algebraMap F K) with hJ'
  let φ : (Fin N → K) →ₗ[K] K :=
    { toFun := fun w ↦ (σ ∘ v) ⬝ᵥ (J' *ᵥ w)
      map_add' := fun w w' ↦ by rw [Matrix.mulVec_add, dotProduct_add]
      map_smul' := fun c w ↦ by rw [Matrix.mulVec_smul, dotProduct_smul]; rfl }
  have hφ : ∀ w, φ w = (σ ∘ v) ⬝ᵥ (J' *ᵥ w) := fun w ↦ rfl
  have key : ∀ (y : SpecialLinearGroup (Fin N) F) (c : K),
      ((y : Matrix (Fin N) (Fin N) F).map (· ^ q)).transpose * J * y = J →
      toEnd F K N y v = c • v → ∀ w, φ (toEnd F K N y w) = c ^ (-(q : ℤ)) * φ w := by
    intro y c hy hyv w
    set Y := (y : Matrix (Fin N) (Fin N) F).map (algebraMap F K) with hY
    have h3 : (Y.map σ).transpose * J' * Y = J' := by
      have h7 : (Y.map σ).transpose =
          ((y : Matrix (Fin N) (Fin N) F).map (· ^ q)).transpose.map (algebraMap F K) := by
        ext i j
        simp [hY, hσ]
      rw [h7, hY, hJ', ← Matrix.map_mul, ← Matrix.map_mul, hy]
    have h4 : (Y.map σ) *ᵥ (σ ∘ v) = σ c • (σ ∘ v) := by
      funext i
      have h5 := congrArg σ (congrFun hyv i)
      rw [toEnd_apply, RingHom.map_mulVec] at h5
      rw [h5]; simp
    have h6 : φ w = σ c * φ (toEnd F K N y w) := by
      rw [hφ, hφ, toEnd_apply]
      conv_lhs => rw [← h3]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose, h4, smul_dotProduct, smul_eq_mul]
    have hc0 := eigen_ne_zero y hv0 hyv
    rw [h6, hσ, ← mul_assoc, _root_.zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hc0), one_mul]
  refine JE.of_left hs (hc.map _) (φ := φ) ?_ (key x a hx h1) (key g b hg h2)
  intro h0
  have hJ'' : IsUnit J'.det := by
    have : J'.det = algebraMap F K J.det := ((algebraMap F K).map_det J).symm
    rw [this]; exact hJ.map _
  have h5 : ∀ w, (σ ∘ v) ⬝ᵥ w = 0 := by
    intro w
    have := LinearMap.congr_fun h0 (J'⁻¹ *ᵥ w)
    rwa [hφ, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hJ'', Matrix.one_mulVec] at this
  refine hv0 (funext fun i ↦ ?_)
  have := h5 (Pi.single i 1)
  rw [dotProduct_single_one] at this
  exact (map_eq_zero σ).1 this

end Embed

/-- Centralizers of elements of prime order in `H/Z(H)`, for a group `H` of matrices of determinant 1
with a map `(a, b) ↦ (a^Q, b^Q)` of joint eigenvalues. -/
theorem cent_quot {F K : Type} [Field F] [Field K] [IsAlgClosed K] [Algebra F K] {N : ℕ}
    {H G : Type} [Group H] [Finite H] [Group G] (j : H →* SpecialLinearGroup (Fin N) F)
    (hj : Function.Injective j) (e : G ≃* H ⧸ center H) {u m D : ℕ} (hu : u.Prime)
    (huK : (u : K) ≠ 0) {Q : ℤ} (hQ : orderOf (Q : ZMod u) = m) (hm : 2 ≤ m)
    (hJE : ∀ y g : H, orderOf y = u → Commute y g → ∀ a b,
      JE (toEnd F K N (j y)) (toEnd F K N (j g)) a b →
        JE (toEnd F K N (j y)) (toEnd F K N (j g)) (a ^ Q) (b ^ Q))
    (hD : D ∣ Nat.card (center H)) (x : G) (hx : orderOf x = u) :
    (N = m → Nat.card (centralizer {x}) * ((Q - 1).natAbs * D) ∣ (Q ^ m - 1).natAbs) ∧
      (N = m + 1 → Nat.card (centralizer {x}) * D ∣ (Q ^ m - 1).natAbs) := by
  -- the centralizers in `H`
  have key : ∀ y : H, orderOf y = u →
      (N = m ∨ N = m + 1 → IsMulCommutative (centralizer {y})) ∧
      (N = m → Nat.card (centralizer {y}) * (Q - 1).natAbs ∣ (Q ^ m - 1).natAbs) ∧
      (N = m + 1 → Nat.card (centralizer {y}) ∣ (Q ^ m - 1).natAbs) := by
    intro y hy
    have h1 := card_centralizer (V := Fin N → K) (Γ := centralizer {y})
      ((toEnd F K N).comp (j.comp (centralizer {y}).subtype))
      (toEnd_injective.comp (hj.comp Subtype.val_injective))
      ⟨y, mem_centralizer_singleton_iff.2 rfl⟩ hu huK (by rw [Subgroup.orderOf_mk, hy])
      (fun g ↦ Subtype.ext (mem_centralizer_singleton_iff.1 g.2).symm.eq) hQ hm
      (fun g a b h ↦ hJE y g hy (mem_centralizer_singleton_iff.1 g.2).symm a b h)
      (fun g ↦ det_toEnd _)
    simpa only [Module.finrank_fin_fun] using h1
  by_cases hN : N = m ∨ N = m + 1
  swap
  · exact ⟨fun h ↦ absurd (.inl h) hN, fun h ↦ absurd (.inr h) hN⟩
  haveI := Fact.mk hu
  have hx1 : x ≠ 1 := by rintro rfl; rw [orderOf_one] at hx; exact hu.one_lt.ne hx
  have hZ : ¬ u ∣ Nat.card (center H) := by
    intro h
    obtain ⟨⟨z, hz⟩, hz1⟩ := exists_prime_orderOf_dvd_card' u h
    rw [Subgroup.orderOf_mk] at hz1
    have h2 := ((key z hz1).1 hN).1
    refine hx1 (e.injective ?_)
    rw [map_one]
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (e x)
    rw [← hg, QuotientGroup.eq_one_iff, mem_center_iff]
    intro g'
    have h3 : ∀ g : H, g ∈ centralizer {z} := fun g ↦
      mem_centralizer_singleton_iff.2 ((mem_center_iff.1 hz) g)
    exact congrArg Subtype.val (h2.comm ⟨g', h3 g'⟩ ⟨g, h3 g⟩)
  -- a lift of order `u`
  obtain ⟨y, hyx, hy⟩ : ∃ y : H, QuotientGroup.mk' (center H) y = e x ∧ orderOf y = u := by
    obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective (center H) (e x)
    have hco : Nat.Coprime u (Nat.card (center H)) := (Nat.Prime.coprime_iff_not_dvd hu).2 hZ
    obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder hco 1 0
    have hxu : (e x) ^ u = 1 := by rw [← map_pow, ← hx, pow_orderOf_eq_one, map_one]
    have h1 : QuotientGroup.mk' (center H) (g ^ k) = e x := by
      rw [map_pow, hg]
      conv_rhs => rw [← pow_one (e x)]
      refine pow_eq_pow_iff_modEq.2 (hk1.of_dvd ?_)
      exact orderOf_dvd_of_pow_eq_one hxu
    refine ⟨g ^ k, h1, orderOf_eq_prime ?_ fun h ↦ hx1 (e.injective ?_)⟩
    · have h2 : g ^ u ∈ center H := by
        rw [← QuotientGroup.eq_one_iff]
        have := congrArg (· ^ u) hg
        simpa [hxu] using this
      obtain ⟨t, ht⟩ := (Nat.modEq_zero_iff_dvd.1 hk2)
      rw [← pow_mul, mul_comm, pow_mul, ht, pow_mul]
      have h3 : (⟨g ^ u, h2⟩ : center H) ^ Nat.card (center H) = 1 := pow_card_eq_one'
      have h4 : (g ^ u) ^ Nat.card (center H) = 1 := congrArg Subtype.val h3
      rw [h4, one_pow]
    · rw [← h1, h, map_one, map_one]
  have hyu : y ^ u = 1 := hy ▸ pow_orderOf_eq_one y
  have hC : (centralizer {e x}).comap (QuotientGroup.mk' (center H)) = centralizer {y} := by
    ext g
    rw [mem_comap, mem_centralizer_singleton_iff, mem_centralizer_singleton_iff, ← hyx]
    refine ⟨fun h ↦ ?_, fun h ↦ h.map _⟩
    replace h : QuotientGroup.mk' (center H) (g * y) = QuotientGroup.mk' (center H) (y * g) := by
      rw [map_mul, map_mul]; exact h.eq
    change g * y = y * g
    have h1 : (g * y)⁻¹ * (y * g) ∈ center H := QuotientGroup.eq.1 h
    set z := (g * y)⁻¹ * (y * g) with hz
    have h2 : y * g = g * y * z := by rw [hz]; group
    have h3 : g⁻¹ * y * g = y * z := by rw [mul_assoc, h2]; group
    have h4 : (y * z) ^ u = 1 := by
      have : g⁻¹ * y * g = MulAut.conj g⁻¹ y := by simp
      rw [← h3, this, ← map_pow, hyu, map_one]
    have h5 : Commute y z := (mem_center_iff.1 h1) y
    rw [h5.mul_pow, hyu, one_mul] at h4
    have h6 : (⟨z, h1⟩ : center H) ^ u = 1 := Subtype.ext h4
    have h7 : orderOf (⟨z, h1⟩ : center H) = 1 := by
      rcases (Nat.dvd_prime hu).1 (orderOf_dvd_of_pow_eq_one h6) with h | h
      · exact h
      · exact absurd (h ▸ orderOf_dvd_natCard _) hZ
    have h8 : z = 1 := congrArg Subtype.val (orderOf_eq_one_iff.1 h7)
    rw [h2, h8, mul_one]
  have hcard : Nat.card (centralizer {x}) * Nat.card (center H) = Nat.card (centralizer {y}) := by
    rw [← hC, card_comap_mk]
    congr 1
    refine Nat.card_congr (Equiv.subtypeEquiv e.toEquiv fun g ↦ ?_)
    rw [mem_centralizer_singleton_iff, mem_centralizer_singleton_iff]
    change g * x = x * g ↔ e g * e x = e x * e g
    rw [← map_mul, ← map_mul, e.injective.eq_iff]
  obtain ⟨-, k1, k2⟩ := key y hy
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine Dvd.dvd.trans ?_ (k1 h)
    rw [← hcard, mul_comm (Q - 1).natAbs D, ← mul_assoc]
    exact Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_left _ hD) _
  · refine Dvd.dvd.trans ?_ (k2 h)
    rw [← hcard]
    exact Nat.mul_dvd_mul_left _ hD

/-- Scalars of order `D` in the centre. -/
theorem dvd_card_center {F : Type} [Field F] [Finite F] {N : ℕ} {H : Type} [Group H] [Finite H]
    (hN : 0 < N) {j : H →* SpecialLinearGroup (Fin N) F} (hj : Function.Injective j) {D : ℕ}
    (h1 : D ∣ Nat.card F - 1) (h2 : D ∣ N)
    (h3 : ∀ (g : SpecialLinearGroup (Fin N) F) (z : F), z ^ D = 1 →
      (g : Matrix (Fin N) (Fin N) F) = z • 1 → ∃ y, j y = g) : D ∣ Nat.card (center H) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  obtain ⟨k, hk⟩ := h1
  have hF : Nat.card Fˣ = Nat.card F - 1 := Nat.card_units F
  have hpos : 0 < Nat.card F - 1 := hF ▸ Nat.card_pos
  have hk0 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hD0 : 0 < D := Nat.pos_of_ne_zero (by rintro rfl; omega)
  obtain ⟨ζ, ho⟩ : ∃ ζ : Fˣ, orderOf ζ = D := ⟨g ^ k, by
    rw [orderOf_pow_of_dvd hk0.ne' (by rw [hg, hF, hk]; exact dvd_mul_left _ _), hg, hF, hk,
      Nat.mul_div_cancel _ hk0]⟩
  have hζ : (ζ : F) ^ D = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← ho, pow_orderOf_eq_one, Units.val_one]
  have hdet : ((ζ : F) • (1 : Matrix (Fin N) (Fin N) F)).det = 1 := by
    obtain ⟨t, rfl⟩ := h2
    rw [det_smul, det_one, mul_one, Fintype.card_fin, pow_mul, hζ, one_pow]
  let Z : SpecialLinearGroup (Fin N) F := ⟨_, hdet⟩
  have hZ : (Z : Matrix (Fin N) (Fin N) F) = (ζ : F) • 1 := rfl
  obtain ⟨y, hy⟩ := h3 Z ζ hζ rfl
  have hyc : y ∈ center H := by
    rw [mem_center_iff]
    intro g
    refine hj ?_
    rw [map_mul, map_mul, hy]
    refine Subtype.ext ?_
    change (j g : Matrix (Fin N) (Fin N) F) * ((ζ : F) • 1) = ((ζ : F) • 1) * (j g : Matrix _ _ F)
    rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  have hyo : orderOf (⟨y, hyc⟩ : center H) = D := by
    rw [Subgroup.orderOf_mk, ← orderOf_injective j hj, hy, ← ho]
    have hp : ∀ n, Z ^ n = 1 ↔ ζ ^ n = 1 := by
      intro n
      have e1 : ((Z ^ n : SpecialLinearGroup (Fin N) F) : Matrix (Fin N) (Fin N) F) =
          (ζ : F) ^ n • 1 :=
        (Matrix.SpecialLinearGroup.coe_pow Z n).trans (by
          change ((ζ : F) • (1 : Matrix (Fin N) (Fin N) F)) ^ n = _
          rw [smul_pow, one_pow])
      have e2 : Z ^ n = 1 ↔ (ζ : F) ^ n • (1 : Matrix (Fin N) (Fin N) F) = 1 := by
        rw [← e1]; exact Subtype.ext_iff
      rw [e2, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one]
      constructor
      · intro h
        have := congrFun (congrFun h ⟨0, hN⟩) ⟨0, hN⟩
        simpa using this
      · intro h; rw [h, one_smul]
    exact orderOf_eq_orderOf_iff.2 hp
  rw [← hyo]
  exact orderOf_dvd_natCard _

theorem charP_of_card {F : Type*} [Field F] [Finite F] {p k : ℕ} (hp : p.Prime)
    (h : Nat.card F = p ^ k) : CharP F p := by
  refine (CharP.charP_iff_prime_eq_zero hp).2 ?_
  have h1 : (Nat.card F : F) = 0 := by
    haveI := Fintype.ofFinite F
    rw [Nat.card_eq_fintype_card]; exact FiniteField.cast_card_eq_zero F
  rw [h, Nat.cast_pow] at h1
  exact pow_eq_zero_iff (n := k) (by rintro rfl; simp at h1) |>.1 h1

theorem unit_of_ord {K : Type*} [Field K] {p u m : ℕ} [CharP K p] (hp : p.Prime) (hu : u.Prime)
    {Q : ℤ} (hQ : (p : ℤ) ∣ Q) (h : orderOf (Q : ZMod u) = m) (hm : m ≠ 0) : (u : K) ≠ 0 := by
  intro h0
  have h1 := (Nat.prime_dvd_prime_iff_eq hp hu).1 ((CharP.cast_eq_zero_iff K p u).1 h0)
  subst h1
  rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hQ] at h
  haveI := Fact.mk hp
  rw [orderOf_zero] at h
  exact hm h.symm

theorem iii_centralizers_A : III_centralizers_A := by
  intro d n q hd u x hu hx
  have hp := q.prime_p
  have hpd : (q.p : ℤ) ∣ (q.card : ℤ) := by
    rw [q.card_def]; exact_mod_cast dvd_pow_self _ q.exponent_pos.ne'
  have hv := d.2.1
  rw [LieTypeIndex.inStandardRange_iff] at hv
  haveI := Fact.mk hp
  rcases hd with hd | hd
  · have hn : 1 ≤ n := by rw [hd] at hv; exact hv.1
    obtain ⟨F, _, _, hF, ⟨e⟩⟩ := iii_Link_A d n q hd
    haveI : CharP F q.p := charP_of_card hp (hF.trans q.card_def)
    let K := AlgebraicClosure F
    haveI : CharP K q.p := charP_of_injective_algebraMap (algebraMap F K).injective q.p
    have hσ : ∀ a : K, iterateFrobenius K q.p q.exponent a = a ^ q.card := fun a ↦ by
      rw [iterateFrobenius_def, q.card_def]
    have hσF : ∀ a : F, iterateFrobenius K q.p q.exponent (algebraMap F K a) = algebraMap F K a := by
      intro a
      haveI := Fintype.ofFinite F
      rw [hσ, ← map_pow, ← hF, Nat.card_eq_fintype_card, FiniteField.pow_card]
    have hb : ordBase d.val = q.card := by rw [hd]; simp [ordBase]
    have hD : diagNumber d.val ∣ Nat.card (center (SpecialLinearGroup (Fin (n + 1)) F)) := by
      rw [hd]
      refine dvd_card_center (j := MonoidHom.id _) (by omega) Function.injective_id
        (hF ▸ Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _) fun g _ _ _ ↦ ⟨g, rfl⟩
    have key : ∀ m, 2 ≤ m → orderOf ((ordBase d.val : ℤ) : ZMod u) = m → _ := fun m hm hQ ↦
      cent_quot (K := K) (N := n + 1) (MonoidHom.id _) Function.injective_id e hu
        (unit_of_ord hp hu (hb ▸ hpd) hQ (by omega)) hQ hm (fun y g _ _ a b h ↦ by
          have := je_SL hσF y g h
          rw [hσ, hσ] at this
          rw [hb, zpow_natCast, zpow_natCast]
          exact this) hD x hx
    exact ⟨fun h ↦ (key (n + 1) (by omega) h).1 rfl, fun hn2 h ↦ (key n hn2 h).2 rfl⟩
  · have hn : 2 ≤ n := by rw [hd] at hv; exact hv.1
    obtain ⟨F, _, _, J, H, hF, hJ, hH, ⟨e⟩⟩ := iii_Link_twistedA d n q hd
    haveI : CharP F q.p := charP_of_card (k := q.exponent * 2) hp (by rw [hF, q.card_def, pow_mul])
    let K := AlgebraicClosure F
    haveI : CharP K q.p := charP_of_injective_algebraMap (algebraMap F K).injective q.p
    have hσ : ∀ a : K, iterateFrobenius K q.p q.exponent a = a ^ q.card := fun a ↦ by
      rw [iterateFrobenius_def, q.card_def]
    have hb : ordBase d.val = -(q.card : ℤ) := by rw [hd]; rfl
    have hD : diagNumber d.val ∣ Nat.card (center H) := by
      rw [hd]
      refine dvd_card_center (j := H.subtype) (by omega) H.subtype_injective ?_
        (Nat.gcd_dvd_left _ _) fun g z hz hg ↦ ⟨⟨g, (hH g).2 ?_⟩, rfl⟩
      · rw [hF]
        exact (Nat.gcd_dvd_right _ _).trans ⟨q.card - 1, by simpa using Nat.sq_sub_sq q.card 1⟩
      · have h1 : z ^ (q.card + 1) = 1 := by
          obtain ⟨t, ht⟩ : diagNumber (.twistedA n q) ∣ q.card + 1 := Nat.gcd_dvd_right _ _
          rw [ht, pow_mul, hz, one_pow]
        have h2 : (g : Matrix (Fin (n + 1)) (Fin (n + 1)) F).map (· ^ q.card) =
            z ^ q.card • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) := by
          rw [hg]
          ext i j
          simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
          split_ifs
          · simp
          · have := card_two_le q; rw [mul_zero, zero_pow (by omega), mul_zero]
        rw [h2, hg, Matrix.transpose_smul, Matrix.transpose_one, smul_mul_assoc, one_mul,
          mul_smul_comm, mul_one, smul_smul, ← pow_succ', h1, one_smul]
    have key : ∀ m, 2 ≤ m → orderOf ((ordBase d.val : ℤ) : ZMod u) = m → _ := fun m hm hQ ↦
      cent_quot (K := K) (N := n + 1) H.subtype H.subtype_injective e hu
        (unit_of_ord hp hu (hb ▸ hpd.neg_right) hQ (by omega)) hQ hm (fun y g hy hc a b h ↦ by
          rw [hb]
          refine je_SU hσ hJ (semisimple (u := u)
            (unit_of_ord hp hu (hb ▸ hpd.neg_right) hQ (by omega)) ?_) (hc.map H.subtype)
            ((hH _).1 y.2) ((hH _).1 g.2) h
          rw [← map_pow, ← map_pow, ← hy, pow_orderOf_eq_one, map_one, map_one]) hD x hx
    exact ⟨fun h ↦ (key (n + 1) (by omega) h).1 rfl, fun hn2 h ↦ (key n hn2 h).2 rfl⟩

end Kourovka.Blueprint
