import KourovkaLean.TrackF.IrredL
import KourovkaLean.Item2.Reps

/-!
# TEXT M, sections 1, 2: monotonicity, 2.1, the Heisenberg bound, the numerical criterion, 2.9
-/

namespace Kourovka.Blueprint

open Allowed Subgroup Item4
open scoped commutatorElement
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

theorem lS_mono : LS_mono := by
  intro N Y Y' hY hYY ⟨h1, h2⟩
  refine ⟨fun x hx hd ↦ (h1 x hx hd).trans hYY, h2.trans ?_⟩
  have h3 : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have h4 : (Y : ℝ) ≤ Y' := by exact_mod_cast hYY
  have h5 : Real.logb 2 Y ≤ Real.logb 2 Y' := Real.logb_le_logb_of_le one_lt_two (by linarith) h4
  have h6 : 0 ≤ Real.logb 2 Y := Real.logb_nonneg one_lt_two h3
  exact (Real.rpow_le_rpow (by linarith) h4 (by linarith)).trans
    (Real.rpow_le_rpow_of_exponent_le (h3.trans h4) (by linarith))

namespace TF

theorem perfect_of_simple {T : Type} [Group T] (hT : NonabSimple T) : commutator T = ⊤ := by
  obtain ⟨-, hs, x, y, hxy⟩ := hT
  rcases (inferInstance : (commutator T).Normal).eq_bot_or_eq_top with h | h
  · refine absurd ?_ hxy
    have h1 : ⁅x, y⁆ ∈ commutator T := commutator_mem_commutator (mem_top x) (mem_top y)
    rwa [h, mem_bot, commutatorElement_def, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h1
  · exact h

end TF

theorem lS_1 : LS_1 := by
  intro l _ T _ d hT
  refine ⟨fun ⟨θ, ⟨t, ht⟩, _, _⟩ ↦ ⟨θ, ?_⟩, fun h ↦ ?_⟩
  · haveI := hT.2.1
    rcases (inferInstance : θ.ker.Normal).eq_bot_or_eq_top with h | h
    · exact (MonoidHom.ker_eq_bot_iff θ).1 h
    · exact absurd (MonoidHom.mem_ker.1 (h ▸ mem_top t)) ht
  · refine TF.exists_irredProjRep h ⊤ (TF.perfect_of_simple hT) ?_
    haveI := hT.2.1
    exact top_ne_bot

theorem lS_21 : LS_21 := by
  intro l _ T _ d hT ⟨ψ, hψ⟩
  by_contra hd
  haveI : Subsingleton (Fin d) := Fin.subsingleton_iff_le_one.2 (by omega)
  obtain ⟨-, -, x, y, hxy⟩ := hT
  refine hxy (hψ ?_)
  obtain ⟨a, ha⟩ := Matrix.ProjGenLinGroup.mk_surjective (ψ x)
  obtain ⟨b, hb⟩ := Matrix.ProjGenLinGroup.mk_surjective (ψ y)
  have h : a * b = b * a := by
    refine Units.ext (Matrix.ext fun i j ↦ ?_)
    obtain rfl := Subsingleton.elim i j
    rw [Units.val_mul, Units.val_mul, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_subsingleton _ i,
      Fintype.sum_subsingleton _ i, mul_comm]
  rw [map_mul, map_mul, ← ha, ← hb, ← map_mul, ← map_mul, h]

theorem lS_24 : LS_24 := by
  classical
  intro l _ T _ _ r m g R Q hr hrl hQ hRQ hR1 hcen hcomm hnd hg hm
  refine ⟨R, Q, g, hQ, hRQ, hR1, hcen, ?_, fun lam hl ↦ by
    rw [mul_comm]; exact Nat.mul_le_mul_left g (hm lam hl)⟩
  intro e ρ lam he hl hρ
  haveI : Nonempty (Fin e) := ⟨⟨0, he⟩⟩
  let W := Q ⧸ R.subgroupOf Q
  haveI : Finite W := inferInstance
  haveI := Fintype.ofFinite W
  let s : W → Q := Quotient.out
  -- `Y A Y⁻¹ A⁻¹` is a scalar
  have hk : ∀ (y x : Q), ((y : T) * x * (y : T)⁻¹ * (x : T)⁻¹) ∈ R := fun y x ↦ hcomm y y.2 x x.2
  have hsc : ∀ (y x : Q), (ρ (y * x * y⁻¹ * x⁻¹) : Matrix (Fin e) (Fin e) (Fbar l)) =
      Matrix.scalar (Fin e) (lam ⟨_, hk y x⟩ : Fbar l) := fun y x ↦ hρ ⟨_, hk y x⟩ _ rfl
  let M := Matrix (Fin e) (Fin e) (Fbar l)
  let R' : Q → M := fun x ↦ (ρ x : M)
  have hRm : ∀ x y, R' (x * y) = R' x * R' y := fun x y ↦ by
    change ((ρ (x * y) : GL (Fin e) (Fbar l)) : Matrix (Fin e) (Fin e) (Fbar l)) = _
    rw [map_mul, Units.val_mul]
  have hR1' : R' 1 = 1 := by
    change ((ρ 1 : GL (Fin e) (Fbar l)) : Matrix (Fin e) (Fin e) (Fbar l)) = _
    rw [map_one, Units.val_one]
  let conj : Q → Module.End (Fbar l) M := fun y ↦
    (LinearMap.mulLeft (Fbar l) (R' y)).comp (LinearMap.mulRight (Fbar l) (R' y⁻¹))
  have hlin := linearIndependent_of_eigen (K := Fbar l) (M := M) conj
    (fun w y ↦ (lam ⟨_, hk y (s w)⟩ : Fbar l)) (fun w ↦ R' (s w)) (fun w h ↦ ?_) (fun w y ↦ ?_) ?_
  · have h1 := hlin.fintype_card_le_finrank
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin,
      ← Nat.card_eq_fintype_card, ← pow_two] at h1
    exact (Nat.pow_le_pow_iff_left two_ne_zero).1 (hg.trans h1)
  · have h1 : R' (s w) * R' (s w)⁻¹ = 1 := by rw [← hRm, mul_inv_cancel, hR1']
    rw [h, zero_mul] at h1
    exact zero_ne_one h1
  · change R' y * (R' (s w) * R' y⁻¹) = _
    have h1 : y * (s w * y⁻¹) = (y * s w * y⁻¹ * (s w)⁻¹) * s w := by group
    rw [← hRm, ← hRm, h1, hRm]
    change (ρ (y * s w * y⁻¹ * (s w)⁻¹) : M) * _ = _
    rw [hsc, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, smul_mul_assoc, one_mul]
  · intro w w' h
    by_contra hw
    set x : Q := (s w')⁻¹ * s w with hx
    have hxR : (x : T) ∉ R := by
      intro h1
      apply hw
      have h2 : (QuotientGroup.mk (s w') : W) = QuotientGroup.mk (s w) :=
        QuotientGroup.eq.2 (mem_subgroupOf.2 h1)
      have h3 : ∀ v : W, (QuotientGroup.mk (s v) : W) = v := fun v ↦ Quotient.out_eq v
      rw [h3, h3] at h2
      exact h2.symm
    obtain ⟨y, hy, h1, h2⟩ := hnd x x.2 hxR lam hl
    let y' : Q := ⟨y, hy⟩
    have h3 : ρ (y' * s w * y'⁻¹ * (s w)⁻¹) = ρ (y' * s w' * y'⁻¹ * (s w')⁻¹) := by
      refine Units.ext ?_
      rw [hsc, hsc]
      exact congrArg _ (congrFun h y')
    -- the common value is central
    have h4 : ∀ B, ρ (y' * s w * y'⁻¹ * (s w)⁻¹) * B = B * ρ (y' * s w * y'⁻¹ * (s w)⁻¹) := by
      intro B
      refine Units.ext ?_
      rw [Units.val_mul, Units.val_mul, hsc]
      exact (Matrix.scalar_commute _ (fun _ ↦ Commute.all _ _) _).eq
    have h5 : ρ (x * y' * x⁻¹ * y'⁻¹) = 1 := by
      set A := ρ (s w)
      set A' := ρ (s w')
      set Y := ρ y'
      set κ := ρ (y' * s w * y'⁻¹ * (s w)⁻¹) with hκ
      have e0 : ∀ v : Q, ρ y' * ρ v * (ρ y')⁻¹ = ρ (y' * v * y'⁻¹ * v⁻¹) * ρ v := fun v ↦ by
        rw [map_mul, map_mul, map_mul, map_inv, map_inv, inv_mul_cancel_right]
      have e1 : Y * A * Y⁻¹ = κ * A := e0 _
      have e2 : Y * A' * Y⁻¹ = κ * A' := by rw [h3]; exact e0 _
      have e3 : Y * (A'⁻¹ * A) * Y⁻¹ = A'⁻¹ * A := by
        calc Y * (A'⁻¹ * A) * Y⁻¹ = (Y * A' * Y⁻¹)⁻¹ * (Y * A * Y⁻¹) := by group
          _ = (κ * A')⁻¹ * (κ * A) := by rw [e1, e2]
          _ = _ := by group
      have e4 : ρ x = A'⁻¹ * A := by rw [hx, map_mul, map_inv]
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, e4]
      rw [mul_inv_eq_iff_eq_mul] at e3
      have e5 : A'⁻¹ * A * Y * (A'⁻¹ * A)⁻¹ * Y⁻¹ = 1 := by rw [← e3]; group
      exact e5
    apply h2
    have h6 := hρ ⟨_, h1⟩ (x * y' * x⁻¹ * y'⁻¹) rfl
    rw [h5, Units.val_one] at h6
    have h7 := congrFun (congrFun h6 ⟨0, he⟩) ⟨0, he⟩
    rw [Matrix.scalar_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at h7
    exact Units.ext h7.symm

theorem lS_26 : LS_26 := by
  intro t w D k Y hw hk ht hY hD
  have hw0 : 0 < w := by linarith
  have hw1 : 1 ≤ w := by linarith
  have h1 : 1 ≤ w ^ k := Real.one_le_rpow hw1 hk.le
  have hY1 : 1 ≤ Y := h1.trans hY
  have h2 : k ≤ Real.logb 2 Y := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by linarith)]
    exact (Real.rpow_le_rpow (by norm_num) hw hk.le).trans hY
  calc t ≤ w ^ D := ht.le
    _ ≤ w ^ (k * (2 * k + 1)) := Real.rpow_le_rpow_of_exponent_le hw1 (by nlinarith)
    _ = (w ^ k) ^ (2 * k + 1) := Real.rpow_mul hw0.le _ _
    _ ≤ Y ^ (2 * k + 1) := Real.rpow_le_rpow (by linarith) hY (by linarith)
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)

theorem lS_29 : LS_29 := by
  intro w i x hw hi hx
  have hwi : w ^ 2 ≤ w ^ i := Nat.pow_le_pow_right (by omega) hi
  have hww : 2 * w ≤ w ^ 2 := by nlinarith
  -- `x ∣ a b` with `x ≤ a`, or `x ≤ b`
  refine ⟨fun h ↦ ?_, fun he h ↦ ?_, fun ho h ↦ ?_⟩
  · obtain ⟨S, hS⟩ : w - 1 ∣ w ^ i - 1 := by simpa using Nat.sub_dvd_pow_sub_pow w 1 i
    rw [hS, Nat.mul_div_cancel_left _ (by omega)]
    have hS0 : 0 < S := Nat.pos_of_ne_zero (by rintro rfl; omega)
    have hS1 : w - 1 ≤ S := by
      by_contra h1
      have h2 := Nat.mul_le_mul_left (w - 1) (show S ≤ w - 1 by omega)
      have h3 : (w - 1) * (w - 1) + (2 * w - 1) = w ^ 2 := by
        obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
        rw [Nat.add_sub_cancel, show 2 * (v + 1) - 1 = 2 * v + 1 by omega]; ring
      omega
    rw [hS] at h
    rcases hx.dvd_mul.1 h with h1 | h1
    · exact (Nat.le_of_dvd (by omega) h1).trans hS1
    · exact Nat.le_of_dvd hS0 h1
  · obtain ⟨c, rfl⟩ := he.two_dvd
    rw [Nat.mul_div_cancel_left _ two_pos]
    have h1 : 1 < w ^ c := Nat.one_lt_pow (by omega) (by omega)
    have h2 : w ^ (2 * c) - 1 = (w ^ c + 1) * (w ^ c - 1) := by
      rw [mul_comm 2 c, pow_mul]
      simpa using Nat.sq_sub_sq (w ^ c) 1
    rw [h2] at h
    rcases hx.dvd_mul.1 h with h3 | h3
    · exact Nat.le_of_dvd (by omega) h3
    · exact (Nat.le_of_dvd (by omega) h3).trans (by omega)
  · obtain ⟨S, hS⟩ : w + 1 ∣ w ^ i + 1 := by simpa using Odd.nat_add_dvd_pow_add_pow w 1 ho
    rw [hS, Nat.mul_div_cancel_left _ (by omega)]
    have hS0 : 0 < S := Nat.pos_of_ne_zero (by rintro rfl; omega)
    rw [hS] at h
    rcases hx.dvd_mul.1 h with h1 | h1
    · exact le_max_of_le_left (Nat.le_of_dvd (by omega) h1)
    · exact le_max_of_le_right (Nat.le_of_dvd hS0 h1)

end Kourovka.Blueprint
