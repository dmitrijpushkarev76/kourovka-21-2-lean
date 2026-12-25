import KourovkaLean.Blueprint.TextJ
import KourovkaLean.TrackB.LinkA
import KourovkaLean.Item4.TextI
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.RingTheory.Norm.Basic

/-!
# TEXT J, Step 4: an element of order `xy` of `PSL_N(Q²)`, from a Singer cycle
-/

namespace Kourovka.Blueprint

open Allowed
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

namespace TF

theorem eq_one_of_coprime {G : Type*} [Monoid G] {g : G} {a b : ℕ} (ha : g ^ a = 1) (hb : g ^ b = 1)
    (h : Nat.Coprime a b) : g = 1 := by
  have h1 := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one ha) (orderOf_dvd_of_pow_eq_one hb)
  rw [h.gcd_eq_one] at h1
  exact orderOf_eq_one_iff.1 (Nat.dvd_one.1 h1)

theorem singer {F : Type} [Field F] [Finite F] {N Q x y : ℕ} (hF : Nat.card F = Q ^ 2) (h3 : 3 ≤ N)
    (ho : Odd N) (hx : x.Prime) (hy : y.Prime) (ox : orderOf (Q : ZMod x) = 2 * N)
    (oy : orderOf (Q : ZMod y) = N) :
    ∃ z : Matrix.ProjectiveSpecialLinearGroup (Fin N) F, orderOf z = x * y := by
  classical
  haveI := Fintype.ofFinite F
  obtain ⟨p, hp⟩ := CharP.exists F
  haveI : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  haveI : NeZero N := ⟨by omega⟩
  have hF2 : 1 < Q ^ 2 := hF ▸ Finite.one_lt_card
  have hQ : 0 < Q := by by_contra h; obtain rfl : Q = 0 := by omega
                        norm_num at hF2
  have hxy : x ≠ y := by rintro rfl; omega
  have hcop : Nat.Coprime x y := (Nat.coprime_primes hx hy).2 hxy
  -- `x y` is prime to `Q² - 1`
  have hc2 : Nat.Coprime (x * y) (Q ^ 2 - 1) := by
    refine Nat.Coprime.mul_left ((hx.coprime_iff_not_dvd).2 fun h ↦ ?_)
      ((hy.coprime_iff_not_dvd).2 fun h ↦ ?_)
    · have := Nat.le_of_dvd two_pos (ox ▸ (Item4.dvd_pow_sub_one hQ 2).1 h); omega
    · have := Nat.le_of_dvd two_pos (oy ▸ (Item4.dvd_pow_sub_one hQ 2).1 h); omega
  let E := FiniteField.Extension F p N
  let b : Module.Basis (Fin N) F E :=
    Module.finBasisOfFinrankEq F E (FiniteField.finrank_extension F p N)
  have hE : Nat.card Eˣ = Q ^ (2 * N) - 1 := by
    rw [Nat.card_units, FiniteField.natCard_extension, hF, ← pow_mul]
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Eˣ)
  have hd : x * y ∣ orderOf g := by
    rw [hg, hE]
    refine hcop.mul_dvd_of_dvd_of_dvd ((Item4.dvd_pow_sub_one hQ _).2 (by rw [ox]))
      ((Item4.dvd_pow_sub_one hQ _).2 (by rw [oy]; exact dvd_mul_left _ _))
  set ζ : Eˣ := g ^ (orderOf g / (x * y))
  have hζ : orderOf ζ = x * y := orderOf_pow_orderOf_div (orderOf_pos g).ne' hd
  have hpow : ∀ c : F, c ≠ 0 → c ^ (Q ^ 2 - 1) = 1 := fun c hc ↦ by
    rw [← hF, Nat.card_eq_fintype_card]; exact FiniteField.pow_card_sub_one_eq_one c hc
  have hdet : (Algebra.leftMulMatrix b (ζ : E)).det = 1 := by
    rw [← Algebra.norm_eq_matrix_det b]
    refine eq_one_of_coprime (a := x * y) (b := Q ^ 2 - 1) ?_ (hpow _ ?_) hc2
    · rw [← map_pow, ← Units.val_pow_eq_pow_val, ← hζ, pow_orderOf_eq_one, Units.val_one, map_one]
    · exact (Algebra.norm_ne_zero_iff).2 ζ.ne_zero
  let A : Matrix.SpecialLinearGroup (Fin N) F := ⟨_, hdet⟩
  have hAp : ∀ k, A ^ k = 1 ↔ ζ ^ k = 1 := by
    intro k
    have h1 : ((A ^ k : Matrix.SpecialLinearGroup (Fin N) F) : Matrix (Fin N) (Fin N) F) =
        Algebra.leftMulMatrix b ((ζ ^ k : Eˣ) : E) := by
      rw [Matrix.SpecialLinearGroup.coe_pow, Units.val_pow_eq_pow_val, map_pow]
    constructor
    · intro h
      rw [h, Matrix.SpecialLinearGroup.coe_one] at h1
      exact Units.ext (Algebra.leftMulMatrix_injective b (h1.symm.trans (map_one _).symm))
    · intro h
      rw [h, Units.val_one, map_one] at h1
      exact Subtype.ext h1
  refine ⟨QuotientGroup.mk A, Nat.dvd_antisymm ?_ ?_⟩
  · refine orderOf_dvd_of_pow_eq_one ?_
    have h1 := (hAp (x * y)).2 (by rw [← hζ]; exact pow_orderOf_eq_one ζ)
    have h2 := congrArg (QuotientGroup.mk (s := Subgroup.center (Matrix.SpecialLinearGroup (Fin N) F))) h1
    exact h2
  · set k := orderOf (QuotientGroup.mk A : Matrix.ProjectiveSpecialLinearGroup (Fin N) F)
    have h1 : (QuotientGroup.mk (A ^ k) : Matrix.ProjectiveSpecialLinearGroup (Fin N) F) = 1 :=
      pow_orderOf_eq_one (QuotientGroup.mk A : Matrix.ProjectiveSpecialLinearGroup (Fin N) F)
    have h2 := (QuotientGroup.eq_one_iff _).1 h1
    obtain ⟨r, hr, hr2⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 h2
    have hr0 : r ≠ 0 := by
      rintro rfl
      rw [Fintype.card_fin, zero_pow (by omega)] at hr
      exact zero_ne_one hr
    have h3 : A ^ k = 1 := by
      refine eq_one_of_coprime (a := x * y) (b := Q ^ 2 - 1) ?_ ?_ hc2
      · rw [← pow_mul, mul_comm, pow_mul,
          (hAp (x * y)).2 (by rw [← hζ]; exact pow_orderOf_eq_one ζ), one_pow]
      · refine Subtype.ext ?_
        rw [Matrix.SpecialLinearGroup.coe_pow, ← hr2, ← map_pow, hpow r hr0, map_one]; rfl
    rw [← hζ]
    exact orderOf_dvd_of_pow_eq_one ((hAp k).1 h3)

end TF

theorem j_54_Singer : J_54_Singer := by
  intro d' N Q q' h3 ho hd hq x y hx hy ox oy
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  obtain ⟨F, _, _, hF, ⟨e⟩⟩ := iii_Link_A d' M q' hd
  obtain ⟨z, hz⟩ := TF.singer (hF.trans hq) h3 ho hx hy ox oy
  exact ⟨e.symm z, by rw [MulEquiv.orderOf_eq]; exact hz⟩

end Kourovka.Blueprint
