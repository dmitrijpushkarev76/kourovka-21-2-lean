import KourovkaLean.Blueprint.PartIII
import KourovkaLean.TrackC.Socle
import KourovkaLean.TrackC.Index
import KourovkaLean.TrackA.AltOut
import KourovkaLean.TrackB.ToGap

/-!
# Vol. II, Part III: `|Aut T| = |T||Out T|` and the index of `T` in an almost simple group
-/

namespace Kourovka.Blueprint

open Allowed Subgroup TauCeti

theorem lieOrder_pos' (d : LieTypeIndex) (hd : d.Valid) : 0 < lieOrder d := by
  obtain ⟨m, h1, h2⟩ := lieOrder_form d hd
  rw [h1]
  refine Nat.mul_pos (pow_pos d.characteristic_prime.pos _) (Nat.pos_of_ne_zero ?_)
  rintro rfl; exact h2 (dvd_zero _)

theorem finite_lie (hO : Ext_Orders) (d : ValidLieTypeIndex) : Finite d.Group :=
  Nat.finite_of_card_ne_zero (by rw [hO d]; exact (lieOrder_pos' _ d.2).ne')

theorem lieOrder_not_prime (d : LieTypeIndex) (hd : d.Valid) : ¬ (lieOrder d).Prime := by
  intro hp
  obtain ⟨m, h1, h2⟩ := lieOrder_form d hd
  have hr := d.characteristic_prime
  have hN := lieN_pos d hd
  have ha := fieldExponent_pos d
  have hne : d.fieldExponent * lieN d ≠ 0 := (Nat.mul_pos ha hN).ne'
  have h3 : d.characteristic ∣ lieOrder d := h1 ▸ (dvd_pow_self _ hne).mul_right _
  have h4 := (Nat.prime_dvd_prime_iff_eq hr hp).1 h3
  have h5 : d.characteristic ^ (d.fieldExponent * lieN d) ∣ d.characteristic ^ 1 := by
    rw [pow_one]
    conv_rhs => rw [h4, h1]
    exact dvd_mul_right _ _
  have h6 := (Nat.pow_dvd_pow_iff_le_right hr.one_lt).1 h5
  have h7 : lieN d = 1 := by nlinarith
  have h8 : d.fieldExponent = 1 := by nlinarith
  obtain ⟨q, rfl⟩ := (lieN_eq_one_iff d hd).1 h7
  have hq : q.card = q.p := by
    have : q.exponent = 1 := by simpa using h8
    rw [q.card_def, this, pow_one]
  have hs := hd.1
  rw [LieTypeIndex.inStandardRange_iff] at hs
  have hq4 := hs.2 rfl
  rw [LieTypeIndex.characteristic_A, ← hq] at h4
  have h9 : lieOrder (.A 1 q) = q.card * (q.card ^ 2 - 1) / Nat.gcd 2 (q.card - 1) := by
    simp [lieOrder, inndiagOrder, diagNumber]
  rw [h9] at h4
  have h10 : Nat.gcd 2 (q.card - 1) ≤ 2 := Nat.gcd_le_left _ two_pos
  have h11 : Nat.gcd 2 (q.card - 1) ∣ q.card ^ 2 - 1 :=
    (Nat.gcd_dvd_right _ _).trans (by simpa using Nat.sub_dvd_pow_sub_pow q.card 1 2)
  have h12 := Nat.div_mul_cancel (h11.mul_left q.card)
  rw [← h4] at h12
  have h13 : 16 ≤ q.card ^ 2 := by nlinarith
  have h14 : q.card * 2 < q.card * (q.card ^ 2 - 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  nlinarith

theorem nonabSimple_lie (hO : Ext_Orders) (hS : Ext_Simple) (d : ValidLieTypeIndex) :
    NonabSimple d.Group := by
  haveI := finite_lie hO d
  haveI := hS d
  refine ⟨inferInstance, inferInstance, ?_⟩
  by_contra h
  push_neg at h
  haveI : IsMulCommutative d.Group := ⟨⟨h⟩⟩
  have hp : (Nat.card d.Group).Prime := IsSimpleGroup.prime_card
  rw [hO d] at hp
  exact lieOrder_not_prime _ d.2 hp

theorem card_Inn {T : Type} [Group T] (hT : NonabSimple T) : Nat.card (Inn T) = Nat.card T := by
  refine (Nat.card_congr (Equiv.ofInjective _ ?_)).symm
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro a ha
  by_contra h1
  obtain ⟨-, hs, x, y, hxy⟩ := hT
  have hz : a ∈ center T := by
    rw [mem_center_iff]
    intro t
    have h2 := DFunLike.congr_fun (MonoidHom.mem_ker.1 ha) t
    simp only [MulAut.conj_apply, MulAut.one_apply] at h2
    exact (mul_inv_eq_iff_eq_mul.1 h2).symm
  rcases (inferInstance : (center T).Normal).eq_bot_or_eq_top with h | h
  · rw [h] at hz; exact h1 hz
  · exact hxy (mem_center_iff.1 (by rw [h]; exact mem_top y) x)

theorem iii_card_Aut : III_card_Aut := by
  intro hO hS hOut d
  rw [← (Inn d.Group).card_mul_index, card_Inn (nonabSimple_lie hO hS d), hO d, out_index hOut d]

theorem iii_index : III_index := by
  intro hO hS hOut X _ _ hX d ⟨e⟩
  have hT := nonabSimple_lie hO hS d
  haveI := hT.1
  haveI := finite_mulAut (U := d.Group)
  have e' : Kourovka.Blueprint.socle X ≃* d.Group := (MulEquiv.subgroupCongr (socle_eq X)).trans e
  obtain ⟨φ, h1, h2⟩ := embeds_aut hT e'
  refine ⟨(Inn d.Group).relIndex φ.range, ?_, ?_⟩
  · have h3 : Nat.card φ.range = Nat.card X := (Nat.card_congr (Equiv.ofInjective _ h1)).symm
    have h4 := (Inn d.Group).relIndex_mul_card φ.range
    rw [inf_eq_left.2 h2, card_Inn hT, hO d, h3] at h4
    rw [← h4, mul_comm]
  · rw [← out_index hOut d]; exact relIndex_dvd_index_of_normal _ _

end Kourovka.Blueprint
