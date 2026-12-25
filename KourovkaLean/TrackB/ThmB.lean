import KourovkaLean.TrackB.EightB
import KourovkaLean.TrackB.ThmA2
import KourovkaLean.TrackB.ToGap
import KourovkaLean.TrackB.Fam

/-!
# Vol. II, Part III: Theorem B, the family `III`, and the summary `III_for_Gap`
-/

namespace Kourovka.Blueprint

open Allowed Subgroup TauCeti
open TauCeti (SporadicName)

theorem iii_Fam : III_Fam := iii_Fam_of iii_TheoremA iii_TheoremA'

theorem iii_TheoremB_full : III_TheoremB_full := by
  intro hC hO hS hOut hCA hZ hFT hF d hd G _ hG
  haveI := finite_lie hO d
  haveI := InCl.finite hG
  by_cases hB : InB d.val
  swap
  · -- `Sp_6(2)`, `Ω^+_8(2)`
    have hA : InA' d.val := by
      obtain ⟨q, h | h, hq⟩ := hd.resolve_left hB <;> rw [h]
      · exact ⟨rfl, hq⟩
      · exact ⟨rfl, hq⟩
    exact ⟨(iii_6_radical hO hS hFT hF hCA d hA G hG).2.2.1,
      .inl (iii_TheoremA' hC hO hS hOut hCA hFT hF d hA G hG)⟩
  obtain ⟨-, h2, h3⟩ := iii_9_primes hO hS hZ hFT hF hCA d hB G hG
  refine ⟨h2, ?_⟩
  by_cases hev : 2 ∣ Nat.card (solvableRadical G)
  swap
  · exact .inl (iii_8a hC hO hS hOut hCA hZ hFT hF d hB G hG hev).2
  right
  refine ⟨hev, ?_⟩
  have h8 := iii_8b hO hS hOut hCA hZ hFT hF d hB G hG hev
  obtain ⟨hT, -⟩ := index_gen h2
  haveI := hT.1
  haveI := hT.2.1
  -- a prime of large order
  obtain ⟨⟨u₁, h1, ho1⟩, -⟩ := (iii_primes_exist hZ d.val).2 hB
  have hu8 : 8 ≤ orderOf (2 : ZMod u₁) := by
    rw [ho1]
    cases hdv : d.val <;> rw [hdv] at hB <;> simp only [InB] at hB <;>
      simp only [ordOne, LieTypeIndex.fieldExponent]
    case B n q =>
      obtain ⟨hp, hn, hx⟩ := hB
      have hf := q.exponent_pos
      rcases Nat.lt_or_ge n 4 with h | h
      · have : q.exponent ≠ 1 := fun h' ↦ hx ⟨by omega, (exp_card hp).1.2 h'⟩
        have : 6 * 2 ≤ 2 * n * q.exponent := Nat.mul_le_mul (by omega) (by omega)
        omega
      · have : 8 * 1 ≤ 2 * n * q.exponent := Nat.mul_le_mul (by omega) hf
        omega
    case D n q =>
      obtain ⟨hp, hn, -, hx⟩ := hB
      have hf := q.exponent_pos
      rcases Nat.lt_or_ge n 5 with h | h
      · have : q.exponent ≠ 1 := fun h' ↦ hx ⟨by omega, (exp_card hp).1.2 h'⟩
        have : 6 * 2 ≤ (2 * n - 2) * q.exponent := Nat.mul_le_mul (by omega) (by omega)
        omega
      · have : 8 * 1 ≤ (2 * n - 2) * q.exponent := Nat.mul_le_mul (by omega) hf
        omega
  obtain ⟨s1, s2⟩ := iii_no_small hO (Soc G) u₁ h1.1 hu8 (h3 u₁ (.inl h1)).1
  have hct : ¬ IsCharTwo (Soc G) := by
    rintro (⟨d', hc', -, he⟩ | ⟨n, hn, he⟩ | ⟨d', q, hq, he⟩)
    · exact h8 d' hc' he
    · exact s1 n hn he
    · exact s2 d' q hq he
  refine ⟨?_, hct⟩
  rcases hC (Soc G) with ⟨h, -⟩ | h | ⟨d', he⟩ | h
  · obtain ⟨a, b, hab⟩ := hT.2.2
    exact absurd ((IsCyclic.commGroup (α := Soc G)).mul_comm a b) hab
  · exact .inl h
  · by_cases hc' : d'.val.characteristic = 2
    · exact absurd he (h8 d' hc')
    · exact .inr (.inr (.inr ⟨d', hc', he⟩))
  · exact .inr (.inl h)

theorem iii_for_Gap : III_for_Gap := by
  intro hC hO hS hOut hCA hZ hFT hF d hp G _ hG hns
  haveI := finite_lie hO d
  haveI := InCl.finite hG
  haveI := hS d
  have hB := part_inB hp
  obtain ⟨h2, h⟩ := iii_TheoremB_full hC hO hS hOut hCA hZ hFT hF d (.inl hB) G hG
  have h := h.resolve_left fun ⟨e⟩ ↦ hns (isSimpleGroup_congr e inferInstance)
  obtain ⟨hev, hgap⟩ := h
  refine ⟨hev, h2, hgap, (iii_9_primes hO hS hZ hFT hF hCA d hB G hG).2.2, ?_⟩
  obtain ⟨A, B, m, hAB, hAK, hm, hm1⟩ := exists_chief Nat.prime_two hev
  obtain ⟨g1, -, g3, ρ, hρ⟩ := iii_9_factor hO hS hZ hFT hF hCA d hB G hG A B hAB hAK m hm
  refine ⟨m, hm1, g1, ?_, ρ, fun g hg ↦ g3 g ((hρ g).1 (MonoidHom.mem_ker.1 hg))⟩
  rw [← hm]
  exact (B.relIndex_dvd_card A).trans (Subgroup.card_dvd_of_le hAK)

end Kourovka.Blueprint
