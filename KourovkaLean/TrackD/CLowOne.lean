import KourovkaLean.TrackD.CLowGrp
import KourovkaLean.TrackD.BZero

/-!
# TEXT C, 5.3 (i): `PSL(2,w)`, `²B₂(w)`, `²G₂(w)`
-/

namespace Kourovka.Blueprint.TD

open Allowed Subgroup
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

/-- `PSL(2,F)`: elements of the orders `(q-1)/g`, `(q+1)/g`, `g = gcd(2,q-1)`. -/
theorem psl2_elts (hDi : Ext_Dickson) (F : Type) [Field F] [Finite F] (h4 : 4 ≤ Nat.card F) :
    (∃ x : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F,
      orderOf x * Nat.gcd 2 (Nat.card F - 1) = Nat.card F - 1) ∧
    ∃ x : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F,
      orderOf x * Nat.gcd 2 (Nat.card F - 1) = Nat.card F + 1 := by
  obtain ⟨p, hc⟩ := CharP.exists F
  haveI := Fact.mk ((CharP.char_is_prime_or_zero F p).resolve_right (CharP.char_ne_zero_of_finite F p))
  obtain ⟨A, B, hA, hB, h1, h2, -⟩ := hDi F p h4
  obtain ⟨a, ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := A)
  obtain ⟨b, hb⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := B)
  exact ⟨⟨a, by rw [Subgroup.orderOf_coe, ha, h1]⟩, ⟨b, by rw [Subgroup.orderOf_coe, hb, h2]⟩⟩

/-- `(q ± 1)_p ≤ p^k`, `p` odd, if a group containing `PSL(2,q)` has the bound. -/
theorem psl2_bound (hDi : Ext_Dickson) {F : Type} [Field F] [Finite F] (h4 : 4 ≤ Nat.card F)
    {X : Type} [Group X] {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hX : PBound X p k)
    (f : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F →* X) (hf : Function.Injective f) :
    rPart p (Nat.card F - 1) ≤ p ^ k ∧ rPart p (Nat.card F + 1) ≤ p ^ k := by
  have hB := hX.of_injective f hf
  have hg0 : Nat.gcd 2 (Nat.card F - 1) ≠ 0 := (Nat.gcd_pos_of_pos_left _ two_pos).ne'
  have hg1 : rPart p (Nat.gcd 2 (Nat.card F - 1)) = 1 := rPart_one_of fun h ↦
    hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (h.trans (Nat.gcd_dvd_left _ _)))
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := psl2_elts hDi F h4
  constructor
  · rw [← hx, rPart_mul (orderOf_pos x).ne' hg0, hg1, mul_one]
    exact hB.rPart_le hp dvd_rfl
  · rw [← hy, rPart_mul (orderOf_pos y).ne' hg0, hg1, mul_one]
    exact hB.rPart_le hp dvd_rfl

/-- The bound for `|Inndiag T|` in the cyclic cases. -/
theorem low_cyclic (hS : Ext_Simple) (hDi : Ext_Dickson) (hCT : Ext_CyclicTori) (d : ValidLieTypeIndex)
    (hO : Ext_Orders) (hd : IsCyclicCase d.val) {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpc : p ≠ d.val.characteristic) (hB : PBound d.Group p k) :
    rPart p (inndiagOrder d.val) ≤ p ^ k := by
  haveI := finite_lie hO d
  obtain ⟨-, -, -, -, -, -, -, tg, -⟩ := Item3.textC_5
  obtain ⟨tg1, tg2, tg3⟩ := tg
  have cop : ∀ {w N M : ℕ}, ¬ p ∣ w → M ≠ 0 → rPart p (w ^ N * M) = rPart p M := by
    intro w N M h1 h2
    exact rPart_mul_left (fun h ↦ h1 (hp.dvd_of_dvd_pow h)) h2
  obtain ⟨d, hv⟩ := d
  have hr := (LieTypeIndex.inStandardRange_iff _).1 ((LieTypeIndex.valid_iff _).1 hv).1
  cases d with
  | A n q =>
    obtain rfl : n = 1 := hd
    have hq4 : 4 ≤ q.card := hr.2 rfl
    obtain ⟨F, i1, i2, hF, ⟨e⟩⟩ := iii_Link_A ⟨.A 1 q, hv⟩ 1 q rfl
    have h1 := psl2_bound hDi (hF ▸ hq4) hp hp2 hB e.symm.toMonoidHom e.symm.injective
    rw [hF] at h1
    have hpw : ¬ p ∣ q.card := by
      rw [q.card_def]; intro h
      exact hpc (by simpa using (Nat.prime_dvd_prime_iff_eq hp q.prime_p).1 (hp.dvd_of_dvd_pow h))
    have h2 : inndiagOrder (.A 1 q) = q.card ^ 1 * ((q.card - 1) * (q.card + 1)) := by
      have : q.card ^ 2 - 1 = (q.card - 1) * (q.card + 1) := by
        rw [mul_comm]; simpa using Nat.sq_sub_sq q.card 1
      simp only [inndiagOrder]
      rw [show 1 * (1 + 1) / 2 = 1 by norm_num, show 1 + 1 = 2 by norm_num, Finset.Icc_self,
        Finset.prod_singleton, this]
    change rPart p (inndiagOrder (.A 1 q)) ≤ p ^ k
    rw [h2, cop hpw (Nat.mul_ne_zero (by omega) (by omega))]
    refine rPart_two_coprime hp (by omega) (by omega) ?_ h1.1 h1.2
    exact not_both hp hp2 (by omega) (x := (q.card : ℤ) - 1) (y := (q.card : ℤ) + 1) (by omega)
      (by omega) (tg1 _)
  | suzuki m =>
    obtain ⟨hc, -⟩ := hCT ⟨.suzuki m, hv⟩ m
    have hc := hc rfl
    have hpw : ¬ p ∣ 2 ^ (2 * m + 1) := fun h ↦
      hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h))
    have h1 : 2 ^ (m + 1) ≤ 2 ^ (2 * m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h0 : 2 ≤ 2 ^ (2 * m + 1) := (Nat.pow_le_pow_right (by norm_num) (by omega) : 2 ^ 1 ≤ _)
    have g := tg2 m
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at g
    obtain ⟨⟨g1, g2⟩, g3, -⟩ := g
    have hb : ∀ c ∈ ({2 ^ (2 * m + 1) - 1, 2 ^ (2 * m + 1) + 2 ^ (m + 1) + 1,
      2 ^ (2 * m + 1) + 1 - 2 ^ (m + 1)} : Set ℕ), rPart p c ≤ p ^ k := fun c h ↦ by
      obtain ⟨x, hx⟩ := hc c h
      exact hB.rPart_le hp hx.symm.dvd
    have b1 := hb _ (.inl rfl)
    have b2 := hb _ (.inr (.inl rfl))
    have b3 := hb _ (.inr (.inr rfl))
    have hin : inndiagOrder (.suzuki m) = (2 ^ (2 * m + 1)) ^ 2 * ((2 ^ (2 * m + 1) - 1) *
        ((2 ^ (2 * m + 1) + 2 ^ (m + 1) + 1) * (2 ^ (2 * m + 1) + 1 - 2 ^ (m + 1)))) := by
      rw [← suzuki_factor]; simp only [inndiagOrder]; ring
    change rPart p (inndiagOrder (.suzuki m)) ≤ p ^ k
    have c1 : ((2 ^ (2 * m + 1) : ℕ) : ℤ) = 2 ^ (2 * m + 1) := by push_cast; rfl
    have c2 : ((2 ^ (m + 1) : ℕ) : ℤ) = 2 ^ (m + 1) := by push_cast; rfl
    rw [← c1] at g1 g2 g3
    rw [← c2] at g1 g2 g3
    rw [hin]
    clear hc hb hin c1 c2 tg1 tg2 tg3 hB
    generalize 2 ^ (2 * m + 1) = w at *
    generalize 2 ^ (m + 1) = r at *
    have n1 : w - 1 ≠ 0 := by omega
    have n2 : w + r + 1 ≠ 0 := by omega
    have n3 : w + 1 - r ≠ 0 := by omega
    rw [cop hpw (Nat.mul_ne_zero n1 (Nat.mul_ne_zero n2 n3))]
    have e1 : ((w - 1 : ℕ) : ℤ) = (w : ℤ) - 1 := by omega
    have e2 : ((w + r + 1 : ℕ) : ℤ) = (w : ℤ) + r + 1 := by omega
    have e3 : ((w + 1 - r : ℕ) : ℤ) = (w : ℤ) - r + 1 := by omega
    refine rPart_two_coprime hp n1 (Nat.mul_ne_zero n2 n3) (fun h ↦ ?_) b1
      (rPart_two_coprime hp n2 n3 (not_both hp hp2 n2 e2 e3 g3) b2 b3)
    rcases hp.dvd_mul.1 h.2 with h3 | h3
    · exact not_both hp hp2 n1 e1 e2 g1 ⟨h.1, h3⟩
    · exact not_both hp hp2 n1 e1 e3 g2 ⟨h.1, h3⟩
  | reeG2 m =>
    obtain ⟨-, hc, -⟩ := hCT ⟨.reeG2 m, hv⟩ m
    obtain ⟨hc, hj⟩ := hc rfl
    have hp3 : p ≠ 3 := by simpa using hpc
    have hpw : ¬ p ∣ 3 ^ (2 * m + 1) := fun h ↦
      hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 (hp.dvd_of_dvd_pow h))
    have h1 : 3 ^ (m + 1) ≤ 3 ^ (2 * m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h0 : 3 ^ 3 ≤ 3 ^ (2 * m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have g := tg3 m
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at g
    obtain ⟨⟨g1, g2, g3⟩, ⟨g4, g5⟩, g6, -⟩ := g
    have hb : ∀ c ∈ ({3 ^ (2 * m + 1) + 3 ^ (m + 1) + 1,
      3 ^ (2 * m + 1) + 1 - 3 ^ (m + 1)} : Set ℕ), rPart p c ≤ p ^ k := fun c h ↦ by
      obtain ⟨x, hx⟩ := hc c h
      exact hB.rPart_le hp hx.symm.dvd
    have b3 := hb _ (.inl rfl)
    have b4 := hb _ (.inr rfl)
    haveI := Fact.mk Nat.prime_three
    have hF : Nat.card (GaloisField 3 (2 * m + 1)) = 3 ^ (2 * m + 1) :=
      GaloisField.card _ _ (by omega)
    obtain ⟨j, hji⟩ := hj (GaloisField 3 (2 * m + 1)) hF
    obtain ⟨b1, b2⟩ := psl2_bound hDi (by rw [hF]; omega) hp hp2 hB
      (j.comp (MonoidHom.inr _ _)) (hji.comp fun a b h ↦ (Prod.ext_iff.1 h).2)
    rw [hF] at b1 b2
    have hin : inndiagOrder (.reeG2 m) = (3 ^ (2 * m + 1)) ^ 3 * ((3 ^ (2 * m + 1) - 1) *
        ((3 ^ (2 * m + 1) + 1) *
          ((3 ^ (2 * m + 1) + 3 ^ (m + 1) + 1) * (3 ^ (2 * m + 1) + 1 - 3 ^ (m + 1))))) := by
      rw [← reeG2_factor]; simp only [inndiagOrder]; ring
    change rPart p (inndiagOrder (.reeG2 m)) ≤ p ^ k
    have c1 : ((3 ^ (2 * m + 1) : ℕ) : ℤ) = 3 ^ (2 * m + 1) := by push_cast; rfl
    have c2 : ((3 ^ (m + 1) : ℕ) : ℤ) = 3 ^ (m + 1) := by push_cast; rfl
    rw [← c1] at g1 g2 g3 g4 g5 g6
    rw [← c2] at g2 g3 g5 g4 g6
    rw [hin]
    clear hc hj hF hji j hb hin c1 c2 tg1 tg2 tg3 hB
    generalize 3 ^ (2 * m + 1) = w at *
    generalize 3 ^ (m + 1) = r at *
    have n1 : w - 1 ≠ 0 := by omega
    have n2 : w + 1 ≠ 0 := by omega
    have n3 : w + r + 1 ≠ 0 := by omega
    have n4 : w + 1 - r ≠ 0 := by omega
    have n34 := Nat.mul_ne_zero n3 n4
    have n24 := Nat.mul_ne_zero n2 n34
    rw [cop hpw (Nat.mul_ne_zero n1 n24)]
    have e1 : ((w - 1 : ℕ) : ℤ) = (w : ℤ) - 1 := by omega
    have e2 : ((w + 1 : ℕ) : ℤ) = (w : ℤ) + 1 := by omega
    have e3 : ((w + r + 1 : ℕ) : ℤ) = (w : ℤ) + r + 1 := by omega
    have e4 : ((w + 1 - r : ℕ) : ℤ) = (w : ℤ) - r + 1 := by omega
    refine rPart_two_coprime hp n1 n24 (fun h ↦ ?_) b1 (rPart_two_coprime hp n2 n34 (fun h ↦ ?_) b2
      (rPart_two_coprime hp n3 n4 (not_both hp hp2 n3 e3 e4 g6) b3 b4))
    · rcases hp.dvd_mul.1 h.2 with h3 | h3
      · exact not_both hp hp2 n1 e1 e2 g1 ⟨h.1, h3⟩
      rcases hp.dvd_mul.1 h3 with h3 | h3
      · exact not_both hp hp2 n1 e1 e3 g2 ⟨h.1, h3⟩
      · exact not_both hp hp2 n1 e1 e4 g3 ⟨h.1, h3⟩
    · rcases hp.dvd_mul.1 h.2 with h3 | h3
      · exact not_both hp hp2 n2 e2 e3 g4 ⟨h.1, h3⟩
      · exact not_both hp hp2 n2 e2 e4 g5 ⟨h.1, h3⟩
  | _ => exact absurd hd id

end Kourovka.Blueprint.TD
