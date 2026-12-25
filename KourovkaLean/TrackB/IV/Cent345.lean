import KourovkaLean.TrackB.IV.SpFour
import KourovkaLean.TrackB.CentA
import KourovkaLean.TrackD.TorusS

/-!
# Part IV, sections 3 to 5: "Isolation" (`IV_345_centralizer`)
-/

namespace Kourovka.Blueprint.TB4

open Allowed Subgroup
open Matrix (SpecialLinearGroup)
open TD (TypeA qc qc_mul not_three_dvd_qc t1C_eq trinom_cast)
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

/-- `ord_t(Q) = 3` for the primes `t` of `(Q²+Q+1)/d`. -/
theorem ord_three_of {Q : ℤ} {t : ℕ} (ht : t.Prime) (h : t ∣ qc Q) :
    t ≠ 3 ∧ orderOf (Q : ZMod t) = 3 := by
  haveI := Fact.mk ht
  have h3 : t ≠ 3 := by rintro rfl; exact not_three_dvd_qc Q h
  have h1 : (t : ℤ) ∣ Q ^ 2 + Q + 1 := by
    rw [← trinom_cast, ← qc_mul]; exact Int.natCast_dvd_natCast.2 (h.mul_right _)
  have h2 : (Q : ZMod t) ^ 2 + Q + 1 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h1
    push_cast at this; exact this
  haveI := Fact.mk Nat.prime_three
  refine ⟨h3, orderOf_eq_prime (by linear_combination ((Q : ZMod t) - 1) * h2) fun h4 ↦ h3 ?_⟩
  rw [h4] at h2
  exact three_of (by linear_combination h2)

/-- `PSL(3,q)`, `PSU(3,q)`, any `q`. -/
theorem cent_three (hA : III_centralizers_A) {d : ValidLieTypeIndex} {q : PrimePower}
    (h : TypeA d.val 2 q) (hNS : NonabSimple d.Group) {t : ℕ} {x : d.Group} (ht : t.Prime)
    (htm : t ∣ t1C d.val) (hx : orderOf x = t) :
    IsCyclic (centralizer {x}) ∧ Nat.card (centralizer {x}) = t1C d.val ∧
      ∃ F₀ : ℕ, x ^ F₀ ^ 3 = x ∧
        ∀ g : d.Group, (∃ k : ℕ, g * x * g⁻¹ = x ^ k) → ∃ i < 3, g * x * g⁻¹ = x ^ F₀ ^ i := by
  haveI := hNS.1
  rw [t1C_eq h] at htm ⊢
  obtain ⟨ht3, hto⟩ := ord_three_of ht htm
  have hg : 0 < Nat.gcd 3 (ordBase d.val - 1).natAbs := Nat.gcd_pos_of_pos_left _ (by norm_num)
  have hqc : 0 < qc (ordBase d.val) := by
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    have := qc_mul (ordBase d.val)
    rw [h0, zero_mul] at this
    have h2 := trinom_cast (ordBase d.val)
    rw [← this] at h2
    push_cast at h2
    nlinarith [sq_nonneg (2 * ordBase d.val + 1)]
  have main : ∃ (H F : Type) (_ : Group H) (_ : Finite H) (_ : Field F) (_ : Finite F)
      (j : H →* SpecialLinearGroup (Fin 3) F) (_ : Function.Injective j)
      (_ : d.Group ≃* H ⧸ center H),
      (ordBase d.val = (q.p ^ q.exponent : ℕ) ∧ Nat.card F = q.p ^ q.exponent ∧ ∀ g, ∃ h, j h = g) ∨
      (ordBase d.val = -((q.p ^ q.exponent : ℕ) : ℤ) ∧ Nat.card F = (q.p ^ q.exponent) ^ 2 ∧
        ∃ J : Matrix (Fin 3) (Fin 3) F,
        IsUnit J.det ∧ ∀ g : SpecialLinearGroup (Fin 3) F, (∃ h, j h = g) ↔
          ((g : Matrix (Fin 3) (Fin 3) F).map (· ^ q.p ^ q.exponent)).transpose * J *
            (g : Matrix (Fin 3) (Fin 3) F) = J) := by
    rcases h with h | h
    · obtain ⟨F, i1, i2, hF, ⟨e⟩⟩ := iii_Link_A d 2 q h
      refine ⟨SpecialLinearGroup (Fin 3) F, F, inferInstance, inferInstance, i1, i2, MonoidHom.id _,
        Function.injective_id, e, .inl ⟨?_, by rw [hF, q.card_def], fun g ↦ ⟨g, rfl⟩⟩⟩
      rw [h, ← q.card_def]; rfl
    · obtain ⟨F, i1, i2, J, H, hF, hJ, hH, ⟨e⟩⟩ := iii_Link_twistedA d 2 q h
      refine ⟨H, F, inferInstance, inferInstance, i1, i2, H.subtype, H.subtype_injective, e,
        .inr ⟨?_, by rw [hF, q.card_def], J, hJ, fun g ↦ ?_⟩⟩
      · rw [h, ← q.card_def]; rfl
      · rw [← q.card_def, ← hH]
        exact ⟨fun ⟨h, hh⟩ ↦ hh ▸ h.2, fun h ↦ ⟨⟨g, h⟩, rfl⟩⟩
  obtain ⟨H, F, _, _, _, _, j, hj, e, hcase⟩ := main
  obtain ⟨-, F₀, h1, h2, W, h3, h4, h5⟩ := TD.torus_gen j hj e q.prime_p q.exponent_pos.ne' hcase
    hNS.2.2 ht ht3 hto hx
  rw [← qc_mul] at h5
  have h5 := Nat.le_of_mul_le_mul_right h5 hg
  -- the upper bound
  have h6 : Nat.card (centralizer {x}) ∣ qc (ordBase d.val) := by
    have h7 := (hA d 2 q h t x ht hx).1 hto
    rw [TD.diag_Q h, show ordBase d.val ^ (2 + 1) - 1 =
      (ordBase d.val - 1) * (ordBase d.val ^ 2 + ordBase d.val + 1) by ring, Int.natAbs_mul,
      ← qc_mul] at h7
    have h8 : (ordBase d.val - 1).natAbs ≠ 0 := by
      have := TD.ordBase_ne h (i := 1) le_rfl
      rw [pow_one] at this
      omega
    refine Nat.dvd_of_mul_dvd_mul_right (Nat.pos_of_ne_zero (mul_ne_zero h8 hg.ne')) ?_
    refine h7.trans (dvd_of_eq ?_)
    change _ * (_ * Nat.gcd (2 + 1) _) = _
    ring
  have h7 := Nat.le_of_dvd hqc h6
  have h8 : W = centralizer {x} := Subgroup.eq_of_le_of_card_ge h4 (h7.trans h5)
  have h9 := Subgroup.card_le_of_le h4
  exact ⟨h8 ▸ h3, by omega, F₀, h1, h2⟩

theorem iv_345_centralizer : IV_345_centralizer := by
  intro hO hS d hd
  have hNS := nonabSimple_lie hO hS d
  haveI := hNS.1
  obtain ⟨m1, mo, md, mc, -, ml⟩ := iv_m d.val (.inl hd)
  have hcS : Nat.card d.Group = lieOrder d.val := hO d
  rw [← hcS] at md mc
  -- cyclic of order `m`
  have hC : ∀ (t : ℕ) (x : d.Group), t.Prime → t ∣ ivM d.val → orderOf x = t →
      IsCyclic (centralizer {x}) ∧ Nat.card (centralizer {x}) = ivM d.val := by
    intro t x ht htm hx
    obtain ⟨dv, hv⟩ := d
    cases dv <;> simp only [InIVcl] at hd
    case A n q =>
      obtain ⟨rfl, -, -⟩ := hd
      obtain ⟨a, b, -⟩ := cent_three (d := ⟨.A 2 q, hv⟩) iii_centralizers_A (.inl rfl) hNS ht htm hx
      exact ⟨a, b⟩
    case twistedA n q =>
      obtain ⟨rfl, -, -⟩ := hd
      obtain ⟨a, b, -⟩ := cent_three (d := ⟨.twistedA 2 q, hv⟩) iii_centralizers_A (.inr rfl) hNS ht
        htm hx
      exact ⟨a, b⟩
    case B n q =>
      obtain ⟨rfl, hq, -⟩ := hd
      obtain ⟨a, b, -⟩ := sp4_cent hO ⟨.B 2 q, hv⟩ q rfl hq ht htm hx
      exact ⟨a, b⟩
  -- the normalizer
  have hN : ∀ (t : ℕ) (x : d.Group), t.Prime → t ∣ ivM d.val → orderOf x = t →
      Nat.card (normalizer (centralizer {x} : Set d.Group)) = ivC d.val * ivM d.val := by
    intro t x ht htm hx
    have hfree := ht_free hC ht htm hx
    have hsy := ht_sylow hC mc md ht htm hx ht htm
    have hidx := fun k ↦ ht_index (k := k) hC mc md ht htm hx
    obtain ⟨hcy, hc⟩ := hC t x ht htm hx
    obtain ⟨dv, hv⟩ := d
    cases dv <;> simp only [InIVcl] at hd
    case A n q =>
      obtain ⟨rfl, -, -⟩ := hd
      obtain ⟨-, -, F₀, h1, h2⟩ := cent_three (d := ⟨.A 2 q, hv⟩) iii_centralizers_A (.inl rfl) hNS ht
        htm hx
      exact TD.norm_three hNS ht hx hcy hc hfree h1 h2 hsy
    case twistedA n q =>
      obtain ⟨rfl, -, -⟩ := hd
      obtain ⟨-, -, F₀, h1, h2⟩ := cent_three (d := ⟨.twistedA 2 q, hv⟩) iii_centralizers_A (.inr rfl)
        hNS ht htm hx
      exact TD.norm_three hNS ht hx hcy hc hfree h1 h2 hsy
    case B n q =>
      obtain ⟨rfl, hq, h4⟩ := hd
      obtain ⟨-, -, h5⟩ := sp4_cent hO ⟨.B 2 q, hv⟩ q rfl hq ht htm hx
      change Nat.card (normalizer (centralizer {x} : Set (ValidLieTypeIndex.Group ⟨.B 2 q, hv⟩))) =
        4 * (q.card ^ 2 + 1)
      have hc' : Nat.card (centralizer {x}) = q.card ^ 2 + 1 := hc
      obtain ⟨k, hk⟩ : ∃ k, Nat.card (normalizer (centralizer {x} : Set
          (ValidLieTypeIndex.Group ⟨.B 2 q, hv⟩))) = k * (q.card ^ 2 + 1) := by
        have h6 := Subgroup.card_dvd_of_le (Subgroup.le_normalizer (H := centralizer {x}))
        rw [hc'] at h6
        obtain ⟨k, hk⟩ := h6
        exact ⟨k, by rw [hk, mul_comm]⟩
      have h7 : k ≤ 4 := by
        rw [hk] at h5; exact Nat.le_of_mul_le_mul_right h5 (by omega)
      have h8 : Nat.card (ValidLieTypeIndex.Group ⟨.B 2 q, hv⟩) / (q.card ^ 2 + 1) ≡ k [MOD t] :=
        hidx k hk
      -- `|S|/m = q⁴ (q²-1)² ≡ 4`
      obtain ⟨a, ha, -, -, -, ho⟩ := card_form (k := 2) hq h4
      have h9 : Nat.card (ValidLieTypeIndex.Group ⟨.B 2 q, hv⟩) / (q.card ^ 2 + 1) =
          (a + 1) ^ 4 * (a ^ 2 * (a + 2) ^ 2) := by
        rw [hcS]
        change lieOrder (.B 2 q) / _ = _
        rw [(data_B ha ho).2, ha, show (a + 1) ^ 2 + 1 = a ^ 2 + 2 * a + 2 by ring,
          Nat.mul_div_cancel _ (by positivity)]
      haveI := Fact.mk ht
      have htm' : t ∣ a ^ 2 + 2 * a + 2 := by
        have : t ∣ q.card ^ 2 + 1 := htm
        rwa [ha, show (a + 1) ^ 2 + 1 = a ^ 2 + 2 * a + 2 by ring] at this
      have h10 : (a + 1) ^ 4 * (a ^ 2 * (a + 2) ^ 2) ≡ 4 [MOD t] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        have h11 := cst htm'
        push_cast at h11 ⊢
        have e : ((a : ZMod t) + 1) ^ 2 = -1 := by linear_combination h11
        calc ((a : ZMod t) + 1) ^ 4 * (a ^ 2 * (a + 2) ^ 2) =
            (((a : ZMod t) + 1) ^ 2) ^ 2 * (((a : ZMod t) + 1) ^ 2 - 1) ^ 2 := by ring
          _ = 4 := by rw [e]; norm_num
      rw [h9] at h8
      have h12 : 4 ≡ k [MOD t] := h10.symm.trans h8
      have h13 : t ∣ 4 - k := (Nat.modEq_iff_dvd' h7).1 h12.symm
      have ht2 : t ≠ 2 := by
        rintro rfl
        obtain ⟨o2, -, -⟩ := odd_quad ho
        omega
      have ht3 : t ≠ 3 := by
        rintro rfl
        have h14 := Nat.mod_eq_zero_of_dvd htm'
        have h15 : a % 3 < 3 := Nat.mod_lt _ (by norm_num)
        rw [Nat.add_mod, Nat.add_mod (a ^ 2), Nat.pow_mod, Nat.mul_mod] at h14
        interval_cases a % 3 <;> omega
      have hk0 : k ≠ 0 := by
        rintro rfl; rw [zero_mul] at hk; exact Nat.card_pos.ne' hk
      have hk4 : k = 4 := by
        by_contra hne
        have h14 := Nat.le_of_dvd (by omega) h13
        have h15 := ht.two_le
        have h16 : t ≤ 3 := by omega
        interval_cases t <;> omega
      rw [hk, hk4]
  obtain ⟨t, ht, htm⟩ := Nat.exists_prime_and_dvd (by omega : ivM d.val ≠ 1)
  haveI := Fact.mk ht
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' t (htm.trans md)
  exact ⟨fun u x hu hum hx ↦ ⟨(hC u x hu hum hx).1, (hC u x hu hum hx).2, ht_free hC hu hum hx,
    hN u x hu hum hx⟩, ht_iso hC, ht_count hC mc md ht htm hx (hN t x ht htm hx)⟩

end Kourovka.Blueprint.TB4
