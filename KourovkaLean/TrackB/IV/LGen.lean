import KourovkaLean.TrackB.IV.Nine
import KourovkaLean.TrackB.IV.PowerNum
import KourovkaLean.TrackB.IV.Six

/-!
# Part IV: "Normal nilpotent pi'-subgroups L are trivial", and the end of the proofs, from the
isolation of `π(m)`
-/

namespace Kourovka.Blueprint.TB4

open Allowed Subgroup
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

theorem hall_of (hO : Ext_Orders) {d : ValidLieTypeIndex} (hd : InIVcl d.val ∨ InIVex d.val)
    (hiso : PiIsolated d.Group (piOf (ivM d.val))) : HallIsolated d.Group (ivM d.val) := by
  obtain ⟨m1, mo, md, mc, -, -⟩ := iv_m d.val hd
  rw [← hO d] at md mc
  exact ⟨m1, mo, md, mc, hiso⟩

/-- `L` is trivial, or `|L| = 27` for `3D4(2)`. Only isolation and two nonadjacencies are used. -/
theorem L_gen (hO : Ext_Orders) (hS : Ext_Simple) (d : ValidLieTypeIndex)
    (hd : InIVcl d.val ∨ InIVex d.val) (hiso : PiIsolated d.Group (piOf (ivM d.val)))
    (h5 : ∀ q, d.val = .A 2 q → q.card = 4 → 5 ∣ Nat.card d.Group ∧ Nonadjacent d.Group 2 5)
    (hG2 : ∀ q, d.val = .G2 q → ∀ u : ℕ, u.Prime → u ≠ 3 → u ∣ q.card ^ 2 - q.card + 1 →
      Nonadjacent d.Group 2 u) (G : Type) [Group G] (hG : Item4.InCl G d.Group) (L : Subgroup G)
    (hL : L.Normal) (hLn : Group.IsNilpotent L) (hLm : (Nat.card L).Coprime (ivM d.val)) :
    L = ⊥ ∨ ((∃ q, d.val = .trialityD4 q ∧ q.card = 2) ∧ Nat.card L = 27) := by
  have hNS := nonabSimple_lie hO hS d
  haveI := hNS.1
  haveI := InCl.finite hG
  have hH := hall_of hO hd hiso
  have hS0 : Nat.card d.Group ≠ 0 := Nat.card_pos.ne'
  have hL0 : Nat.card L ≠ 0 := Nat.card_pos.ne'
  -- every prime divisor of `|L|` is the exception
  have key : ∀ r : ℕ, r.Prime → r ∣ Nat.card L → (∃ q, d.val = .trialityD4 q ∧ q.card = 2) ∧ r = 3 ∧
      (Nat.card L).factorization r = 3 := by
    intro r hr hrL
    haveI := Fact.mk hr
    obtain ⟨P⟩ : Nonempty (Sylow r L) := inferInstance
    have h14 := (Group.isNilpotent_of_finite_tfae (G := L)).out 1 4
    haveI hPn : (P : Subgroup L).Normal := h14.1 hLn r ‹_› P
    haveI := P.characteristic_of_normal hPn
    obtain ⟨k, hk⟩ : ∃ k, k = (Nat.card L).factorization r := ⟨_, rfl⟩
    have hk1 : 1 ≤ k := by rw [hk]; exact hr.factorization_pos_of_dvd hL0 hrL
    have hc : Nat.card ((P : Subgroup L).map L.subtype) = r ^ k := by
      rw [Subgroup.card_map_of_injective L.subtype_injective, P.card_eq_multiplicity, hk]
    have hrm : ¬ r ∣ ivM d.val := fun h ↦
      hr.one_lt.not_ge (Nat.le_of_dvd one_pos (hLm ▸ Nat.dvd_gcd hrL h))
    obtain ⟨h12, h12'⟩ := iv_12 d.Group G hNS hG r k _ hr inferInstance hc
    obtain ⟨e1, e2⟩ := h12 _ hH hrm
    obtain ⟨e2, -⟩ := e2 (by omega)
    rw [hO d] at e2
    rcases iv_L_num.1 d.val hd r k hr hrm hk1 e2 e1 with ⟨q, hq, h4, rfl, rfl⟩ | ⟨q, hq, h2, rfl, h3⟩ |
      ⟨q, hq, h3, rfl, rfl⟩
    · exfalso
      obtain ⟨a1, a2⟩ := h5 q hq h4
      have h6 := h12' 5 (by norm_num) (by norm_num) a2
      refine iv_L_num.2.1 (h6.of_dvd ?_)
      have := pow_dvd_rPart (r := 5) (k := 1) (by norm_num) hS0 (by simpa using a1)
      simpa using this
    · exact ⟨⟨q, hq, h2⟩, rfl, hk ▸ h3⟩
    · exfalso
      obtain ⟨hp, h4⟩ : q.p = 2 ∧ 4 ≤ q.card := by
        rcases hd with h | h <;> rw [hq] at h
        · exact h.elim
        · exact h
      obtain ⟨u, hu, hu3, hud, hno⟩ := iv_L_num.2.2 q hp h4 h3
      have hu2 : u ≠ 2 := by
        rintro rfl
        have h6 := Nat.mod_eq_zero_of_dvd hud
        obtain ⟨a, ha, -, -, -, ho⟩ := card_form (k := 2) hp h4
        rw [ha, tri_e] at h6
        obtain ⟨o2, -, -⟩ := odd_quad ho
        omega
      have h6 := h12' u hu hu2 (hG2 q hq u hu hu3 hud)
      refine hno (h6.of_dvd ?_)
      have huS : u ∣ Nat.card d.Group := by
        rw [hO d, hq]
        obtain ⟨a, ha, -⟩ := card_form (k := 2) hp h4
        rw [(data_G ha).2]
        rw [ha, tri_e] at hud
        exact (hud.mul_left _).mul_left _
      have := pow_dvd_rPart (r := u) (k := 1) hu hS0 (by simpa using huS)
      simpa using this
  by_cases hL1 : Nat.card L = 1
  · exact .inl (Subgroup.card_eq_one.1 hL1)
  right
  obtain ⟨r, hr, hrL⟩ := Nat.exists_prime_and_dvd hL1
  obtain ⟨h1, rfl, h3⟩ := key r hr hrL
  refine ⟨h1, ?_⟩
  have h4 := Nat.eq_prime_pow_of_unique_prime_dvd hL0 (fun {s} hs hsL ↦ (key s hs hsL).2.1)
  have h5' : (Nat.card L).primeFactorsList.length = 3 := by
    have h6 := congrArg (fun n ↦ n.factorization 3) h4
    simp only [Nat.prime_three.factorization_pow, Finsupp.single_eq_same] at h6
    omega
  rw [h4, h5']; norm_num

/-- (c) of (GK) with `N = 1`: `G` is almost simple. -/
theorem kegel_almost {G : Type} [Group G] [Finite G] {m : ℕ} {M : Subgroup G}
    (h : KegelC G m ⊥ M) : TauCeti.IsAlmostSimple G ∧ Subgroup.socle G = M := by
  obtain ⟨hNn, hM, -, -, -, hT, -, -, hcen, -⟩ := h
  have e : (↥M ⧸ (⊥ : Subgroup G).subgroupOf M) ≃* M :=
    (QuotientGroup.quotientMulEquivOfEq (by simp)).trans QuotientGroup.quotientBot
  have hT' := NonabSimple.congr e hT
  haveI := hT'.2.1
  haveI := hM
  have hC : centralizer (M : Set G) = ⊥ := by
    rw [eq_bot_iff]
    intro g hg
    refine hcen g fun a ha ↦ ?_
    rw [mem_bot, ← mem_centralizer_iff.1 hg a ha]; group
  have hS := Subgroup.socle_eq_of_centralizer_eq_bot hC
  refine ⟨TauCeti.isAlmostSimple_def.2 ⟨M, hM, hT'.2.1, fun h ↦ ?_, hC⟩, hS⟩
  obtain ⟨a, b, hab⟩ := hT'.2.2
  exact hab (h.is_comm.comm a b)

/-- Sections 8 to 10 from isolation and `L_gen`. -/
theorem ex_good (hC : Ext_CFSG) (hO : Ext_Orders) (hS : Ext_Simple) (hOut : Ext_Out)
    (hT : Ext_Thompson) (hGK : Ext_GruenbergKegel) (d : ValidLieTypeIndex) (hd : InIVex d.val)
    (hiso : PiIsolated d.Group (piOf (ivM d.val)))
    (hG2 : ∀ q, d.val = .G2 q → ∀ u : ℕ, u.Prime → u ≠ 3 → u ∣ q.card ^ 2 - q.card + 1 →
      Nonadjacent d.Group 2 u) : Good d.Group := by
  intro G _ hG
  have hNS := nonabSimple_lie hO hS d
  haveI := hNS.1
  haveI := InCl.finite hG
  obtain ⟨m1, mo, md, mc, me, ml⟩ := iv_m d.val (.inr hd)
  have hL := fun L h1 h2 h3 ↦ L_gen hO hS d (.inr hd) hiso
    (fun q hq _ ↦ by rw [hq] at hd; exact hd.elim) hG2 G hG L h1 h2 h3
  obtain ⟨N, M, hK⟩ := iv_13 hT hGK d.Group G hNS (by rw [hO d]; exact me) hG _
    (hall_of hO (.inr hd) hiso) (fun L h1 h2 h3 ↦ by
      rw [hO d]
      refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)).trans ml
      rcases hL L h1 h2 h3 with rfl | ⟨-, h⟩
      · rw [Subgroup.card_bot]; norm_num
      · exact h.le)
  have hN : N = ⊥ := by
    obtain ⟨n1, n2, n3, n4, n5, -⟩ := id hK
    rcases hL N n1 n4 n5 with h | ⟨⟨q, hq, h2⟩, h27⟩
    · exact h
    exfalso
    have hm13 : ivM d.val = 13 := by
      rw [hq]; change q.card ^ 4 - q.card ^ 2 + 1 = 13; rw [h2]; norm_num
    rw [hm13] at hK hiso
    refine iv_9_two G N M ?_ (TD.t1_4_isolated d.Group G hG _ hiso).1 hK h27
    rw [hG.1, hO d, hq, order_eq rfl, inndiagOrder, h2]
    norm_num
  subst hN
  exact iv_61 hC hO hS hOut d.val hd G (kegel_almost hK).1 (hG.1.trans (hO d))

end Kourovka.Blueprint.TB4
