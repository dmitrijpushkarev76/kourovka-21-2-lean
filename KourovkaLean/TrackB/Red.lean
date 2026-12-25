import KourovkaLean.TrackB.AdjSmall
import KourovkaLean.TrackB.Unipotent
import KourovkaLean.TrackB.LemN2
import KourovkaLean.TrackB.Radical
import KourovkaLean.TrackB.Socle

/-!
# Vol. II, Part III, III.3, III.7, III.9: the radical and the socle
-/

namespace Kourovka.Blueprint

open Allowed Subgroup TauCeti

theorem not_solvable_three {S G : Type} [Group S] [Finite S] [Group G] (hG : Item4.InCl G S)
    {a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (da : a ∣ Nat.card S) (db : b ∣ Nat.card S) (dc : c ∣ Nat.card S)
    (nab : Nonadjacent S a b) (nac : Nonadjacent S a c) (nbc : Nonadjacent S b c) :
    ¬ Group.IsSolvable G := by
  haveI := InCl.finite hG
  intro h
  exact volII_partIII_L2 G h ⟨a, b, c, ⟨ha, hb, hc⟩, ⟨hab, hac, hbc⟩,
    ⟨hG.1 ▸ da, hG.1 ▸ db, hG.1 ▸ dc⟩, InCl.nonadjacent hG nab, InCl.nonadjacent hG nac,
    InCl.nonadjacent hG nbc⟩

theorem SelfCent.nonadj {S : Type} [Group S] [Finite S] {u : ℕ} (h : SelfCent S u) (hu : u.Prime)
    {a : ℕ} (ha : a.Prime) (hau : a ≠ u) : Nonadjacent S a u := by
  refine nonadj_of_cent ha hu fun x hx hd ↦ ?_
  rw [h x hx, Nat.card_zpowers, hx] at hd
  exact hau ((Nat.prime_dvd_prime_iff_eq ha hu).1 hd)

theorem two_dvd_S (hO : Ext_Orders) {d : ValidLieTypeIndex} (hc : d.val.characteristic = 2) :
    2 ∣ Nat.card d.Group := by
  rw [hO d]
  obtain ⟨m, h1, -⟩ := lieOrder_form d.val d.2
  rw [h1, hc]
  exact (dvd_pow_self 2 (Nat.mul_pos (fieldExponent_pos _) (lieN_pos _ d.2)).ne').mul_right _

/-- "G is nonsolvable." -/
theorem nonsolv (hO : Ext_Orders) (hS : Ext_Simple) (hZ : Ext_Zsigmondy) (d : ValidLieTypeIndex)
    (hd : InA d.val ∨ InB d.val) (G : Type) [Group G] (hG : Item4.InCl G d.Group) :
    ¬ Group.IsSolvable G := by
  haveI := finite_lie hO d
  have hd' : InA d.val ∨ InA' d.val ∨ InB d.val := hd.imp id .inr
  obtain ⟨a1, a2, a3, a4⟩ := iii_adjacency hO hS d hd'
  have h2 := two_dvd_S hO (inA_valid hd').2
  have case1 : ∀ u₁ u₂, IsU1 d.val u₁ → IsU2 d.val u₂ → ¬ EvenSp d.val → ¬ Group.IsSolvable G := by
    intro u₁ u₂ h1 h2' hE
    obtain ⟨b1, b2, b3⟩ := a1 u₁ h1
    obtain ⟨c1, c2, c3⟩ := a2 u₂ h2'
    obtain ⟨e1, e2, -⟩ := a3 u₁ u₂ h1 h2'
    exact not_solvable_three hG Nat.prime_two h1.1 h2'.1 (by omega) (by omega) e1 h2 b2 c2 b3 (c3 hE) e2
  obtain ⟨p1, p2⟩ := iii_primes_exist hZ d.val
  rcases hd with hd | hd
  · obtain ⟨u₁, u₂, h1, h2', -⟩ := p1 hd
    refine case1 u₁ u₂ h1 h2' ?_
    rintro ⟨n, q, h, -⟩
    rw [h] at hd; exact hd
  · obtain ⟨⟨u₁, h1, -⟩, ⟨u₂, h2', -⟩, h3⟩ := p2 hd
    by_cases hE : EvenSp d.val
    swap
    · exact case1 u₁ u₂ h1 h2' hE
    obtain ⟨n, q, hn, hev⟩ := hE
    by_cases h8 : n = 4 ∧ q.card = 2
    · obtain ⟨rfl, hq⟩ := h8
      obtain ⟨s1, s2, s3, s4, -⟩ := iii_adjacency_small hO hS d (.inr ⟨q, hn, hq⟩)
      obtain ⟨t1, t2, t3⟩ := s4 ⟨q, .inr (.inr hn)⟩
      have hu : smallU d.val = 17 := by rw [hn]; rfl
      rw [hu] at s1 s2 s3
      exact not_solvable_three hG (by norm_num : Nat.Prime 5) (by norm_num : Nat.Prime 7) s1
        (by norm_num) (by norm_num) (by norm_num) t1 t2 s2 t3
        (s3.nonadj s1 (by norm_num) (by norm_num)) (s3.nonadj s1 (by norm_num) (by norm_num))
    · obtain ⟨y, hy, -⟩ := h3 n q hn h8
      obtain ⟨b1, b2, b3⟩ := a1 u₁ h1
      obtain ⟨c1, c2, c3⟩ := a2 u₂ h2'
      obtain ⟨e1, e2, -⟩ := a3 u₁ u₂ h1 h2'
      obtain ⟨f1, f2, f3, f4⟩ := a4 y hy
      obtain ⟨_, _, _, hyp, _⟩ := id hy
      exact not_solvable_three hG h1.1 h2'.1 hyp e1 (f4 u₁ h1).1 (f3 u₂ h2').1.symm b2 c2 f2 e2
        (f4 u₁ h1).2.1 (f3 u₂ h2').2.symm

/-- L3 and L4 for the primes `u1`, `u2`. -/
theorem primes_soc (hO : Ext_Orders) (hS : Ext_Simple) (hZ : Ext_Zsigmondy)
    (hFT : Ext_FeitThompson) (hF : Ext_FrobeniusComplementTwo) (hCA : Ext_CA)
    (d : ValidLieTypeIndex) (hd : InA d.val ∨ InB d.val) (G : Type) [Group G]
    (hG : Item4.InCl G d.Group) : ∀ u, IsU1 d.val u ∨ (IsU2 d.val u ∧ ¬ EvenSp d.val) →
      TauCeti.IsAlmostSimple (Rbar G) ∧ u ∣ Nat.card (Soc G) ∧
        ¬ u ∣ Nat.card (solvableRadical G) := by
  haveI := finite_lie hO d
  have hd' : InA d.val ∨ InA' d.val ∨ InB d.val := hd.imp id .inr
  obtain ⟨a1, a2, -, -⟩ := iii_adjacency hO hS d hd'
  have hns := nonsolv hO hS hZ d hd G hG
  intro u hu
  have key : u.Prime ∧ 5 ≤ u ∧ u ∣ Nat.card d.Group ∧ Nonadjacent d.Group 2 u := by
    rcases hu with h | ⟨h, hE⟩
    · exact ⟨h.1, a1 u h⟩
    · exact ⟨h.1, (a2 u h).1, (a2 u h).2.1, (a2 u h).2.2 hE⟩
  obtain ⟨k1, k2, k3, k4⟩ := key
  haveI := Fact.mk Nat.prime_two
  obtain ⟨P⟩ : Nonempty (Sylow 2 d.Group) := inferInstance
  have h1 := iii_L3 hFT hF d.Group G hG u P k1 (by omega) k3 k4 (iii_twoExponent hO d hd' P) hns
  obtain ⟨h2, h3⟩ := iii_L4 hFT hCA d.Group G hG u k1 k2 k3 k4 h1 hns
  exact ⟨h2, h3, h1⟩

theorem iii_9_primes : III_9_primes := by
  intro hO hS hZ hFT hF hCA d hd G _ hG
  have h := primes_soc hO hS hZ hFT hF hCA d (.inr hd) G hG
  obtain ⟨-, p2⟩ := iii_primes_exist hZ d.val
  obtain ⟨⟨u₁, h1, -⟩, -⟩ := p2 hd
  exact ⟨nonsolv hO hS hZ d (.inr hd) G hG, (h u₁ (.inl h1)).1, fun u hu ↦ (h u hu).2⟩

/-- L5 for all factors at once: `ord_u(p)` divides the exponent of `p` in `|K|`. -/
theorem ord_dvd_val {G : Type} [Group G] [Finite G] {p u : ℕ} (hp : p.Prime) (hu : u.Prime)
    (hpu : p ≠ u) (huG : u ∣ Nat.card G) (huK : ¬ u ∣ Nat.card (solvableRadical G))
    (hn : Nonadjacent G p u) :
    orderOf (p : ZMod u) ∣ (Nat.card (solvableRadical G)).factorization p := by
  obtain ⟨h1, h2, -⟩ := solvableRadicalSpec G
  refine dvd_factorization_card _ G _ h1 h2 rfl p _ hp fun A B hA hB hBA hAK m hm ↦ ?_
  exact iii_L5 G p u hp hu hpu huG hn A B hA hB hBA
    (fun h ↦ huK (h.trans (Subgroup.card_dvd_of_le (hBA.trans hAK)))) m hm

theorem dvd_G_of_soc {G : Type} [Group G] [Finite G] : Nat.card (Soc G) ∣ Nat.card G := by
  refine (Subgroup.card_subgroup_dvd_card _).trans ?_
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (solvableRadical G)]
  exact dvd_mul_right _ _

/-- `|K|` is odd for the groups of Theorem A. -/
theorem K_odd (hO : Ext_Orders) (hS : Ext_Simple) (hZ : Ext_Zsigmondy)
    (hFT : Ext_FeitThompson) (hF : Ext_FrobeniusComplementTwo) (hCA : Ext_CA)
    (d : ValidLieTypeIndex) (hd : InA d.val) (G : Type) [Group G]
    (hG : Item4.InCl G d.Group) : ¬ 2 ∣ Nat.card (solvableRadical G) := by
  haveI := finite_lie hO d
  haveI := InCl.finite hG
  have h := primes_soc hO hS hZ hFT hF hCA d (.inl hd) G hG
  have hE : ¬ EvenSp d.val := by
    rintro ⟨n, q, h, -⟩; rw [h] at hd; exact hd
  obtain ⟨a1, a2, -, -⟩ := iii_adjacency hO hS d (.inl hd)
  obtain ⟨u₁, u₂, h1, h2, h3⟩ := (iii_primes_exist hZ d.val).1 hd
  obtain ⟨-, b1, c1⟩ := h u₁ (.inl h1)
  obtain ⟨-, b2, c2⟩ := h u₂ (.inr ⟨h2, hE⟩)
  have k1 := ord_dvd_val Nat.prime_two h1.1 (by have := (a1 _ h1).1; omega) (b1.trans dvd_G_of_soc) c1
    (InCl.nonadjacent hG (a1 _ h1).2.2)
  have k2 := ord_dvd_val Nat.prime_two h2.1 (by have := (a2 _ h2).1; omega) (b2.trans dvd_G_of_soc) c2
    (InCl.nonadjacent hG ((a2 _ h2).2.2 hE))
  have k3 := Nat.lcm_dvd k1 k2
  intro h2K
  have h4 : 1 ≤ (Nat.card (solvableRadical G)).factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization Nat.card_pos.ne').1 h2K
  have h5 := Nat.le_of_dvd h4 k3
  have h6 : (Nat.card (solvableRadical G)).factorization 2 ≤ (Nat.card d.Group).factorization 2 := by
    rw [← hG.1]
    exact (Nat.factorization_le_iff_dvd Nat.card_pos.ne' Nat.card_pos.ne').2
      (Subgroup.card_subgroup_dvd_card _) 2
  rw [hO d] at h6
  have h7 := (Nat.pow_lt_pow_iff_right (by norm_num)).1 h3
  push_cast at h5
  omega

theorem neg_one_three : ¬ (-1 : ZMod 3) = 1 := by decide

/-- The case `PSU_5(2)`, `r = 3`, of Proposition 1: `K = 1`. -/
theorem K_one_PSU {S G : Type} [Group S] [Finite S] [Group G] (hG : Item4.InCl G S)
    (hK2 : ¬ 2 ∣ Nat.card (solvableRadical G)) (hT : TauCeti.IsAlmostSimple (Rbar G)) {u₁ u₂ : ℕ}
    (hu1 : u₁.Prime) (hu2 : u₂.Prime) (h15 : 5 ≤ u₁)
    (h1T : u₁ ∣ Nat.card (Soc G)) (h2T : u₂ ∣ Nat.card (Soc G))
    (h1K : ¬ u₁ ∣ Nat.card (solvableRadical G)) (h2K : ¬ u₂ ∣ Nat.card (solvableRadical G))
    (hno : NoCommonNbr S u₁ u₂) (hn2 : Nonadjacent S 2 u₁)
    (hc2 : (Nat.card S).factorization 2 = 10) (hc3 : (Nat.card S).factorization 3 = 5)
    (hGL : ∀ r k : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → 1 ≤ k → r ^ k ≤ rPart r (Nat.card S) →
        rPart 2 (Nat.card (GL (Fin k) (ZMod r))) < rPart 2 (Nat.card S)) :
    solvableRadical G = ⊥ := by
  haveI := InCl.finite hG
  by_contra hK
  obtain ⟨-, hKs, -⟩ := solvableRadicalSpec G
  obtain ⟨V, hV, hVK⟩ := Subgroup.exists_isMinimalNormal_le hK
  haveI := hV.normal
  haveI := hKs
  haveI : Group.IsSolvable V := Group.isSolvable_of_isSolvable_injective (inclusion_injective hVK)
  obtain ⟨r, hr, k, ⟨e⟩⟩ := hV.exists_prime_mulEquiv_pi_zmod
  haveI := Fact.mk hr
  have hc : Nat.card V = r ^ k := by
    rw [Nat.card_congr e.toEquiv, Nat.card_fun]
    simp [Nat.card_congr Multiplicative.toAdd]
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · exact absurd (Subgroup.card_eq_one.1 (by simpa using hc)) hV.ne_bot
    · exact h
  have hrK : r ∣ Nat.card (solvableRadical G) :=
    ((dvd_pow_self r (by omega)).trans hc.symm.dvd).trans (Subgroup.card_dvd_of_le hVK)
  have hr2 : r ≠ 2 := by rintro rfl; exact hK2 hrK
  have hC : centralizer (V : Set G) ≤ solvableRadical G := by
    have key : ∀ u : ℕ, u.Prime → u ∣ Nat.card (Soc G) → ¬ u ∣ Nat.card (solvableRadical G) →
        Nonadjacent S r u → centralizer (V : Set G) ≤ solvableRadical G := by
      intro u hu huT huK hn g hg
      refine iii_centralizer G hT r u hr hu huT huK (InCl.nonadjacent hG hn) V ⊥ hV.normal
        inferInstance hV.ne_bot.bot_lt hVK k (by rw [relIndex_bot_left, hc]) g fun a ha ↦ ?_
      rw [Subgroup.mem_bot, mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
      exact (mem_centralizer_iff.1 hg a ha).symm
    rcases hno r hr (by rintro rfl; exact h1K hrK) (by rintro rfl; exact h2K hrK) with h | h
    · exact key u₁ hu1 h1T h1K h
    · exact key u₂ hu2 h2T h2K h
  obtain ⟨ρ, hρ⟩ := exists_hom_GL V e
  haveI := Fact.mk Nat.prime_two
  obtain ⟨P⟩ : Nonempty (Sylow 2 G) := inferInstance
  let σ := ρ.comp (P : Subgroup G).subtype
  have hinj : Function.Injective σ := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro x hx
    have hx1 : (x : G) ∈ solvableRadical G := hC (hρ ▸ hx)
    obtain ⟨j, hj⟩ := P.isPGroup' x
    have h3 : orderOf x ∣ 2 ^ j := orderOf_dvd_of_pow_eq_one hj
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h3
    rw [Subgroup.mem_bot, ← orderOf_eq_one_iff, hi]
    rcases Nat.eq_zero_or_pos i with rfl | h4
    · rfl
    · refine absurd ((dvd_pow_self 2 h4.ne').trans ?_) hK2
      rw [← hi, ← Subgroup.orderOf_coe, ← Subgroup.orderOf_mk _ hx1]
      exact orderOf_dvd_natCard _
  have hPc : Nat.card P = 2 ^ 10 := by rw [Sylow.card_eq_multiplicity, hG.1, ← hc2]
  have h5 : 2 ^ 10 ∣ Nat.card (GL (Fin k) (ZMod r)) := hPc ▸ Subgroup.card_dvd_of_injective _ hinj
  have h6 : 2 ^ 10 ≤ rPart 2 (Nat.card (GL (Fin k) (ZMod r))) :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (pow_ne_zero _ two_ne_zero))
      (pow_dvd_rPart Nat.prime_two Nat.card_pos.ne' h5)
  have hrk : r ^ k ≤ rPart r (Nat.card S) := by
    refine Nat.le_of_dvd (Nat.pos_of_ne_zero (pow_ne_zero _ hr.ne_zero))
      (pow_dvd_rPart hr Nat.card_pos.ne' ?_)
    rw [← hc, ← hG.1]
    exact V.card_subgroup_dvd_card
  by_cases hr3 : r = 3
  swap
  · refine absurd (hGL r k hr hr2 hr3 hk hrk) (not_lt.2 ?_)
    rw [show rPart 2 (Nat.card S) = 2 ^ 10 by rw [rPart, hc2]]; exact h6
  subst hr3
  have hk5 : k ≤ 5 := by
    rw [rPart, hc3] at hrk
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 hrk
  -- the image of `P` is a Sylow subgroup, so it contains `-1`
  have hfull : rPart 2 (Nat.card (GL (Fin k) (ZMod 3))) = 2 ^ 10 := by
    obtain ⟨g6, g5, g4, -⟩ := GL3
    have g := GL3small
    interval_cases k
    · rw [g.1] at h6; norm_num at h6
    · rw [g.2.1] at h6; norm_num at h6
    · rw [g.2.2] at h6; norm_num at h6
    · rw [g4] at h6; norm_num at h6
    · exact g5
  have hrange : Nat.card σ.range = 2 ^ 10 := by
    rw [← hPc]; exact (Nat.card_congr (Equiv.ofInjective _ hinj)).symm
  have hneg : (-1 : GL (Fin k) (ZMod 3)) ∈ σ.range := by
    let Z : Subgroup (GL (Fin k) (ZMod 3)) := σ.range ⊔ zpowers (-1)
    have hcen : ∀ g : GL (Fin k) (ZMod 3), Commute (-1 : GL (Fin k) (ZMod 3)) g := fun g ↦ by
      change -1 * g = g * -1
      rw [neg_one_mul, mul_neg_one]
    haveI hZn : (zpowers (-1 : GL (Fin k) (ZMod 3))).Normal := ⟨by
      rintro _ ⟨m, rfl⟩ g
      have : g * (-1 : GL (Fin k) (ZMod 3)) ^ m * g⁻¹ = (-1) ^ m := by
        rw [((hcen g).zpow_left m).symm.eq, mul_assoc, mul_inv_cancel, mul_one]
      simp only [this]
      exact zpow_mem (mem_zpowers _) m⟩
    have hp1 : IsPGroup 2 σ.range := IsPGroup.of_card hrange
    have hp2 : IsPGroup 2 (zpowers (-1 : GL (Fin k) (ZMod 3))) := by
      rintro ⟨_, m, rfl⟩
      refine ⟨1, Subtype.ext ?_⟩
      change ((-1 : GL (Fin k) (ZMod 3)) ^ m) ^ 2 ^ 1 = 1
      rw [pow_one, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
      simp
    have hp3 : IsPGroup 2 Z := hp1.to_sup_of_normal_right hp2
    obtain ⟨j, hj⟩ := IsPGroup.iff_card.1 hp3
    have h7 : 2 ^ j ∣ 2 ^ 10 := by
      rw [← hfull]
      exact pow_dvd_rPart Nat.prime_two Nat.card_pos.ne' (hj ▸ Subgroup.card_subgroup_dvd_card Z)
    have h8 : σ.range = Z := Subgroup.eq_of_le_of_card_ge le_sup_left (by
      rw [hj, hrange]; exact Nat.le_of_dvd (by norm_num) h7)
    rw [h8]
    exact (le_sup_right : zpowers (-1 : GL (Fin k) (ZMod 3)) ≤ Z) (mem_zpowers _)
  obtain ⟨g, hg⟩ := hneg
  haveI := Fact.mk hu1
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' u₁ (h1T.trans dvd_G_of_soc)
  have hy1 : orderOf (ρ y) = u₁ := by
    have h7 : orderOf (ρ y) ∣ u₁ := hy ▸ orderOf_map_dvd ρ y
    refine ((Nat.dvd_prime hu1).1 h7).resolve_left fun h8 ↦ h1K ?_
    have h9 : y ∈ solvableRadical G := hC (hρ ▸ (MonoidHom.mem_ker.2 (orderOf_eq_one_iff.1 h8)))
    rw [← hy, ← Subgroup.orderOf_mk y h9]
    exact orderOf_dvd_natCard _
  have hkne : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hm1 : orderOf (-1 : GL (Fin k) (ZMod 3)) = 2 := by
    refine orderOf_eq_prime (by simp) fun h ↦ ?_
    have h7 := congrArg (fun M : GL (Fin k) (ZMod 3) ↦ (M : Matrix (Fin k) (Fin k) (ZMod 3)) ⟨0, hk⟩ ⟨0, hk⟩) h
    simp at h7
    exact neg_one_three h7
  have h9 : orderOf (ρ ((g : G) * y)) = 2 * u₁ := by
    rw [map_mul]
    have h7 : ρ (g : G) = -1 := hg
    rw [h7, Commute.orderOf_mul_eq_mul_orderOf_of_coprime ?_ ?_, hm1, hy1]
    · change -1 * ρ y = ρ y * -1
      rw [neg_one_mul, mul_neg_one]
    · rw [hm1, hy1]; exact (Nat.coprime_primes Nat.prime_two hu1).2 (by omega)
  exact (InCl.nonadjacent hG hn2).not_dvd_orderOf ((g : G) * y) (h9 ▸ orderOf_map_dvd ρ _)

theorem isAlmostSimple_congr {X Y : Type} [Group X] [Group Y] (e : X ≃* Y)
    (h : TauCeti.IsAlmostSimple X) : TauCeti.IsAlmostSimple Y := by
  obtain ⟨S, i1, i2, h3, f, hf, hr⟩ := TauCeti.isAlmostSimple_iff.1 h
  refine TauCeti.isAlmostSimple_iff.2 ⟨S, i1, i2, h3, f.comp e.symm.toMonoidHom,
    hf.comp e.symm.injective, hr.trans ?_⟩
  rintro _ ⟨x, rfl⟩
  exact ⟨e x, by simp⟩

/-- `K = 1`: the groups `G/K` and `G` are the same. -/
noncomputable def rbarEquiv {G : Type} [Group G] (h : solvableRadical G = ⊥) [(solvableRadical G).Normal] :
    Rbar G ≃* G :=
  (QuotientGroup.quotientMulEquivOfEq h).trans QuotientGroup.quotientBot

theorem card_soc_eq {G : Type} [Group G] (h : solvableRadical G = ⊥) [(solvableRadical G).Normal] :
    Nat.card (Soc G) = Nat.card (Subgroup.socle G) := by
  rw [← Subgroup.map_socle (rbarEquiv h)]
  exact Nat.card_congr (Subgroup.equivMapOfInjective _ _ (rbarEquiv h).injective).toEquiv

theorem iii_Prop1 : III_Prop1 := by
  intro hO hS hZ hFT hF hCA d hd G _ hG
  haveI := finite_lie hO d
  haveI := InCl.finite hG
  have h := primes_soc hO hS hZ hFT hF hCA d (.inl hd) G hG
  have hE : ¬ EvenSp d.val := by
    rintro ⟨n, q, h, -⟩; rw [h] at hd; exact hd
  obtain ⟨a1, a2, a3, -⟩ := iii_adjacency hO hS d (.inl hd)
  obtain ⟨u₁, u₂, h1, h2, -⟩ := (iii_primes_exist hZ d.val).1 hd
  obtain ⟨b0, b1, c1⟩ := h u₁ (.inl h1)
  obtain ⟨-, b2, c2⟩ := h u₂ (.inr ⟨h2, hE⟩)
  have hodd := K_odd hO hS hZ hFT hF hCA d hd G hG
  have hK : solvableRadical G = ⊥ := by
    by_cases hex : ∃ q, d.val = .twistedA 4 q ∧ q.card = 2
    · obtain ⟨q, hq, hq2⟩ := hex
      have hc : Nat.card d.Group = 2 ^ 10 * 3 ^ 5 * 5 * 11 := by rw [hO d, hq, (order_PSU hq2).2]
      have hcv : ∀ r e m : ℕ, r.Prime → Nat.card d.Group = r ^ e * m → ¬ r ∣ m →
          (Nat.card d.Group).factorization r = e := by
        intro r e m hr h1 h2
        exact Nat.pow_right_injective hr.two_le (rPart_of hr h1 h2)
      refine K_one_PSU hG hodd b0 h1.1 h2.1 (a1 u₁ h1).1 b1 b2 c1 c2 (a3 u₁ u₂ h1 h2).2.2
        (a1 u₁ h1).2.2 (hcv 2 10 (3 ^ 5 * 5 * 11) Nat.prime_two (by rw [hc]; norm_num) (by norm_num))
        (hcv 3 5 (2 ^ 10 * 5 * 11) Nat.prime_three (by rw [hc]; norm_num) (by norm_num)) ?_
      intro r k hr hr2 hr3 hk hrk
      rw [hO d] at hrk ⊢
      exact iii_GL_bound.1 d.val (.inl hd) r k hr hr2 (fun h ↦ absurd h hr3) hk hrk
    · refine iii_L8 d.Group G hG hodd b0 u₁ u₂ h1.1 h2.1 b1 b2 c1 c2 (a3 u₁ u₂ h1 h2).2.2 ?_
      intro r k hr hr2 hk hrk
      rw [hO d] at hrk ⊢
      exact iii_GL_bound.1 d.val (.inl hd) r k hr hr2 (fun _ q hq hq2 ↦ hex ⟨q, hq, hq2⟩) hk hrk
  haveI := (solvableRadicalSpec G).1
  refine ⟨hK, isAlmostSimple_congr (rbarEquiv hK) b0, fun u hu ↦ ?_⟩
  rw [← card_soc_eq hK]
  exact (h u (hu.imp id fun h ↦ ⟨h, hE⟩)).2.1

end Kourovka.Blueprint
