import KourovkaLean.TrackF.ALin
import KourovkaLean.TrackF.SubL
import KourovkaLean.TrackF.OrthL
import KourovkaLean.TrackF.FFourL
import KourovkaLean.TrackF.FieldL
import KourovkaLean.TrackF.LSGen
import KourovkaLean.TrackF.LSMisc
import KourovkaLean.TrackB.LinkA
import KourovkaLean.TrackB.Aut
import KourovkaLean.TrackD.PSLGrp

/-!
# TEXT M, sections 3 to 5: `delta(T) ≥ degLow`, assembled

The statements `LS_twistedA`, `LS_radical`, `LS_25`, `LS_U4`, `LS_U6`, `LS_Sz8` are arguments here.
-/

namespace Kourovka.Blueprint.TF

open Allowed Subgroup Item4
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

theorem deg_orbit (hO : Ext_Orders) (hS : Ext_Simple) (hM : Ext_Multiplier) {ℓ : ℕ} [Fact ℓ.Prime]
    (d : ValidLieTypeIndex) {e c : ℕ} (hne : ℓ ≠ d.val.characteristic)
    (hx : ¬ IsExceptionalMultiplier d.val) (hB : OrbitBoundL ℓ d.Group d.val.characteristic c)
    (he : EmbedsPGLp ℓ d.Group e) : c ≤ e := by
  haveI := d.finite
  exact lS_O ℓ d.Group _ c e d.val.characteristic_prime hne.symm
    (perfect_of_simple (nonabSimple_lie hO hS d)) (fun X _ _ π h1 h2 h3 ↦ hM d hx X π h1 h2 h3) hB he

theorem deg_sub (hO : Ext_Orders) (hS : Ext_Simple) {ℓ : ℕ} [Fact ℓ.Prime] (d d' : ValidLieTypeIndex)
    {e : ℕ} (H : Subgroup d.Group) (hH : commutator H = ⊤) (hH' : Nonempty (H ⧸ center H ≃* d'.Group))
    (he : EmbedsPGLp ℓ d.Group e) : ∃ m ≤ e, EmbedsPGLp ℓ d'.Group m := by
  haveI := d.finite
  obtain ⟨m, hm, h⟩ := lS_23 ℓ d.Group d'.Group H e (nonabSimple_lie hO hS d') hH hH' he
  exact ⟨m, hm, (lS_1 ℓ d'.Group m (nonabSimple_lie hO hS d')).1 h⟩

/-- 2.5 for a subgroup of `T`. -/
theorem deg_rank (h25 : LS_25) {ℓ : ℕ} [Fact ℓ.Prime] {T : Type} [Group T] {e m k : ℕ} (hm : m.Prime)
    (hne : m ≠ ℓ) (he1 : 1 ≤ e) (he : EmbedsPGLp ℓ T e) (A : Subgroup T) (hA : ∀ x ∈ A, x ^ m = 1)
    (hc : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x) (hk : Nat.card A = m ^ k) :
    ∃ s, 2 * s ≤ k ∧ m ^ s * (k - 2 * s + 1) ≤ e := by
  obtain ⟨ψ, hψ⟩ := he
  refine h25 ℓ m k e (A.map ψ) hm hne he1 ?_ ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩; rw [← map_pow, hA x hx, map_one]
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; rw [← map_mul, hc x hx y hy, map_mul]
  · rw [← hk]; exact Nat.card_congr (A.equivMapOfInjective ψ hψ).symm.toEquiv

theorem orbit_A {ℓ : ℕ} [Fact ℓ.Prime] (d : ValidLieTypeIndex) (n : ℕ) (q : PrimePower)
    (h : d.val = .A n q) (hp : q.p ≠ ℓ) : OrbitBoundL ℓ d.Group q.p
      (if n = 1 then (q.card - 1) / Nat.gcd 2 (q.card - 1) else q.card ^ n - 1) := by
  have hn : 1 ≤ n := by
    have := d.property.1; rw [h, LieTypeIndex.inStandardRange_iff] at this; exact this.1
  obtain ⟨F, _, _, hF, ⟨e⟩⟩ := iii_Link_A d n q h
  haveI := TD.charP_of_card (F := F) q.prime_p (hF.trans q.card_def)
  have h1 := lS_A ℓ F q.p n q.prime_p hp hn
  rw [hF] at h1
  haveI := d.finite
  exact lS_O_mono ℓ _ _ e.symm.toMonoidHom _ _ e.symm.injective h1

theorem deg_A (hO : Ext_Orders) (hS : Ext_Simple) (hM : Ext_Multiplier) {ℓ : ℕ} [Fact ℓ.Prime]
    (d : ValidLieTypeIndex) (e n : ℕ) (q : PrimePower) (h : d.val = .A n q) (hp : ℓ ≠ q.p)
    (he : EmbedsPGLp ℓ d.Group e) : degLow d.val ≤ e := by
  rw [h]
  by_cases h1 : n = 2 ∧ q.card = 4
  · simp only [degLow]; rw [if_neg (by omega), if_pos h1]
    exact lS_21 ℓ d.Group e (nonabSimple_lie hO hS d) he
  · have h2 := orbit_A (ℓ := ℓ) d n q h hp.symm
    have h3 := deg_orbit hO hS hM d (by rw [h]; exact hp) (by rw [h]; exact h1)
      (by rw [h]; exact h2) he
    simp only [degLow]; rw [if_neg h1]; exact h3

theorem deg_twistedA (hU : LS_twistedA) (h25 : LS_25) (hU4 : LS_U4) (hU6 : LS_U6) (hO : Ext_Orders)
    (hS : Ext_Simple) (hM : Ext_Multiplier) {ℓ : ℕ} [Fact ℓ.Prime] (d : ValidLieTypeIndex) (e n : ℕ)
    (q : PrimePower) (h : d.val = .twistedA n q) (hp : ℓ ≠ q.p) (he : EmbedsPGLp ℓ d.Group e) :
    degLow d.val ≤ e := by
  have hs := nonabSimple_lie hO hS d
  have h2 := lS_21 ℓ d.Group e hs he
  -- the general case
  have gen : ∀ (d : ValidLieTypeIndex) (n e : ℕ), d.val = .twistedA n q →
      ¬ (n = 3 ∧ (q.card = 2 ∨ q.card = 3) ∨ n = 5 ∧ q.card = 2) → EmbedsPGLp ℓ d.Group e →
      (q.card - 1) * q.card ^ (n - 1) ≤ e := by
    intro d n e h hx he
    exact deg_orbit hO hS hM d (by rw [h]; exact hp) (by rw [h]; exact hx)
      (by rw [h]; exact hU ℓ d n q h hp.symm) he
  rw [h]
  simp only [degLow]
  split_ifs with h3 h4 h5
  · exact h2
  · obtain ⟨rfl, h4⟩ := h4
    obtain ⟨A, a1, a2, a3⟩ := hU4 d q h
    have hq3 : q.p = 3 := by
      have : q.p ∣ 3 := by rw [← h4, q.card_def]; exact dvd_pow_self _ q.exponent_pos.ne'
      exact (Nat.prime_dvd_prime_iff_eq q.prime_p Nat.prime_three).1 this
    obtain ⟨s, s1, s2⟩ := deg_rank h25 q.prime_p hp.symm (by omega) he A a1 a2
      (k := 4) (by rw [a3, h4, hq3])
    rw [hq3] at s2
    have s3 : s ≤ 2 := by omega
    interval_cases s <;> omega
  · obtain ⟨rfl, h5⟩ := h5
    have hv : (LieTypeIndex.twistedA 4 q).Valid := by
      refine ⟨(LieTypeIndex.inStandardRange_iff _).2 ⟨by norm_num, by norm_num⟩, ?_⟩
      rw [LieTypeIndex.isDuplicateRepresentative_iff]; exact not_false
    let d' : ValidLieTypeIndex := ⟨_, hv⟩
    obtain ⟨j, hj⟩ := hU6 d d' q h5 h rfl
    obtain ⟨ψ, hψ⟩ := he
    have := gen d' 4 e rfl (by omega) ⟨ψ.comp j, hψ.comp hj⟩
    rw [h5] at this; norm_num at this; exact this
  · exact gen d n e h (by omega) he

/-- `G/Z(G)` for isomorphic groups. -/
theorem center_quot_congr {G G' : Type} [Group G] [Group G'] (e : G ≃* G') :
    Nonempty (G ⧸ center G ≃* G' ⧸ center G') := by
  refine ⟨QuotientGroup.congr _ _ e ?_⟩
  ext x
  rw [mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_center_iff] at hy ⊢
    intro z
    obtain ⟨w, rfl⟩ := e.surjective z
    exact (map_mul e w y).symm.trans ((congrArg e (hy w)).trans (map_mul e y w))
  · intro hx
    refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
    rw [mem_center_iff] at hx ⊢
    intro w
    apply e.injective
    rw [map_mul, map_mul, e.apply_symm_apply]
    exact hx _

theorem psl_congr {F F' : Type} [Field F] [Field F'] [Finite F] [Finite F'] (n : ℕ)
    (h : Nat.card F = Nat.card F') : Nonempty (Matrix.ProjectiveSpecialLinearGroup (Fin n) F ≃*
      Matrix.ProjectiveSpecialLinearGroup (Fin n) F') := by
  haveI := Fintype.ofFinite F
  haveI := Fintype.ofFinite F'
  let r : F ≃+* F' := FiniteField.ringEquivOfCardEq (by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, h])
  exact center_quot_congr (Matrix.SpecialLinearGroup.mapEquiv _ r)

theorem gcd_two_pow {q n : ℕ} (hq : 1 < q) (hn : n ≠ 0) :
    Nat.gcd 2 (q ^ n - 1) = Nat.gcd 2 (q - 1) := by
  have h1 : 1 < q ^ n := Nat.one_lt_pow hn hq
  rcases Nat.even_or_odd q with h | h
  · have h2 : Even (q ^ n) := h.pow_of_ne_zero hn
    rw [Nat.even_iff] at h h2
    rw [Nat.Coprime.gcd_eq_one ((Nat.prime_two.coprime_iff_not_dvd).2 (by omega)),
      Nat.Coprime.gcd_eq_one ((Nat.prime_two.coprime_iff_not_dvd).2 (by omega))]
  · have h2 : Odd (q ^ n) := h.pow
    rw [Nat.odd_iff] at h h2
    rw [Nat.gcd_eq_left (by omega), Nat.gcd_eq_left (by omega)]

/-- 3.4: the bound from `PSL_2(w^n)`. -/
theorem deg_field (hO : Ext_Orders) (hS : Ext_Simple) (hM : Ext_Multiplier) {ℓ : ℕ} [Fact ℓ.Prime]
    (d : ValidLieTypeIndex) (e n : ℕ) (q : PrimePower)
    (h : d.val = .C n q ∨ (d.val = .B n q ∧ (n = 2 ∨ q.p = 2))) (hp : ℓ ≠ q.p)
    (he : EmbedsPGLp ℓ d.Group e) : (q.card ^ n - 1) / Nat.gcd 2 (q.card - 1) ≤ e := by
  have hq1 := q.isPrimePow_card.one_lt
  have hstd := d.property.1
  have hn : n ≠ 0 := by
    rcases h with h | ⟨h, -⟩ <;> rw [h, LieTypeIndex.inStandardRange_iff] at hstd
    · have : 3 ≤ n := hstd.1; omega
    · have : 2 ≤ n := hstd.1; omega
  have hch : d.val.characteristic = q.p := by rcases h with h | ⟨h, -⟩ <;> rw [h] <;> simp
  obtain ⟨E, _, _, hE, j, hj⟩ := lS_field hO d n q h
  haveI := TD.charP_of_card (F := E) q.prime_p (k := q.exponent * n)
    (by rw [hE, q.card_def, ← pow_mul])
  have h1 := lS_A ℓ E q.p 1 q.prime_p hp.symm le_rfl
  rw [if_pos rfl, hE, gcd_two_pow hq1 hn] at h1
  haveI := d.finite
  by_cases hx : IsExceptionalMultiplier d.val
  · -- `Sp_6(2)`: the multiplier of `PSL_2(8)`
    have hx' : n = 3 ∧ q.card = 2 := by
      rcases h with h | ⟨h, h2⟩
      · rw [h] at hx; exact absurd hx not_false
      · rw [h] at hx
        obtain ⟨rfl, h3 | h3⟩ := hx
        · exact ⟨rfl, h3⟩
        · exfalso
          have h4 : q.p ∣ 3 := by rw [← h3, q.card_def]; exact dvd_pow_self _ q.exponent_pos.ne'
          have h5 := (Nat.prime_dvd_prime_iff_eq q.prime_p Nat.prime_three).1 h4
          omega
    obtain ⟨rfl, hq2⟩ := hx'
    have hp2 : q.p = 2 := by
      have h4 : q.p ∣ 2 := by rw [← hq2, q.card_def]; exact dvd_pow_self _ q.exponent_pos.ne'
      exact (Nat.prime_dvd_prime_iff_eq q.prime_p Nat.prime_two).1 h4
    let q8 : PrimePower := ⟨2, 3, Nat.prime_two, by norm_num⟩
    have h8 : q8.card = 8 := by rw [q8.card_def]; norm_num [q8]
    have hv : (LieTypeIndex.A 1 q8).Valid := by
      refine ⟨(LieTypeIndex.inStandardRange_iff _).2 ⟨le_rfl, fun _ ↦ by omega⟩, ?_⟩
      rw [LieTypeIndex.isDuplicateRepresentative_iff]
      change ¬ ((1 = 1 ∧ (q8.card = 4 ∨ q8.card = 5 ∨ q8.card = 9)) ∨ _)
      omega
    let d' : ValidLieTypeIndex := ⟨_, hv⟩
    obtain ⟨F, _, _, hF, ⟨i⟩⟩ := iii_Link_A d' 1 q8 rfl
    obtain ⟨i'⟩ := psl_congr (F := F) (F' := E) 2 (by rw [hF, hE, h8, hq2]; norm_num)
    obtain ⟨ψ, hψ⟩ := he
    have := deg_A hO hS hM d' e 1 q8 rfl (by rw [hp2] at hp; exact hp)
      ⟨ψ.comp (j.comp (i.trans i').toMonoidHom), hψ.comp (hj.comp (i.trans i').injective)⟩
    have h9 : degLow d'.val = 7 := by
      change degLow (.A 1 q8) = 7
      simp only [degLow, if_true, h8]; decide
    rw [h9] at this
    rw [hq2]; norm_num; exact this
  · exact deg_orbit hO hS hM d (by rw [hch]; exact hp) hx
      (by rw [hch]; exact lS_O_mono ℓ _ _ j _ _ hj h1) he

theorem card_p {q : PrimePower} {r : ℕ} (hr : r.Prime) (h : q.card = r) : q.p = r :=
  (Nat.prime_dvd_prime_iff_eq q.prime_p hr).1 (by
    rw [← h, q.card_def]; exact dvd_pow_self _ q.exponent_pos.ne')

theorem deg_B (hR : LS_radical) (h25 : LS_25) (hO : Ext_Orders) (hS : Ext_Simple)
    (hQ : Ext_Quasisimple) (hM : Ext_Multiplier) {ℓ : ℕ} [Fact ℓ.Prime] (d : ValidLieTypeIndex)
    (e n : ℕ) (q : PrimePower) (h : d.val = .B n q) (hp : ℓ ≠ q.p) (he : EmbedsPGLp ℓ d.Group e) :
    degLow d.val ≤ e := by
  have h2 := lS_21 ℓ d.Group e (nonabSimple_lie hO hS d) he
  have hn : 2 ≤ n := by
    have := d.property.1; rw [h, LieTypeIndex.inStandardRange_iff] at this; exact this.1
  rw [h]
  simp only [degLow]
  split_ifs with h3 h4
  · exact deg_field hO hS hM d e n q (.inr ⟨h, h3⟩) hp he
  · obtain ⟨rfl, h4⟩ := h4
    have hp3 := card_p Nat.prime_three h4
    obtain ⟨A, a1, a2, a3⟩ := hR hQ d 3 5 q (.inl ⟨h, by omega, le_rfl, rfl⟩)
    obtain ⟨s, s1, s2⟩ := deg_rank h25 q.prime_p hp.symm (by omega) he A a1 a2
      (k := 5) (by rw [a3, h4, hp3])
    rw [hp3] at s2
    have s3 : s ≤ 2 := by omega
    interval_cases s <;> omega
  · push Not at h3
    exact deg_orbit hO hS hM d (by rw [h]; exact hp) (by
        rw [h]
        rintro ⟨rfl, h5 | h5⟩
        · exact h3.2 (card_p Nat.prime_two h5)
        · exact h4 ⟨rfl, h5⟩)
      (by rw [h]; exact orbit_B hQ d n q h (by omega) h3.2) he

theorem deg_D (hR : LS_radical) (h25 : LS_25) (hO : Ext_Orders) (hS : Ext_Simple)
    (hQ : Ext_Quasisimple) (hM : Ext_Multiplier) {ℓ : ℕ} [Fact ℓ.Prime] (d : ValidLieTypeIndex)
    (e n : ℕ) (q : PrimePower) (h : d.val = .D n q) (hp : ℓ ≠ q.p) (he : EmbedsPGLp ℓ d.Group e) :
    degLow d.val ≤ e := by
  have h2 := lS_21 ℓ d.Group e (nonabSimple_lie hO hS d) he
  rw [h]
  simp only [degLow]
  split_ifs with h4
  · obtain ⟨rfl, h4⟩ := h4
    have hp3 := card_p Nat.prime_two h4
    obtain ⟨A, a1, a2, a3⟩ := hR hQ d 4 6 q (.inr ⟨h, rfl⟩)
    obtain ⟨s, s1, s2⟩ := deg_rank h25 q.prime_p hp.symm (by omega) he A a1 a2
      (k := 6) (by rw [a3, h4, hp3])
    rw [hp3] at s2
    have s3 : s ≤ 3 := by omega
    interval_cases s <;> omega
  · exact deg_orbit hO hS hM d (by rw [h]; exact hp) (by rw [h]; exact h4)
      (by rw [h]; exact orbit_D hQ d n q h) he

theorem deg_twistedD (hO : Ext_Orders) (hS : Ext_Simple)
    (hQ : Ext_Quasisimple) (hM : Ext_Multiplier) {ℓ : ℕ} [Fact ℓ.Prime] (d : ValidLieTypeIndex)
    (e n : ℕ) (q : PrimePower) (h : d.val = .twistedD n q) (hp : ℓ ≠ q.p)
    (he : EmbedsPGLp ℓ d.Group e) : q.card ^ (2 * n - 4) ≤ e :=
  deg_orbit hO hS hM d (by rw [h]; exact hp) (by rw [h]; exact not_false)
    (by rw [h]; exact orbit_twistedD hQ d n q h) he

/-- Sections 3 to 5, from the six remaining statements. -/
theorem lS_degree_of (hU : LS_twistedA) (hR : LS_radical) (h25 : LS_25) (hU4 : LS_U4) (hU6 : LS_U6)
    (hSz : LS_Sz8) : LS_degree := by
  intro hO hS hQ hM hC hL hE ℓ _ d e hl2 hne he
  have hs := nonabSimple_lie hO hS d
  have hstd := d.property.1
  obtain ⟨⟨d₀, hv⟩, hd⟩ : ∃ d' : ValidLieTypeIndex, d = d' := ⟨d, rfl⟩
  have hval : d.val = d₀ := by rw [hd]
  rw [LieTypeIndex.inStandardRange_iff] at hstd
  -- a link of the list
  have link : ∀ d' : LieTypeIndex, ∀ hv' : d'.Valid, IsContainment d.val d' →
      ∃ m ≤ e, EmbedsPGLp ℓ (ValidLieTypeIndex.Group ⟨d', hv'⟩) m := fun d' hv' h ↦ by
    obtain ⟨H, h1, h2⟩ := hC.1 d ⟨d', hv'⟩ h
    exact deg_sub hO hS d ⟨d', hv'⟩ H h1 h2 he
  have orb := fun c hx hB ↦ deg_orbit (c := c) hO hS hM d hne hx hB he
  cases d₀ with
  | A n q => exact deg_A hO hS hM d e n q hval (by rw [hval] at hne; exact hne) he
  | twistedA n q =>
    exact deg_twistedA hU h25 hU4 hU6 hO hS hM d e n q hval (by rw [hval] at hne; exact hne) he
  | B n q => exact deg_B hR h25 hO hS hQ hM d e n q hval (by rw [hval] at hne; exact hne) he
  | D n q => exact deg_D hR h25 hO hS hQ hM d e n q hval (by rw [hval] at hne; exact hne) he
  | twistedD n q =>
    rw [hval]; exact deg_twistedD hO hS hQ hM d e n q hval (by rw [hval] at hne; exact hne) he
  | C n q =>
    have h1 := deg_field hO hS hM d e n q (.inl hval) (by rw [hval] at hne; exact hne) he
    rw [hval] at hstd ⊢
    have hp2 : q.p ≠ 2 := hstd.2
    have ho : Odd q.card := by rw [q.card_def]; exact (q.prime_p.odd_of_ne_two hp2).pow
    have h2 : 2 ∣ q.card - 1 := by obtain ⟨m, hm⟩ := ho; omega
    rw [Nat.gcd_eq_left h2] at h1
    exact h1
  | G2 q =>
    rw [hval] at hne hstd orb link ⊢
    have hp : ℓ ≠ q.p := hne
    simp only [degLow]
    split_ifs with h4
    · have hv' : (LieTypeIndex.twistedA 2 q).Valid := by
        refine ⟨(LieTypeIndex.inStandardRange_iff _).2 ⟨le_rfl, fun _ ↦ hstd⟩, ?_⟩
        rw [LieTypeIndex.isDuplicateRepresentative_iff]; exact not_false
      obtain ⟨m, hm, h⟩ := link (.twistedA 2 q) hv' ⟨rfl, rfl⟩
      have h1 := deg_twistedA hU h25 hU4 hU6 hO hS hM ⟨_, hv'⟩ m 2 q rfl hp h
      change degLow (.twistedA 2 q) ≤ m at h1
      simp only [degLow, h4] at h1
      norm_num at h1
      omega
    · by_cases h3 : q.card = 3
      · have hv' : (LieTypeIndex.A 2 q).Valid := by
          refine ⟨(LieTypeIndex.inStandardRange_iff _).2 ⟨by norm_num, by norm_num⟩, ?_⟩
          rw [LieTypeIndex.isDuplicateRepresentative_iff]
          change ¬ ((2 = 1 ∧ _) ∨ (2 = 2 ∧ q.card = 2) ∨ (2 = 3 ∧ q.card = 2))
          omega
        obtain ⟨m, hm, h⟩ := link (.A 2 q) hv' ⟨rfl, rfl⟩
        have h1 := deg_A hO hS hM ⟨_, hv'⟩ m 2 q rfl hp h
        change degLow (.A 2 q) ≤ m at h1
        simp only [degLow, h3] at h1
        norm_num at h1
        rw [h3]; omega
      · exact orb _ (by rintro (h | h) <;> [exact h3 h; exact h4 h])
          (orbitBound_G2L hC d q hval hp.symm)
  | F4 q =>
    have hB := orbit_F4 (ℓ := ℓ) hQ d q hval
    rw [hval] at hne orb link ⊢
    have hp : ℓ ≠ q.p := hne
    simp only [degLow]
    by_cases h2 : q.card = 2
    · have hp2 := card_p Nat.prime_two h2
      rw [if_neg (by omega), if_pos h2]
      have hv' : (LieTypeIndex.B 4 q).Valid := by
        refine ⟨(LieTypeIndex.inStandardRange_iff _).2 ⟨by norm_num, by norm_num⟩, ?_⟩
        rw [LieTypeIndex.isDuplicateRepresentative_iff]
        change ¬ (4 = 2 ∧ _); omega
      obtain ⟨m, hm, h⟩ := link (.B 4 q) hv' ⟨rfl, rfl, .inr h2⟩
      have h1 := deg_field hO hS hM ⟨_, hv'⟩ m 4 q (.inr ⟨rfl, .inr hp2⟩) hp h
      rw [h2] at h1; norm_num at h1; omega
    · have h1 := orb _ (by exact h2) hB
      by_cases hp2 : q.p = 2
      · rw [if_pos hp2] at h1; rw [if_neg (by omega), if_neg h2]; exact h1
      · rw [if_neg hp2] at h1; rw [if_pos hp2]; exact h1
  | E6 q => 
    have hB := orbit_E6 (ℓ := ℓ) hQ d q hval
    rw [hval] at orb ⊢
    exact orb _ not_false hB
  | E7 q =>
    have hB := orbit_E7 (ℓ := ℓ) hQ d q hval
    rw [hval] at orb ⊢
    exact orb _ not_false hB
  | E8 q =>
    have hB := orbit_E8 (ℓ := ℓ) hQ d q hval
    rw [hval] at orb ⊢
    exact orb _ not_false hB
  | twistedE6 q =>
    rw [hval] at hne link ⊢
    have hv' : (LieTypeIndex.twistedD 5 q).Valid := by
      refine ⟨(LieTypeIndex.inStandardRange_iff _).2 (by change 4 ≤ 5; norm_num), ?_⟩
      rw [LieTypeIndex.isDuplicateRepresentative_iff]; exact not_false
    obtain ⟨m, hm, h⟩ := link (.twistedD 5 q) hv' ⟨rfl, rfl⟩
    exact (deg_twistedD hO hS hQ hM ⟨_, hv'⟩ m 5 q rfl hne h).trans hm
  | trialityD4 q =>
    obtain ⟨m, hm, h⟩ := (lS_1 ℓ d.Group e hs).2 he
    have h1 := (hL d ℓ m hne h).1 q hval
    rw [hval]; exact h1.trans hm
  | reeG2 k =>
    obtain ⟨m, hm, h⟩ := (lS_1 ℓ d.Group e hs).2 he
    have h1 := (hL d ℓ m hne h).2 k hval
    rw [hval]; exact h1.trans hm
  | suzuki k =>
    rw [hval]
    simp only [degLow]
    split_ifs with h1
    · subst h1; exact hSz hE ℓ d e hl2 hval he
    · have hB := lS_suzuki hE ℓ d k hl2 hval
      rw [hval] at orb
      exact orb _ h1 hB
  | reeF4 k =>
    rw [hval] at hne link ⊢
    let q : PrimePower := ⟨2, 2 * k + 1, Nat.prime_two, by omega⟩
    have hqc : q.card = 2 ^ (2 * k + 1) := q.card_def
    have hk : 1 ≤ k := by rw [hval] at hstd; exact hstd
    have h8 : 2 ^ 3 ≤ q.card := by rw [hqc]; exact Nat.pow_le_pow_right two_pos (by omega)
    have hv' : (LieTypeIndex.B 2 q).Valid := by
      refine ⟨(LieTypeIndex.inStandardRange_iff _).2 ⟨le_rfl, by omega⟩, ?_⟩
      rw [LieTypeIndex.isDuplicateRepresentative_iff]
      change ¬ (2 = 2 ∧ q.card = 3); omega
    obtain ⟨m, hm, h⟩ := link (.B 2 q) hv' ⟨rfl, hqc⟩
    have h1 := deg_field hO hS hM ⟨_, hv'⟩ m 2 q (.inr ⟨rfl, .inl rfl⟩) hl2 h
    have h2 : Nat.gcd 2 (q.card - 1) = 1 := by
      refine (Nat.prime_two.coprime_iff_not_dvd).2 ?_
      have : 2 ∣ q.card := by rw [hqc]; exact dvd_pow_self 2 (by omega)
      omega
    rw [h2, Nat.div_one, hqc] at h1
    exact h1.trans hm
  | tits =>
    rw [hval] at link ⊢
    change 8 ≤ e
    by_cases h3 : ℓ = 3
    · let q : PrimePower := ⟨5, 2, by norm_num, by norm_num⟩
      have hqc : q.card = 25 := by rw [q.card_def]; norm_num [q]
      have hv' : (LieTypeIndex.A 1 q).Valid := by
        refine ⟨(LieTypeIndex.inStandardRange_iff _).2 ⟨le_rfl, fun _ ↦ by omega⟩, ?_⟩
        rw [LieTypeIndex.isDuplicateRepresentative_iff]
        change ¬ ((1 = 1 ∧ (q.card = 4 ∨ q.card = 5 ∨ q.card = 9)) ∨ _)
        omega
      obtain ⟨m, hm, h⟩ := link (.A 1 q) hv' (.inr ⟨rfl, hqc⟩)
      have h1 := deg_A hO hS hM ⟨_, hv'⟩ m 1 q rfl (by rw [h3]; change 3 ≠ 5; norm_num) h
      change degLow (.A 1 q) ≤ m at h1
      simp only [degLow, hqc] at h1
      norm_num at h1
      omega
    · let q : PrimePower := ⟨3, 1, by norm_num, by norm_num⟩
      have hqc : q.card = 3 := by rw [q.card_def]; norm_num [q]
      have hv' : (LieTypeIndex.A 2 q).Valid := by
        refine ⟨(LieTypeIndex.inStandardRange_iff _).2 ⟨by norm_num, by norm_num⟩, ?_⟩
        rw [LieTypeIndex.isDuplicateRepresentative_iff]
        change ¬ ((2 = 1 ∧ _) ∨ (2 = 2 ∧ q.card = 2) ∨ (2 = 3 ∧ q.card = 2))
        omega
      obtain ⟨m, hm, h⟩ := link (.A 2 q) hv' (.inl ⟨rfl, hqc⟩)
      have h1 := deg_A hO hS hM ⟨_, hv'⟩ m 2 q rfl h3 h
      change degLow (.A 2 q) ≤ m at h1
      simp only [degLow, hqc] at h1
      norm_num at h1
      omega

end Kourovka.Blueprint.TF
