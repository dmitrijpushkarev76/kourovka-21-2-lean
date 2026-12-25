import KourovkaLean.TrackE.ISFacts
import KourovkaLean.TrackD.PSLGrp

/-!
# TEXTS F and H: the steps from `p ∤ |K|` to "`T` is of Lie type in characteristic `p`", for `IsCl`

The proofs are those of TEXT C for the four families `IsCl d n`. The statements `C_51`, `C_52`, `C_53`,
`C_53_low`, `C_40` of TEXT C are arguments.
-/

namespace Kourovka.Blueprint.TrackE

open Allowed Subgroup TD
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

theorem IsCl.ne_tits {d : LieTypeIndex} {n : ℕ} (h : IsCl d n) : d ≠ .tits := by
  obtain ⟨-, q, -, rfl | rfl | rfl | rfl⟩ := h <;> simp

theorem IsCl.topM_ge {d : LieTypeIndex} {n : ℕ} (h : IsCl d n) : n * (n - 1) ≤ topM d := by
  obtain ⟨-, q, -, rfl | rfl | rfl | rfl⟩ := h <;> simp only [topM]
  · rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  · rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  · exact le_rfl
  · exact le_rfl

theorem IsCl.e_ge {d : LieTypeIndex} {n : ℕ} (h : IsCl d n) :
    n * (n - 1) ≤ d.fieldExponent * topM d :=
  (IsCl.topM_ge h).trans (Nat.le_mul_of_pos_left _ d.fieldExponent_pos)

/-- `|S| = p^{fM} m`, `p ∤ m`. -/
theorem IsCl.form {d : ValidLieTypeIndex} {n : ℕ} (h : IsCl d.val n) :
    ∃ m, lieOrder d.val = d.val.characteristic ^ (d.val.fieldExponent * topM d.val) * m ∧
      ¬ d.val.characteristic ∣ m := by
  rw [topM_eq _ (IsCl.ne_tits h)]; exact order_form d.val d.2.1

/-- The bound (0.2): with `p^c` the least power `≥ D_nat`, `c ≤ n`; and `c ≤ 2` for `n = 4`. -/
theorem IsCl.clog_le (hO : Ext_Orders) (hS : Ext_Simple) {d : ValidLieTypeIndex} {n : ℕ}
    (h : IsCl d.val n) :
    Nat.clog d.val.characteristic (natDim d.val n) ≤ n ∧
      (n = 4 → Nat.clog d.val.characteristic (natDim d.val n) ≤ 2) := by
  have h1 := (cl_p_elements hO hS d n h).2
  set c := Nat.clog d.val.characteristic (natDim d.val n)
  have h2 := (natDim_le d.val n).2
  have hp3 : 3 ≤ d.val.characteristic := by
    have := d.val.characteristic_prime.two_le; have := (IsCl.char_ne h); omega
  have h3 := (Nat.pow_le_pow_left hp3 (c - 1)).trans_lt h1
  have h4 : c - 1 ≤ 3 ^ (c - 1) ∧ 2 * (c - 1) < 3 ^ (c - 1) := by
    have key : ∀ b : ℕ, 2 * b < 3 ^ b := fun b ↦ by
      induction b with
      | zero => norm_num
      | succ b ih => rw [pow_succ]; omega
    exact ⟨by have := key (c - 1); omega, key _⟩
  refine ⟨by omega, fun hn ↦ ?_⟩
  by_contra h5
  have : 3 ^ 2 ≤ 3 ^ (c - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

section
variable {G : Type} [Group G]

/-- The `p`-part of `|S|` divides `|G/K|`. -/
theorem pdvd (hO : Ext_Orders) {d : ValidLieTypeIndex} {n : ℕ} (h : IsCl d.val n)
    (hG : InOmega G d.Group) (hpK : ¬ d.val.characteristic ∣ Nat.card (solvableRadical G)) :
    d.val.characteristic ^ (d.val.fieldExponent * topM d.val) ∣ Nat.card (Rbar G) := by
  refine (Nat.Coprime.pow_left _
    (d.val.characteristic_prime.coprime_iff_not_dvd.2 hpK)).dvd_of_dvd_mul_right ?_
  obtain ⟨m, hm, -⟩ := (IsCl.form h)
  rw [card_Rbar, hG.1, hO d, hm]
  exact dvd_mul_right _ _

theorem card_Rbar_dvd (hO : Ext_Orders) {d : ValidLieTypeIndex} (hG : InOmega G d.Group) :
    Nat.card (Rbar G) ∣ lieOrder d.val := by
  rw [← hO d, ← hG.1]; exact ⟨_, (card_Rbar G).symm⟩

/-- Orders of `p`-elements of `G/K`. -/
theorem pbound (hO : Ext_Orders) (hS : Ext_Simple) {d : ValidLieTypeIndex} {n : ℕ}
    (h : IsCl d.val n) (hG : InOmega G d.Group) (x : Rbar G)
    (hx : IsPiElt {d.val.characteristic} x) :
    orderOf x ∣ d.val.characteristic ^ Nat.clog d.val.characteristic (natDim d.val n) := by
  haveI := finite_lie hO d
  haveI := hG.finite
  have hp := d.val.characteristic_prime
  have hk : orderOf x = d.val.characteristic ^ (orderOf x).primeFactorsList.length :=
    Nat.eq_prime_pow_of_unique_prime_dvd (orderOf_pos x).ne' fun {r} hr h1 ↦ hx r hr h1
  obtain ⟨y, j, hy, hyj⟩ := lift_pow (QuotientGroup.mk' (solvableRadical G)) hp
    (QuotientGroup.mk'_surjective _) (x := x) (k := _) (by rw [← hk, pow_orderOf_eq_one])
  obtain ⟨s, hs⟩ := hG.2 y
  have h1 := (cl_p_elements hO hS d n h).1 s fun r hr h2 ↦ by
    rw [hs] at h2
    exact (Nat.prime_dvd_prime_iff_eq hr hp).1
      (hr.dvd_of_dvd_pow (h2.trans (orderOf_dvd_of_pow_eq_one hyj)))
  rw [← hy]
  exact (orderOf_map_dvd _ y).trans (hs ▸ h1)

/-- TEXT H, Step 3, TEXT F, (4.1): a prime `u ≁ p` does not divide `|K|`, if `p ∤ |K|`. -/
theorem ndvd_K (hO : Ext_Orders) (hS : Ext_Simple) {d : ValidLieTypeIndex} {n : ℕ}
    (h : IsCl d.val n) (hG : InOmega G d.Group)
    (hpK : ¬ d.val.characteristic ∣ Nat.card (solvableRadical G)) {u : ℕ} (hu : u.Prime)
    (hup : u ≠ d.val.characteristic) (hn : Nonadjacent d.Group d.val.characteristic u) :
    ¬ u ∣ Nat.card (solvableRadical G) := by
  intro huK
  haveI := finite_lie hO d
  haveI := hG.finite
  have hp := d.val.characteristic_prime
  haveI := Fact.mk hu
  haveI := Fact.mk hp
  obtain ⟨g, hg⟩ := Item4.lemmaF (IsCl.char_ne h) hup (solvableRadical G) hpK huK (hG.nonadjacent hn)
  obtain ⟨y, hy⟩ := hG.2 g
  rw [← hy] at hg
  have h1 := (cl_p_elements hO hS d n h).1 y fun r hr h2 ↦ by
    rw [hg] at h2; exact (Nat.prime_dvd_prime_iff_eq hr hp).1 (hr.dvd_of_dvd_pow h2)
  rw [hg] at h1
  have h2 := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 h1
  obtain ⟨m, hm, -⟩ := (IsCl.form h)
  have h3 : d.val.fieldExponent * topM d.val ≤ (Nat.card G).factorization d.val.characteristic := by
    refine (hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').1 ?_
    rw [hG.1, hO d, hm]; exact dvd_mul_right _ _
  have h4 := (IsCl.clog_le hO hS h).1
  have h5 := (IsCl.e_ge h)
  have h6 : n * 2 ≤ n * (n - 1) := Nat.mul_le_mul_left _ (by have := h.1; omega)
  have := h.1
  omega

/-- TEXT H, Step 4, TEXT F, (4.2). -/
theorem almost (hO : Ext_Orders) (hS : Ext_Simple) (hFT : Ext_FeitThompson) (hCA : Ext_CA)
    {d : ValidLieTypeIndex} {n : ℕ} (h : IsCl d.val n) (hG : InOmega G d.Group)
    (hpK : ¬ d.val.characteristic ∣ Nat.card (solvableRadical G)) {u : ℕ} (hu : u.Prime)
    (h5 : 5 ≤ u) (hup : u ≠ d.val.characteristic) (huS : u ∣ lieOrder d.val)
    (hn : Nonadjacent d.Group d.val.characteristic u) (hn2 : Nonadjacent d.Group 2 u) :
    TauCeti.IsAlmostSimple (Rbar G) ∧ u ∣ Nat.card (Soc G) := by
  haveI := finite_lie hO d
  haveI := hG.finite
  refine L4_aux hFT hCA (Rbar G) (solvableRadical_Rbar G) u hu h5 ?_ ((hG.nonadjacent hn2).quotient _)
  refine (hu.dvd_mul.1 ?_).resolve_right (ndvd_K hO hS h hG hpK hu hup hn)
  rw [card_Rbar, hG.1, hO d]; exact huS

/-- TEXT H, Step 5, TEXT F, (4.3), from the numbers of TEXT C, section 5. -/
theorem lie_char_p (c51 : C_51) (c52 : C_52) (c53 : C_53) (c53l : C_53_low) (hC : Ext_CFSG)
    (hO : Ext_Orders) (hS : Ext_Simple) (hOut : Ext_Out) (hDi : Ext_Dickson) (hCT : Ext_CyclicTori)
    {d : ValidLieTypeIndex} {n : ℕ} (h : IsCl d.val n) (hn : 4 ≤ n)
    (hb : (lieOrder d.val : ℝ) < ((d.val.fieldOrder ^ topM d.val : ℕ) : ℝ) ^ (2.4 : ℝ))
    (hG : InOmega G d.Group) (hpK : ¬ d.val.characteristic ∣ Nat.card (solvableRadical G))
    (hAS : TauCeti.IsAlmostSimple (Rbar G)) :
    (∃ d' : ValidLieTypeIndex, Nonempty (Soc G ≃* d'.Group)) ∧
      ∀ d' : ValidLieTypeIndex, Nonempty (Soc G ≃* d'.Group) →
        d'.val.characteristic = d.val.characteristic := by
  haveI := finite_lie hO d
  haveI := hG.finite
  have hT := nonabSimple_soc hAS
  haveI := hT.1
  haveI := hT.2.1
  have hq := (IsCl.char_ne h)
  set p := d.val.characteristic with hpd
  have hpr : p.Prime := d.val.characteristic_prime
  have hdv := pdvd hO h hG hpK
  have he := (IsCl.e_ge h)
  rw [LieTypeIndex.fieldOrder_eq_characteristic_pow, ← hpd, ← pow_mul] at hb
  rw [← hpd] at hdv
  set e := d.val.fieldExponent * topM d.val
  have h43 : n * 3 ≤ n * (n - 1) := Nat.mul_le_mul_left _ (by omega)
  have he10 : 10 ≤ e := by omega
  have hTS : Nat.card (Soc G) ∣ lieOrder d.val :=
    (card_subgroup_dvd_card _).trans (card_Rbar_dvd hO hG)
  -- `|T| < |P|^{2.4}`
  have hlt : ((Nat.card (Soc G) : ℕ) : ℝ) < ((p ^ e : ℕ) : ℝ) ^ (2.4 : ℝ) :=
    lt_of_le_of_lt (by exact_mod_cast Nat.le_of_dvd (order_pos d.val d.2.1) hTS) hb
  have hp2 : ∀ k, Nat.Coprime (p ^ e) (2 ^ k) := fun k ↦
    Nat.Coprime.pow _ _ ((Nat.coprime_primes hpr Nat.prime_two).2 hq)
  have hlie : ∀ d' : ValidLieTypeIndex, Nonempty (Soc G ≃* d'.Group) → d'.val.characteristic = p := by
    rintro d' ⟨i⟩
    by_contra hne
    have hne' : p ≠ d'.val.characteristic := fun h1 ↦ hne h1.symm
    obtain ⟨k, h1, h2⟩ := index_lie hO hS hOut d' i
    have h3 : Nat.card (Soc G) = lieOrder d'.val := by rw [Nat.card_congr i.toEquiv, hO d']
    by_cases hlow : IsCyclicCase d'.val ∨ IsRankTwoCase d'.val
    · have h4 := c53l hO hS hOut hDi hCT (Rbar G) hAS d' ⟨i⟩ p _ hpr hq hne' (pbound hO hS h hG)
      have h5 : p ^ e ≤ rPart p (Nat.card (Rbar G)) :=
        Nat.pow_le_pow_right hpr.pos ((hpr.pow_dvd_iff_le_factorization Nat.card_pos.ne').1 hdv)
      obtain ⟨h6, h7⟩ := IsCl.clog_le hO hS h
      have h8 : 5 ≤ n → n * 4 ≤ n * (n - 1) := fun h ↦ Nat.mul_le_mul_left _ (by omega)
      rcases hlow with hl | hl
      · have := (Nat.pow_le_pow_iff_right hpr.one_lt).1 (h5.trans (h4.1 hl)); omega
      · have := (Nat.pow_le_pow_iff_right hpr.one_lt).1 (h5.trans (h4.2 hl))
        rcases hn.eq_or_lt with h9 | h9
        · have := h7 h9.symm; omega
        · have := h8 h9; omega
    · push Not at hlow
      have h4 := c53 d'.val d'.2.1 hlow.1 hlow.2 p e hpr hq hne' he10
        (hdv.trans (h1 ▸ Nat.mul_dvd_mul_left _ h2))
      rw [h3] at hlt
      exact absurd h4 (not_le.2 hlt)
  refine ⟨?_, hlie⟩
  rcases hC (Soc G) with ⟨hcy, -⟩ | ⟨m, hm5, ⟨i⟩⟩ | h' | ⟨s, hs⟩
  · obtain ⟨-, -, a, b, hab⟩ := hT
    exact absurd ((IsCyclic.commGroup (α := Soc G)).mul_comm a b) hab
  · exfalso
    have hN : NonabSimple (alternatingGroup (Fin m)) := by
      refine ⟨inferInstance, isSimpleGroup_congr i.symm hT.2.1, ?_⟩
      obtain ⟨-, -, x, y, hxy⟩ := hT
      exact ⟨i x, i y, fun h ↦ hxy (i.injective (by rw [map_mul, map_mul, h]))⟩
    obtain ⟨k, h2, h3⟩ := index_gen hN i
    rw [hOut.2 m hm5] at h3
    have hcA : Nat.card (alternatingGroup (Fin m)) = m.factorial / 2 := card_Alt m (by omega)
    have h4 : k ∣ 2 ^ 2 := by split_ifs at h3 <;> [exact h3; exact h3.trans (by norm_num)]
    have h6 : p ^ e ∣ m.factorial / 2 := by
      refine (hp2 2).dvd_of_dvd_mul_right ?_
      rw [← hcA]
      exact (h2 ▸ hdv).trans (Nat.mul_dvd_mul_left _ h4)
    have h7 := c51 p e m hpr hq he10 hm5
      (h6.trans (Nat.div_dvd_of_dvd (Nat.dvd_factorial two_pos (by omega))))
    rw [Nat.card_congr i.toEquiv, hcA] at hlt
    exact absurd h7 (not_le.2 hlt)
  · exact h'
  · exfalso
    obtain ⟨k, h2, h3⟩ := index_gen hT (MulEquiv.refl _)
    rw [hs.2.1] at h3
    have h4 : k ∣ 2 ^ 1 := h3.trans (by cases s <;> decide)
    have h6 : p ^ e ∣ sporadicOrder s := by
      refine (hp2 1).dvd_of_dvd_mul_right ?_
      rw [← hs.1]
      exact (h2 ▸ hdv).trans (Nat.mul_dvd_mul_left _ h4)
    have h7 := c52 p e s hpr hq he10 h6
    rw [hs.1] at hlt
    exact absurd h7 (not_le.2 hlt)

end

/-- `Socle_dvd` from (4.0) of TEXT C. -/
theorem socle_dvd (c40 : C_40) : Socle_dvd := by
  intro hCA hS hQ G _ _ hAS p hch v hv h5 hvG hn
  by_contra hnd
  have hT := nonabSimple_soc hAS
  haveI := Fact.mk hv
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' v hvG
  have h2 : orderOf (MulAut.conjNormal x : MulAut (Soc G)) = v := by
    rw [← hx]; exact orderOf_injective _ hAS.conjNormal_injective x
  obtain ⟨d', hd', -, h3⟩ := c40 hCA hS hQ (Soc G) hT v (MulAut.conjNormal x) hv h5 hnd h2
  have hp : p.Prime := hch d' hd' ▸ d'.val.characteristic_prime
  rw [hch d' hd'] at h3
  haveI := Fact.mk hp
  -- `p ∣ |T|`, so `p ≠ v`
  let C : Subgroup (Soc G) :=
    MonoidHom.eqLocus (MulAut.conjNormal x : MulAut (Soc G)).toMonoidHom (MonoidHom.id _)
  have h4 : p ∣ Nat.card C := h3
  have hpv : p ≠ v := fun h ↦ hnd (h ▸ h4.trans (card_subgroup_dvd_card C))
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' p h4
  have ht1 : orderOf (((t : Soc G)) : Rbar G) = p := by
    rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe, ht]
  have h5 : x * ((t : Soc G) : Rbar G) * x⁻¹ = ((t : Soc G) : Rbar G) :=
    congrArg Subtype.val (show (MulAut.conjNormal x : MulAut (Soc G)) (t : Soc G) = t from t.2)
  have hcomm : Commute x (((t : Soc G)) : Rbar G) := mul_inv_eq_iff_eq_mul.1 h5
  refine (hn.quotient (solvableRadical G)) ⟨((t : Soc G) : Rbar G) * x, ?_⟩
  rw [hcomm.symm.orderOf_mul_eq_mul_orderOf_of_coprime (by
    rw [ht1, hx]; exact (Nat.coprime_primes hp hv).2 hpv), ht1, hx]

end Kourovka.Blueprint.TrackE
