import KourovkaLean.TrackB.IV.TorOrd
import KourovkaLean.TrackB.IV.SpFour
import KourovkaLean.TrackB.IV.LGen
import KourovkaLean.TrackD.PSLNum

/-!
# Centralizers from the orders of tori: `IV_71_centralizer`, `IV_71_isolated`
-/

namespace Kourovka.Blueprint.TB4

open Subgroup Allowed
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower fixedSubgroup)

/-- If all `F`-stable maximal tori that contain `x` have `M` fixed points, `p ∤ M`, then
`|C(x)^F| = M` and `C(x)^F` is abelian. -/
theorem cent_of_orders {d : ValidLieTypeIndex} {x : d.AmbientGroup}
    (hsum : ∃ s : Finset (Subgroup d.AmbientGroup), (∀ T, T ∈ s ↔ StableTorus d T ∧ x ∈ T) ∧
        s.card = rPart d.val.characteristic
          (Nat.card ↥(fixedSubgroup d.steinberg ⊓ centralizer {x})) ^ 2 ∧
        ∑ T ∈ s, Nat.card (ambientFixed d T) =
          Nat.card ↥(fixedSubgroup d.steinberg ⊓ centralizer {x})) {M : ℕ}
    (hM : ¬ d.val.characteristic ∣ M)
    (hT : ∀ T, StableTorus d T → x ∈ T → Nat.card (ambientFixed d T) = M) :
    Nat.card ↥(fixedSubgroup d.steinberg ⊓ centralizer {x}) = M ∧
      ∀ a ∈ fixedSubgroup d.steinberg ⊓ centralizer {x},
        ∀ b ∈ fixedSubgroup d.steinberg ⊓ centralizer {x}, a * b = b * a := by
  obtain ⟨s, s1, s2, s3⟩ := hsum
  have hp := d.val.characteristic_prime
  set p := d.val.characteristic
  set c := Nat.card ↥(fixedSubgroup d.steinberg ⊓ centralizer {x}) with hc
  have h1 : s.card * M = c := by
    rw [← s3, Finset.sum_congr rfl fun T h ↦ hT T ((s1 T).1 h).1 ((s1 T).1 h).2, Finset.sum_const,
      smul_eq_mul]
  have hM0 : M ≠ 0 := by rintro rfl; exact hM (dvd_zero _)
  have h2 : c.factorization p = 0 := by
    have h3 : c.factorization p = 2 * c.factorization p := by
      conv_lhs => rw [← h1, s2, rPart, ← pow_mul]
      rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hM0, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hM, add_zero, hp.factorization_pow, Finsupp.single_eq_same,
        mul_comm]
    omega
  have h4 : s.card = 1 := by rw [s2, rPart, h2]; norm_num
  have h5 : c = M := by rw [← h1, h4, one_mul]
  refine ⟨h5, ?_⟩
  obtain ⟨T, hTs⟩ := Finset.card_eq_one.1 h4
  obtain ⟨hT1, hT2⟩ := (s1 T).1 (hTs ▸ Finset.mem_singleton_self T)
  have hcomm : ∀ a ∈ T, ∀ b ∈ T, a * b = b * a := by
    obtain ⟨g, rfl⟩ := hT1.1
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩ _ ⟨_, ⟨v, rfl⟩, rfl⟩
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, mul_comm]
  have hle : ambientFixed d T ≤ fixedSubgroup d.steinberg ⊓ centralizer {x} := fun a ha ↦
    ⟨ha.2, mem_centralizer_singleton_iff.2 (hcomm a ha.1 x hT2)⟩
  haveI : Finite ↥(fixedSubgroup d.steinberg ⊓ centralizer {x}) :=
    Nat.finite_of_card_ne_zero (by rw [← hc, h5]; exact hM0)
  have h6 := Subgroup.eq_of_le_of_card_ge hle (by rw [hT T hT1 hT2, ← hc, h5])
  intro a ha b hb
  rw [← h6] at ha hb
  exact hcomm a ha.1 b hb.1

/-- A product of values `Φ_i(q)` of total degree `φ(e)`, divisible by `u` with `ord_u(q) = e`. -/
theorem cyc_only {l : Multiset ℕ} {e u q : ℕ} (hq : 2 ≤ q) (he : 2 ≤ e) (hl : ∀ i ∈ l, 1 ≤ i)
    (hs : (l.map Nat.totient).sum = e.totient) (hu : u.Prime)
    (hd : u ∣ (l.map fun i ↦ cycVal i q).prod) (ho : orderOf (q : ZMod u) = e) :
    (l.map fun i ↦ cycVal i q).prod = cycVal e q := by
  haveI := Fact.mk hu
  obtain ⟨v, hv, hdv⟩ := hu.prime.exists_mem_multiset_dvd hd
  obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 hv
  have hle : i.totient ≤ e.totient := by
    rw [← hs]; exact Multiset.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (Multiset.mem_map_of_mem _ hi)
  have hui : ¬ u ∣ i := by
    intro h
    have h1 : u - 1 ∣ i.totient := by
      rw [← Nat.totient_prime hu]; exact Nat.totient_dvd_of_dvd h
    have h2 := Nat.le_of_dvd (Nat.totient_pos.2 (hl i hi)) h1
    have h3 : e ∣ u - 1 := by
      rw [← ho]
      apply ZMod.orderOf_dvd_card_sub_one
      intro h0
      rw [h0, orderOf_zero] at ho; omega
    have h4 := Nat.le_of_dvd (by have := hu.two_le; omega) h3
    have h5 := Nat.totient_lt e (by omega)
    omega
  have hie : i = e := by rw [← ho]; exact (orderOf_of_dvd_Phi hu hdv hui).symm
  subst hie
  obtain ⟨l', rfl⟩ := Multiset.exists_cons_of_mem hi
  have h5 : l' = 0 := by
    rw [Multiset.map_cons, Multiset.sum_cons] at hs
    refine Multiset.eq_zero_of_forall_notMem fun j hj ↦ ?_
    have h6 := Multiset.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (Multiset.mem_map_of_mem Nat.totient hj)
    have h7 := Nat.totient_pos.2 (hl j (Multiset.mem_cons_of_mem hj))
    omega
  subst h5
  simp

theorem cyc_vals (q : ℕ) (hq : 1 ≤ q) : cycVal 3 q = q ^ 2 + q + 1 ∧ cycVal 6 q = q ^ 2 - q + 1 ∧
    cycVal 12 q = q ^ 4 - q ^ 2 + 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [cycVal, Polynomial.cyclotomic_three]
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    zify; rw [abs_of_nonneg (by positivity)]
  · rw [cycVal, Polynomial.cyclotomic_six]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one]
    have h1 : q ≤ q ^ 2 := by nlinarith
    zify [h1]
    rw [abs_of_nonneg]
    have : (q : ℤ) ≤ (q : ℤ) ^ 2 := by exact_mod_cast h1
    linarith
  · have h0 := Polynomial.expand_cyclotomic_of_dvd (show 2 ∣ 6 by norm_num) ℤ
    rw [cycVal, show (12 : ℕ) = 6 * 2 from rfl, ← h0, Polynomial.expand_eval, Polynomial.cyclotomic_six]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one]
    have h1 : q ^ 2 ≤ q ^ 4 := Nat.pow_le_pow_right hq (by norm_num)
    zify [h1]
    rw [abs_of_nonneg (by have : (q : ℤ) ^ 2 ≤ (q : ℤ) ^ 4 := by exact_mod_cast h1
                          nlinarith)]
    ring

/-- `S = X^F`, if `d = 1`. -/
theorem group_equiv (hQ : Ext_Quasisimple) (d : ValidLieTypeIndex) (h : d.val ≠ .tits)
    (hd : diagNumber d.val = 1) : Nonempty (d.Group ≃* d.FixedPoints) := by
  obtain ⟨a, b⟩ := hQ d h
  rw [hd] at b
  let e : commutator d.FixedPoints ≃* d.FixedPoints := (MulEquiv.subgroupCongr a).trans topEquiv
  have hc : center (commutator d.FixedPoints) = ⊥ := by
    rw [← Subgroup.card_eq_one, ← b]; exact Nat.card_congr (Subgroup.centerCongr e).toEquiv
  have e2 : (commutator d.FixedPoints ⧸ center (commutator d.FixedPoints)) ≃*
      commutator d.FixedPoints :=
    (QuotientGroup.quotientMulEquivOfEq hc).trans QuotientGroup.quotientBot
  exact ⟨e2.trans e⟩

/-- Centralizers in `S = X^F`. -/
theorem cent_group {d : ValidLieTypeIndex} (e : d.Group ≃* d.FixedPoints) (x : d.Group) {M : ℕ}
    (h : Nat.card ↥(fixedSubgroup d.steinberg ⊓ centralizer {((e x : d.FixedPoints) : d.AmbientGroup)}) = M ∧
      ∀ a ∈ fixedSubgroup d.steinberg ⊓ centralizer {((e x : d.FixedPoints) : d.AmbientGroup)},
        ∀ b ∈ fixedSubgroup d.steinberg ⊓ centralizer {((e x : d.FixedPoints) : d.AmbientGroup)},
          a * b = b * a) :
    Nat.card (centralizer {x}) = M ∧ ∀ a ∈ centralizer {x}, ∀ b ∈ centralizer {x}, a * b = b * a := by
  have key : ∀ y : d.Group, y ∈ centralizer {x} ↔ ((e y : d.FixedPoints) : d.AmbientGroup) ∈
      fixedSubgroup d.steinberg ⊓ centralizer {((e x : d.FixedPoints) : d.AmbientGroup)} := by
    intro y
    rw [mem_inf, mem_centralizer_singleton_iff, mem_centralizer_singleton_iff]
    constructor
    · intro h1
      refine ⟨(e y).2, ?_⟩
      have := congrArg (fun z ↦ ((e z : d.FixedPoints) : d.AmbientGroup)) h1
      simp only [map_mul, Subgroup.coe_mul] at this
      exact this
    · rintro ⟨-, h1⟩
      apply e.injective
      rw [map_mul, map_mul]; exact Subtype.ext h1
  refine ⟨?_, fun a ha b hb ↦ ?_⟩
  · rw [← h.1]
    refine Nat.card_congr (Equiv.ofBijective (fun y : centralizer {x} ↦
      (⟨((e y : d.FixedPoints) : d.AmbientGroup), (key y).1 y.2⟩ :
        ↥(fixedSubgroup d.steinberg ⊓ centralizer {((e x : d.FixedPoints) : d.AmbientGroup)})))
        ⟨fun a b hab ↦ ?_, ?_⟩)
    · exact Subtype.ext (e.injective (Subtype.ext (congrArg
        (fun z : ↥(fixedSubgroup d.steinberg ⊓ centralizer {((e x : d.FixedPoints) : d.AmbientGroup)}) ↦
          (z : d.AmbientGroup)) hab)))
    · rintro ⟨z, hz⟩
      refine ⟨⟨e.symm ⟨z, hz.1⟩, (key _).2 (by rw [e.apply_symm_apply]; exact hz)⟩, Subtype.ext ?_⟩
      simp
  · apply e.injective
    rw [map_mul, map_mul]
    exact Subtype.ext (h.2 _ ((key a).1 ha) _ ((key b).1 hb))

/-! ### `ord_u(q)` for the primes of section 7 -/

theorem ord3 {u q : ℕ} (hu : u.Prime) (h3 : u ≠ 3) (h : u ∣ q ^ 2 + q + 1) :
    orderOf (q : ZMod u) = 3 := by
  haveI := Fact.mk hu
  haveI := Fact.mk Nat.prime_three
  have h1 := (ZMod.natCast_eq_zero_iff _ _).2 h
  push_cast at h1
  refine orderOf_eq_prime (by linear_combination ((q : ZMod u) - 1) * h1) fun h2 ↦ h3 ?_
  rw [h2] at h1
  exact three_of (by linear_combination h1)

theorem ord6 {u q : ℕ} (hu : u.Prime) (h2 : u ≠ 2) (h3 : u ≠ 3) (hq : 1 ≤ q)
    (h : u ∣ q ^ 2 - q + 1) : orderOf (q : ZMod u) = 6 := by
  haveI := Fact.mk hu
  have h1 := (ZMod.natCast_eq_zero_iff _ _).2 h
  rw [Nat.cast_add, Nat.cast_sub (by nlinarith)] at h1
  push_cast at h1
  have h5 : (q : ZMod u) ^ 3 = -1 := by linear_combination ((q : ZMod u) + 1) * h1
  refine orderOf_eq_of_pow_and_pow_div_prime ?_ ?_
  · rw [show 6 = 3 * 2 by norm_num, pow_mul, h5]; ring
  · intro r hr hr6
    have h7 : r ∣ 2 * 3 := hr6
    rcases hr.dvd_mul.1 h7 with h | h
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 h
      rw [show 6 / 2 = 3 from rfl, h5]
      intro h
      exact h2 (two_of (by linear_combination -h))
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).1 h
      rw [show 6 / 3 = 2 from rfl]
      intro h
      exact h3 (three_of (by linear_combination (-((q : ZMod u) + 1)) * h + ((q : ZMod u) + 2) * h1))

theorem ord12 {u q : ℕ} (hu : u.Prime) (h2 : u ≠ 2) (h3 : u ≠ 3) (hq : 1 ≤ q)
    (h : u ∣ q ^ 4 - q ^ 2 + 1) : orderOf (q : ZMod u) = 12 := by
  haveI := Fact.mk hu
  have h1 := (ZMod.natCast_eq_zero_iff _ _).2 h
  rw [Nat.cast_add, Nat.cast_sub (Nat.pow_le_pow_right hq (by norm_num))] at h1
  push_cast at h1
  have h5 : (q : ZMod u) ^ 6 = -1 := by linear_combination ((q : ZMod u) ^ 2 + 1) * h1
  refine orderOf_eq_of_pow_and_pow_div_prime ?_ ?_
  · rw [show 12 = 6 * 2 by norm_num, pow_mul, h5]; ring
  · intro r hr hr6
    have h7 : r ∣ 2 ^ 2 * 3 := hr6
    rcases hr.dvd_mul.1 h7 with h | h
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow h)
      rw [show 12 / 2 = 6 from rfl, h5]
      intro h
      exact h2 (two_of (by linear_combination -h))
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).1 h
      rw [show 12 / 3 = 4 from rfl]
      intro h
      exact h3 (three_of (by linear_combination (-((q : ZMod u) ^ 2 + 1)) * h + ((q : ZMod u) ^ 2 + 2) * h1))

theorem ex_torus {d : ValidLieTypeIndex} (hd : InIVex d.val) : TorusCase d.val ∧
    d.val.characteristic = 2 ∧ diagNumber d.val = 1 ∧ d.val ≠ .tits := by
  obtain ⟨dv, hv⟩ := d
  cases dv <;> simp only [InIVex] at hd <;> refine ⟨trivial, ?_, rfl, by simp⟩
  · exact hd.1
  · exact hd
  · rfl

section
variable (hO : Ext_Orders) (hQ : Ext_Quasisimple) (hL : Ext_LangSteinberg) (hU : Ext_UnipotentCount)
  (hTC : Ext_TorusCount) (hTP : Ext_TorusParametrization) (hTO : Ext_TorusOrder)
  (hCC : Ext_ConnectedCentralizers)
include hO hQ hL hU hTC hTP hTO hCC

/-- `|C_S(x)| = M` from the orders of the tori. -/
theorem ex_cent {d : ValidLieTypeIndex} (hd : InIVex d.val) {u : ℕ} (hu : u.Prime) (hu2 : u ≠ 2)
    {x : d.Group} (hx : orderOf x = u) {M : ℕ} (hM : ¬ 2 ∣ M)
    (hT : ∀ T, StableTorus d T → u ∣ Nat.card (ambientFixed d T) → Nat.card (ambientFixed d T) = M) :
    Nat.card (centralizer {x}) = M ∧ ∀ a ∈ centralizer {x}, ∀ b ∈ centralizer {x}, a * b = b * a := by
  obtain ⟨h1, h2, h3, h4⟩ := ex_torus hd
  obtain ⟨e⟩ := group_equiv hQ d h4 h3
  refine cent_group e x ?_
  have hox : orderOf ((e x : d.FixedPoints) : d.AmbientGroup) = u := by
    rw [Subgroup.orderOf_coe, ← hx]; exact e.orderOf_eq x
  refine cent_of_orders (iv_torus_sum hO hQ hL hU hTC hTP hTO hCC d h1 _ (e x).2 ?_) (h2 ▸ hM)
    fun T hT1 hT2 ↦ hT T hT1 ?_
  · rw [hox, h2]; exact (Nat.coprime_primes hu Nat.prime_two).2 hu2
  · have h5 : ((e x : d.FixedPoints) : d.AmbientGroup) ∈ ambientFixed d T := ⟨hT2, (e x).2⟩
    rw [← hox, ← Subgroup.orderOf_mk _ h5]
    exact _root_.orderOf_dvd_natCard _

theorem ex_cent_cyc {d : ValidLieTypeIndex} (hd : InIVex d.val) (hnh : ¬ d.val.UsesHalfFrobenius)
    {u e : ℕ} (he : 2 ≤ e) (hr : d.val.dynkinType.rank = e.totient) (hq : 2 ≤ d.val.fieldOrder)
    (hu : u.Prime) (hu2 : u ≠ 2) (ho : orderOf (d.val.fieldOrder : ZMod u) = e)
    {x : d.Group} (hx : orderOf x = u) (hM : ¬ 2 ∣ cycVal e d.val.fieldOrder) :
    Nat.card (centralizer {x}) = cycVal e d.val.fieldOrder ∧
      ∀ a ∈ centralizer {x}, ∀ b ∈ centralizer {x}, a * b = b * a := by
  refine ex_cent hO hQ hL hU hTC hTP hTO hCC hd hu hu2 hx hM fun T hT hdv ↦ ?_
  obtain ⟨l, l1, l2, l3⟩ := iv_torus_order hO hQ hL hU hTC hTP hTO hCC d (ex_torus hd).1 hnh T hT
  rw [l3] at hdv ⊢
  exact cyc_only hq he l1 (l2.trans hr) hu hdv ho

theorem iv_71_core (d : ValidLieTypeIndex) (hd : InIVex d.val) (u : ℕ) (x : d.Group) (hu : u.Prime)
    (hx : orderOf x = u) :
    (∀ q, d.val = .G2 q → u ≠ 3 →
      (u ∣ q.card ^ 2 + q.card + 1 → Nat.card (centralizer {x}) = q.card ^ 2 + q.card + 1 ∧
        ∀ a ∈ centralizer {x}, ∀ b ∈ centralizer {x}, a * b = b * a) ∧
      (u ∣ q.card ^ 2 - q.card + 1 → Nat.card (centralizer {x}) = q.card ^ 2 - q.card + 1 ∧
        ∀ a ∈ centralizer {x}, ∀ b ∈ centralizer {x}, a * b = b * a)) ∧
    (∀ q, d.val = .trialityD4 q → u ∣ ivM d.val → Nat.card (centralizer {x}) = ivM d.val ∧
        ∀ a ∈ centralizer {x}, ∀ b ∈ centralizer {x}, a * b = b * a) ∧
    (∀ n, d.val = .reeF4 n →
      (u ∣ reePlus n → Nat.card (centralizer {x}) = reePlus n ∧
        ∀ a ∈ centralizer {x}, ∀ b ∈ centralizer {x}, a * b = b * a) ∧
      (u ∣ reeMinus n → Nat.card (centralizer {x}) = reeMinus n ∧
        ∀ a ∈ centralizer {x}, ∀ b ∈ centralizer {x}, a * b = b * a)) := by
  have cc := @ex_cent_cyc hO hQ hL hU hTC hTP hTO hCC
  have ce := @ex_cent hO hQ hL hU hTC hTP hTO hCC
  have hmo := (iv_m d.val (.inr hd)).2.1
  obtain ⟨dv, hv⟩ := d
  refine ⟨?_, ?_, ?_⟩
  · rintro q ⟨rfl⟩ hu3
    obtain ⟨a, ha, -, -, -, ho⟩ := card_form (k := 2) hd.1 hd.2
    obtain ⟨o2, -, -⟩ := odd_quad ho
    have hq2 : 2 ≤ q.card := TD.two_le_card q
    obtain ⟨c3, c6, -⟩ := cyc_vals q.card (by omega)
    have odd3 : ¬ 2 ∣ q.card ^ 2 + q.card + 1 := by
      rw [ha, show (a + 1) ^ 2 + (a + 1) + 1 = a ^ 2 + 3 * a + 3 by ring]; omega
    have odd6 : ¬ 2 ∣ q.card ^ 2 - q.card + 1 := by rw [ha, tri_e]; omega
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hu2 : u ≠ 2 := by rintro rfl; exact odd3 h
      have := cc hd (not_half (by simp)) (e := 3) (by norm_num) (by rw [show Nat.totient 3 = 2 by decide]; rfl) hq2 hu hu2 (ord3 hu hu3 h) hx
        (by rw [show LieTypeIndex.fieldOrder (.G2 q) = q.card from rfl, c3]; exact odd3)
      rwa [show LieTypeIndex.fieldOrder (.G2 q) = q.card from rfl, c3] at this
    · have hu2 : u ≠ 2 := by rintro rfl; exact odd6 h
      have := cc hd (not_half (by simp)) (e := 6) (by norm_num) (by rw [show Nat.totient 6 = 2 by decide]; rfl) hq2 hu hu2
        (ord6 hu hu2 hu3 (one_le_two.trans hq2) h) hx
        (by rw [show LieTypeIndex.fieldOrder (.G2 q) = q.card from rfl, c6]; exact odd6)
      rwa [show LieTypeIndex.fieldOrder (.G2 q) = q.card from rfl, c6] at this
  · rintro q ⟨rfl⟩ h
    have hq2 : 2 ≤ q.card := TD.two_le_card q
    obtain ⟨-, -, c12⟩ := cyc_vals q.card (by omega)
    have hodd : ¬ 2 ∣ ivM (.trialityD4 q) := by
      rw [← even_iff_two_dvd, Nat.not_even_iff_odd]; exact hmo
    have hu2 : u ≠ 2 := by rintro rfl; exact hodd h
    have hu3 : u ≠ 3 := by
      rintro rfl
      have h9 := (iv_m (.trialityD4 q) (.inr hd)).2.2.2.1
      obtain ⟨a, ha, haf, -, -, ho⟩ := card_form (k := 1) hd hq2
      have h4 := (data_D ha).1
      have h5 : 3 ∣ a ^ 4 + 4 * a ^ 3 + 5 * a ^ 2 + 2 * a + 1 := h4 ▸ h
      have h6 := Nat.mod_eq_zero_of_dvd h5
      have h7 : ¬ 3 ∣ a + 1 := by
        intro h8
        rw [haf] at h8
        have := Nat.prime_three.dvd_of_dvd_pow h8; omega
      have h8 : a % 3 = 0 ∨ a % 3 = 1 := by omega
      rw [Nat.add_mod, Nat.add_mod (a ^ 4 + 4 * a ^ 3 + 5 * a ^ 2), Nat.add_mod (a ^ 4 + 4 * a ^ 3),
        Nat.add_mod (a ^ 4), Nat.mul_mod 4, Nat.mul_mod 5, Nat.mul_mod 2, Nat.pow_mod a 4,
        Nat.pow_mod a 3, Nat.pow_mod a 2] at h6
      rcases h8 with h8 | h8 <;> rw [h8] at h6 <;> norm_num at h6 <;> omega
    have h4 : ivM (.trialityD4 q) = q.card ^ 4 - q.card ^ 2 + 1 := rfl
    have := cc hd (not_half (by simp)) (e := 12) (by norm_num) (by rw [show Nat.totient 12 = 4 by decide]; rfl) hq2 hu hu2
      (ord12 hu hu2 hu3 (one_le_two.trans hq2) (h4 ▸ h)) hx
      (by rw [show LieTypeIndex.fieldOrder (.trialityD4 q) = q.card from rfl, c12, ← h4]; exact hodd)
    rwa [show LieTypeIndex.fieldOrder (.trialityD4 q) = q.card from rfl, c12, ← h4] at this
  · rintro n ⟨rfl⟩
    have hn : 1 ≤ n := hd
    obtain ⟨m1, -, -, -⟩ := iv_71_num n hn
    have hodd : ¬ 2 ∣ ivM (.reeF4 n) := by
      rw [← even_iff_two_dvd, Nat.not_even_iff_odd]; exact hmo
    rw [← m1] at hodd
    have op : ¬ 2 ∣ reePlus n := fun h ↦ hodd (h.mul_right _)
    have om : ¬ 2 ∣ reeMinus n := fun h ↦ hodd (h.mul_left _)
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hu2 : u ≠ 2 := by rintro rfl; exact op h
      exact ce hd hu hu2 hx op fun T hT hdv ↦
        (iv_torus_ree hO hQ hL hU hTC hTP hTO hCC _ n rfl T hT u hu hdv).1 h
    · have hu2 : u ≠ 2 := by rintro rfl; exact om h
      exact ce hd hu hu2 hx om fun T hT hdv ↦
        (iv_torus_ree hO hQ hL hU hTC hTP hTO hCC _ n rfl T hT u hu hdv).2 h
end

/-- The primes of `m`: `|C_S(x)|` divides `m`. -/
theorem iv_71_dvd (hO : Ext_Orders) (hQ : Ext_Quasisimple) (hL : Ext_LangSteinberg)
    (hU : Ext_UnipotentCount) (hTC : Ext_TorusCount) (hTP : Ext_TorusParametrization)
    (hTO : Ext_TorusOrder) (hCC : Ext_ConnectedCentralizers) (d : ValidLieTypeIndex)
    (hd : InIVex d.val) (u : ℕ) (x : d.Group) (hu : u.Prime) (hx : orderOf x = u)
    (hum : u ∣ ivM d.val) : Nat.card (centralizer {x}) ∣ ivM d.val ∧
      ∀ a ∈ centralizer {x}, ∀ b ∈ centralizer {x}, a * b = b * a := by
  obtain ⟨h1, h2, h3⟩ := iv_71_core hO hQ hL hU hTC hTP hTO hCC d hd u x hu hx
  obtain ⟨dv, hv⟩ := d
  cases dv <;> simp only [InIVex] at hd
  case G2 q =>
    obtain ⟨a, ha, haf, -, -, ho⟩ := card_form (k := 2) hd.1 hd.2
    have h7 : ¬ 3 ∣ a + 1 := by
      intro h8
      rw [haf] at h8
      have := Nat.prime_three.dvd_of_dvd_pow h8; omega
    simp only [ivM] at hum ⊢
    split_ifs at hum ⊢ with hq3
    · have hu3 : u ≠ 3 := by
        rintro rfl
        rw [ha, tri_e] at hum
        obtain ⟨b, hb⟩ : ∃ b, a = 3 * b := ⟨a / 3, by omega⟩
        subst hb
        rw [show (3 * b) ^ 2 = 3 * (3 * b ^ 2) by ring] at hum
        omega
      obtain ⟨c1, c2⟩ := (h1 q rfl hu3).2 hum
      exact ⟨c1 ▸ dvd_rfl, c2⟩
    · have hu3 : u ≠ 3 := by
        rintro rfl
        rw [ha, tri_c] at hum
        obtain ⟨b, hb⟩ : ∃ b, a = 3 * b + 1 := ⟨a / 3, by omega⟩
        subst hb
        rw [show (3 * b + 1) ^ 2 = 3 * (3 * b ^ 2 + 2 * b) + 1 by ring] at hum
        omega
      obtain ⟨c1, c2⟩ := (h1 q rfl hu3).1 hum
      exact ⟨c1 ▸ dvd_rfl, c2⟩
  case trialityD4 q =>
    obtain ⟨c1, c2⟩ := h2 q rfl hum
    exact ⟨c1 ▸ dvd_rfl, c2⟩
  case reeF4 n =>
    obtain ⟨m1, -, -, -⟩ := iv_71_num n hd
    have hum' : u ∣ reePlus n * reeMinus n := m1 ▸ hum
    change _ ∣ ivM (.reeF4 n) ∧ _
    rw [← m1]
    rcases hu.dvd_mul.1 hum' with h | h
    · obtain ⟨c1, c2⟩ := (h3 n rfl).1 h
      exact ⟨c1 ▸ dvd_mul_right _ _, c2⟩
    · obtain ⟨c1, c2⟩ := (h3 n rfl).2 h
      exact ⟨c1 ▸ dvd_mul_left _ _, c2⟩

theorem iv_71_centralizer : IV_71_centralizer := by
  intro hO hS hQ hL hU hTC hTP hTO hCC d hd u x hu hx
  have hNS := nonabSimple_lie hO hS d
  haveI := hNS.1
  obtain ⟨h1, h2, h3⟩ := iv_71_core hO hQ hL hU hTC hTP hTO hCC d hd u x hu hx
  refine ⟨fun q hq hu3 ↦ ⟨fun h ↦ ((h1 q hq hu3).1 h).1, fun h ↦ ((h1 q hq hu3).2 h).1⟩,
    fun q hq h ↦ (h2 q hq h).1, fun n hn ↦ ⟨fun h ↦ ((h3 n hn).1 h).1, fun h ↦ ((h3 n hn).2 h).1⟩,
    fun h ↦ ?_⟩
  have hmo := (iv_m d.val (.inr hd)).2.1
  have hodd : ¬ 2 ∣ ivM d.val := by rw [← even_iff_two_dvd, Nat.not_even_iff_odd]; exact hmo
  -- all elements of order `u`
  have key : ∀ y : d.Group, orderOf y = u → ¬ 2 ∣ Nat.card (centralizer {y}) ∧
      ∀ a ∈ centralizer {y}, ∀ b ∈ centralizer {y}, a * b = b * a := by
    intro y hy
    rcases h with h | ⟨q, hq, hu3, h⟩
    · obtain ⟨c1, c2⟩ := iv_71_dvd hO hQ hL hU hTC hTP hTO hCC d hd u y hu hy h
      exact ⟨fun h2 ↦ hodd (h2.trans c1), c2⟩
    · obtain ⟨g1, -, -⟩ := iv_71_core hO hQ hL hU hTC hTP hTO hCC d hd u y hu hy
      obtain ⟨hp, h4⟩ : q.p = 2 ∧ 4 ≤ q.card := by rw [hq] at hd; exact hd
      obtain ⟨a, ha, -, -, -, ho⟩ := card_form (k := 2) hp h4
      obtain ⟨o2, -, -⟩ := odd_quad ho
      rcases h with h | h
      · obtain ⟨c1, c2⟩ := (g1 q hq hu3).1 h
        refine ⟨?_, c2⟩
        rw [c1, ha, show (a + 1) ^ 2 + (a + 1) + 1 = a ^ 2 + 3 * a + 3 by ring]; omega
      · obtain ⟨c1, c2⟩ := (g1 q hq hu3).2 h
        refine ⟨?_, c2⟩
        rw [c1, ha, tri_e]; omega
  exact ⟨TD.nonadj_of_cent Nat.prime_two hu fun y hy ↦ (key y hy).1, (key x hx).2⟩

theorem iv_71_isolated : IV_71_isolated := by
  intro hO hS hQ hL hU hTC hTP hTO hCC d hd
  have hNS := nonabSimple_lie hO hS d
  haveI := hNS.1
  rintro y ⟨t, htm, ht, hty⟩ r hr hry
  have hw : orderOf (y ^ (orderOf y / t)) = t := orderOf_pow_orderOf_div (orderOf_pos y).ne' hty
  obtain ⟨hc, -⟩ := iv_71_dvd hO hQ hL hU hTC hTP hTO hCC d hd t _ ht hw htm
  have h1 : y ∈ centralizer {y ^ (orderOf y / t)} := by
    rw [mem_centralizer_singleton_iff]
    exact (Commute.pow_right (Commute.refl y) _).eq
  have h2 := _root_.orderOf_dvd_natCard (⟨y, h1⟩ : centralizer {y ^ (orderOf y / t)})
  rw [Subgroup.orderOf_mk] at h2
  exact hry.trans (h2.trans hc)

theorem iv_8910 : IV_8910 := by
  intro hC hO hS hOut hT hGK hQ hL hU hTC hTP hTO hCC d hd
  refine ex_good hC hO hS hOut hT hGK d hd (iv_71_isolated hO hS hQ hL hU hTC hTP hTO hCC d hd)
    fun q hq u hu hu3 hud ↦ ?_
  have hNS := nonabSimple_lie hO hS d
  haveI := hNS.1
  haveI := Fact.mk hu
  have huS : u ∣ Nat.card d.Group := by
    obtain ⟨hp, h4⟩ : q.p = 2 ∧ 4 ≤ q.card := by rw [hq] at hd; exact hd
    obtain ⟨a, ha, -⟩ := card_form (k := 2) hp h4
    rw [hO d, hq, (data_G ha).2]
    rw [ha, tri_e] at hud
    exact (hud.mul_left _).mul_left _
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' u huS
  exact ((iv_71_centralizer hO hS hQ hL hU hTC hTP hTO hCC d hd u x hu hx).2.2.2
    (.inr ⟨q, hq, hu3, .inr hud⟩)).1

end Kourovka.Blueprint.TB4
