import KourovkaLean.TrackB.IV.TorLink
import KourovkaLean.TrackB.IV.Even

/-!
# The rank of the maximal tori, from the orders of the groups over larger fields
-/

namespace Kourovka.Blueprint.TB4

open Subgroup Allowed
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower fixedSubgroup GraphTwistedIndex)

/-- The average of `|T^F|` bounds the rank from above. -/
theorem rank_le_gen {p : ℕ} [hp : Fact p.Prime] {N : ℕ} (hL : Ext_LangSteinberg)
    (hU : Ext_UnipotentCount) (hTC : Ext_TorusCount) (hTP : Ext_TorusParametrization)
    (hTO : Ext_TorusOrder) {H : Subgroup (GL (Fin N) (AlgebraicClosure (ZMod p)))}
    (hss : ∀ s ∈ H, IsSemisimpleElt s → IsConnReductive (centralizer {s} ⊓ H) ∧
      ∀ T, IsMaxTorus T (centralizer {s} ⊓ H) → s ∈ T ∧ IsMaxTorus T H)
    (hfr : ∀ g ∈ H, frobGL 1 g ∈ H) (hH : IsConnReductive H) {F : H →* H} (hF : IsSteinberg p F)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hFn : ∀ x : H, ((⇑F)^[n] x : GL (Fin N) (AlgebraicClosure (ZMod p))) =
      frobGL m (x : GL (Fin N) (AlgebraicClosure (ZMod p)))) {ρ : ℝ} (hρ : 2 ≤ ρ)
    (hρn : ρ ^ n = p ^ m) {l : ℕ}
    (hlt : (Nat.card (fixedPts F) : ℝ) <
      ((p ^ (Nat.card (fixedPts F)).factorization p : ℕ) : ℝ) ^ 2 * (ρ - 1) ^ (l + 1))
    {T : Subgroup (GL (Fin N) (AlgebraicClosure (ZMod p)))} (hT : IsMaxTorus T H) :
    ∃ r, IsRank T r ∧ r ≤ l := by
  classical
  have hcen : ∀ T₀, IsMaxTorus T₀ H → ∀ u ∈ H, (∀ t ∈ T₀, u * t = t * u) → u ∈ T₀ :=
    fun T₀ h0 u hu h ↦ centralizer_torus hU hTC hTP hss hfr h0 u hu h
  obtain ⟨s, hs1, hs2, hs3⟩ := torus_sum hL hTC hTP hH hF hcen
  have low : ∀ S ∈ s, ∃ r, IsRank T r ∧ (ρ - 1) ^ r ≤ (Nat.card ↥(fixedPts F ⊓ S) : ℝ) := by
    intro S hS
    obtain ⟨T', hT', hT'F, rfl⟩ := hs2 S hS
    have hm' := IsStable.mem hT'F hT'.2.1
    rw [card_fixedIn hT'.2.1 hm']
    obtain ⟨r', hr', h1, -⟩ := torus_bounds hTO hT'.1 (steinberg_restr hF hT'.2.1 hm') hn hm
      (fun t ↦ by rw [restr_iterate]; exact hFn _) (by linarith) hρn
    obtain ⟨g, hg⟩ := maxTorus_conj hss hfr hTP hH hT hT'
    exact ⟨r', hg ▸ hr'.cj _, h1⟩
  have hs0 : 0 < s.card := by rw [hs1]; exact pow_pos (pow_pos hp.out.pos _) 2
  obtain ⟨S0, hS0⟩ := Finset.card_pos.1 hs0
  obtain ⟨r, hr, -⟩ := low S0 hS0
  refine ⟨r, hr, ?_⟩
  by_contra hrl
  have h1 : ∀ S ∈ s, (ρ - 1) ^ (l + 1) ≤ (Nat.card ↥(fixedPts F ⊓ S) : ℝ) := by
    intro S hS
    obtain ⟨r', hr', h2⟩ := low S hS
    obtain rfl := hr'.unique hr
    exact (pow_le_pow_right₀ (by linarith) (by omega)).trans h2
  have h2 : (s.card : ℝ) * (ρ - 1) ^ (l + 1) ≤ (Nat.card (fixedPts F) : ℝ) := by
    have h3 : ((∑ S ∈ s, Nat.card ↥(fixedPts F ⊓ S) : ℕ) : ℝ) = (Nat.card (fixedPts F) : ℝ) := by
      rw [hs3]
    rw [← h3]
    push_cast
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum h1
  rw [hs1] at h2
  push_cast at h2 hlt
  linarith

/-- `|X^F|` is the order polynomial. -/
theorem card_XF (hO : Ext_Orders) (hQ : Ext_Quasisimple) (d : ValidLieTypeIndex)
    (h : d.val ≠ .tits) : Nat.card d.FixedPoints = inndiagOrder d.val := by
  obtain ⟨a, b⟩ := hQ d h
  let e : commutator d.FixedPoints ≃* d.FixedPoints := (MulEquiv.subgroupCongr a).trans topEquiv
  have hc : Nat.card (center (commutator d.FixedPoints)) = diagNumber d.val := by
    rw [← b]; exact Nat.card_congr (Subgroup.centerCongr e).toEquiv
  have h1 : Nat.card (commutator d.FixedPoints ⧸ center (commutator d.FixedPoints)) =
      lieOrder d.val := hO d
  rw [← Nat.card_congr e.toEquiv, Subgroup.card_eq_card_quotient_mul_card_subgroup
    (center (commutator d.FixedPoints)), h1, hc]
  exact diag_mul d.val d.2

section
variable {d : ValidLieTypeIndex} {N : ℕ} {ι : d.AmbientGroup →* GL (Fin N) d.Closure}

theorem prime_iter (h : Real d N ι) (m : ℕ) (g : d.AmbientGroup) :
    frobGL m (ι g) = ι ((⇑d.primeFrobenius)^[m] g) := by
  induction m generalizing g with
  | zero => exact frobGL_zero _
  | succ m ih => rw [frobGL_add, h.frob, ih, Function.iterate_succ_apply]

/-- The fixed points in `ι(X)` and in `X`. -/
theorem card_fixed_iota (h : Real d N ι) {f : d.AmbientGroup → d.AmbientGroup}
    {F : ι.range →* ι.range}
    (hF : ∀ g, ((F ⟨ι g, g, rfl⟩ : ι.range) : GL (Fin N) d.Closure) = ι (f g)) :
    Nat.card (fixedPts F) = Nat.card {g // f g = g} := by
  refine (Nat.card_congr (Equiv.ofBijective
    (fun g : {g // f g = g} ↦ (⟨⟨ι g.1, g.1, rfl⟩, Subtype.ext ((hF g.1).trans (congrArg ι g.2))⟩ :
      fixedPts F)) ⟨fun a b hab ↦ ?_, ?_⟩)).symm
  · exact Subtype.ext (h.inj (congrArg (fun z : fixedPts F ↦ ((z : ι.range) : GL (Fin N) d.Closure)) hab))
  · rintro ⟨⟨_, g, rfl⟩, hg⟩
    exact ⟨⟨g, h.inj ((hF g).symm.trans (congrArg Subtype.val hg))⟩, rfl⟩
end

/-- `q^j`. -/
def scale (q : PrimePower) (j : ℕ) (hj : 0 < j) : PrimePower where
  p := q.p
  exponent := q.exponent * j
  prime_p := q.prime_p
  exponent_pos := Nat.mul_pos q.exponent_pos hj

/-- A group with the same ambient group, over a large field. -/
def Big (d : ValidLieTypeIndex) (l M : ℕ) : Prop :=
  ∃ m, 10 ≤ m ∧ ∃ R, Nat.card {g // (⇑d.primeFrobenius)^[m] g = g} =
    (d.val.characteristic ^ m) ^ M * R ∧ ¬ d.val.characteristic ∣ R ∧
      R ≤ (d.val.characteristic ^ m) ^ (M + l)

theorem big_untw (hO : Ext_Orders) (hQ : Ext_Quasisimple) (d d' : ValidLieTypeIndex) {l : ℕ}
    (hd' : d'.val ≠ .tits)
    (hc : d'.val.characteristic = d.val.characteristic) (hm : 10 ≤ d'.val.fieldExponent)
    (e : d.AmbientGroup ≃* d'.AmbientGroup)
    (he : ∀ g, e (d.primeFrobenius g) = d'.primeFrobenius (e g))
    (hs : ∀ g, d'.steinberg g = (⇑d'.primeFrobenius)^[d'.val.fieldExponent] g)
    (hR : inndiagOrder d'.val ≤ (d'.val.characteristic ^ d'.val.fieldExponent) ^
      (lieN d'.val + (lieN d'.val + l))) : Big d l (lieN d'.val) := by
  obtain ⟨R, r1, r2, -⟩ := inndiagOrder_form d'.val d'.2
  have hit : ∀ m g, e ((⇑d.primeFrobenius)^[m] g) = (⇑d'.primeFrobenius)^[m] (e g) := by
    intro m
    induction m with
    | zero => intro g; rfl
    | succ m ih => intro g; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, he]
  refine ⟨d'.val.fieldExponent, hm, R, ?_, hc ▸ r2, ?_⟩
  · rw [← hc, ← pow_mul, ← r1, ← card_XF hO hQ d' hd']
    refine Nat.card_congr (e.toEquiv.subtypeEquiv fun g ↦ ?_)
    change _ ↔ d'.steinberg (e g) = e g
    rw [hs, ← hit]
    exact e.injective.eq_iff.symm
  · rw [r1, pow_mul, pow_add] at hR
    rw [← hc]
    exact Nat.le_of_mul_le_mul_left hR (pow_pos (pow_pos d'.val.characteristic_prime.pos _) _)

theorem rank_of_big (hL : Ext_LangSteinberg) (hU : Ext_UnipotentCount) (hTC : Ext_TorusCount)
    (hTP : Ext_TorusParametrization) (hTO : Ext_TorusOrder) {d : ValidLieTypeIndex} {N : ℕ}
    {ι : d.AmbientGroup →* GL (Fin N) d.Closure} (h : Real d N ι) {l M : ℕ} (hl : l ≤ 8)
    (hb : Big d l M) : ∀ T, IsMaxTorus T ι.range → ∃ r, IsRank T r ∧ r ≤ l := by
  intro T hT
  obtain ⟨m, hm, R, h1, h2, h3⟩ := hb
  have hp := d.val.characteristic_prime
  set p := d.val.characteristic with hpd
  let F := frobSub ι.range m (frobGL_mem h.fr m)
  have hF : IsSteinberg p F := steinberg_frobSub _ (by omega) _
  have hcard : Nat.card (fixedPts F) = (p ^ m) ^ M * R := by
    rw [← h1]
    exact card_fixed_iota h (f := (⇑d.primeFrobenius)^[m]) (fun g ↦ prime_iter h m g)
  have hR0 : R ≠ 0 := by rintro rfl; exact h2 (dvd_zero _)
  have hfac : p ^ (Nat.card (fixedPts F)).factorization p = (p ^ m) ^ M := by
    rw [hcard, Nat.factorization_mul (pow_ne_zero _ (pow_ne_zero _ hp.ne_zero)) hR0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd h2, add_zero, ← pow_mul, hp.factorization_pow,
      Finsupp.single_eq_same]
  have hq : 2 ^ 10 ≤ p ^ m := (Nat.pow_le_pow_right two_pos hm).trans (Nat.pow_le_pow_left hp.two_le m)
  have hqr : (1024 : ℝ) ≤ (p : ℝ) ^ m := by exact_mod_cast hq
  refine rank_le_gen hL hU hTC hTP hTO h.cen h.fr h.red hF (n := 1) le_rfl (by omega : 1 ≤ m)
    (fun x ↦ rfl) (ρ := (p : ℝ) ^ m) (by linarith) (pow_one _) ?_ hT
  rw [hfac, hcard]
  push_cast
  have hR' : (R : ℝ) ≤ ((p : ℝ) ^ m) ^ (M + l) := by exact_mod_cast h3
  set x := (p : ℝ) ^ m with hx
  have hx0 : 0 < x := by linarith
  have h4 : x ^ l ≤ 2 ^ l * (x - 1) ^ l := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hx0.le (by linarith) l
  have h5 : (2 : ℝ) ^ l ≤ 256 := by
    calc (2 : ℝ) ^ l ≤ 2 ^ 8 := pow_le_pow_right₀ (by norm_num) hl
      _ = 256 := by norm_num
  have h6 : 0 < (x - 1) ^ l := pow_pos (by linarith) l
  have h7 : x ^ l < (x - 1) ^ (l + 1) := by
    calc x ^ l ≤ 2 ^ l * (x - 1) ^ l := h4
      _ ≤ 256 * (x - 1) ^ l := mul_le_mul_of_nonneg_right h5 h6.le
      _ < (x - 1) * (x - 1) ^ l := mul_lt_mul_of_pos_right (by linarith) h6
      _ = _ := by ring
  have h8 : 0 < x ^ M := pow_pos hx0 M
  calc x ^ M * R ≤ x ^ M * x ^ (M + l) := mul_le_mul_of_nonneg_left hR' h8.le
    _ = (x ^ M) ^ 2 * x ^ l := by ring
    _ < _ := mul_lt_mul_of_pos_left h7 (by positivity)

end Kourovka.Blueprint.TB4
