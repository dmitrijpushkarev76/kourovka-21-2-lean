import KourovkaLean.TrackF.OrbitL
import KourovkaLean.Item2.Reps

/-!
# TEXT M, Lemma 2.5: the rank lemma

The proof is by induction on the dimension, for a group `G` that acts on `V` with scalar commutators and
scalar `m`-th powers; `S` is the subgroup of the elements that act by scalars. Two elements that do not
commute split off a factor `m` of the dimension and `m²` of the index.
-/

namespace Kourovka.Blueprint.TF

open TauCeti Allowed Subgroup Module
open Item4 (Fbar)

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

section

variable {V : Type} [AddCommGroup V] [Module (Fbar ℓ) V] [FiniteDimensional (Fbar ℓ) V]

theorem natCast_ne {m : ℕ} (hm : m.Prime) (hml : m ≠ ℓ) : (m : Fbar ℓ) ≠ 0 := by
  rw [ne_eq, CharP.cast_eq_zero_iff (Fbar ℓ) ℓ]
  exact fun h ↦ hml ((Nat.prime_dvd_prime_iff_eq hℓ.out hm).1 h).symm

/-- An eigenvector inside a nonzero invariant subspace. -/
theorem eigen_in (T : End (Fbar ℓ) V) (U : Submodule (Fbar ℓ) V) (hU : U ≠ ⊥)
    (hT : ∀ v ∈ U, T v ∈ U) : ∃ (c : Fbar ℓ) (v : V), v ∈ U ∧ v ≠ 0 ∧ T v = c • v := by
  haveI := Submodule.nontrivial_iff_ne_bot.2 hU
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (T.restrict hT)
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  refine ⟨c, v, v.2, fun h ↦ hv.2 (Subtype.ext h), ?_⟩
  exact congrArg Subtype.val hv.apply_eq_smul

/-- `T^m` scalar, one eigenvalue: `T` is a scalar. -/
theorem scalar_of_one_eigenvalue {m : ℕ} (hm : m.Prime) (hml : m ≠ ℓ) (T : End (Fbar ℓ) V)
    {a c : Fbar ℓ} (hT : T ^ m = a • 1) (hc : c ≠ 0)
    (h : ∀ (b : Fbar ℓ) (v : V), v ≠ 0 → T v = b • v → b = c) : T = c • 1 := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact LinearMap.ext fun v ↦ Subsingleton.elim _ _
  set U : End (Fbar ℓ) V := c⁻¹ • T with hU
  have hTU : T = c • U := by rw [hU, smul_smul, mul_inv_cancel₀ hc, one_smul]
  have hUe : ∀ (b : Fbar ℓ) (v : V), v ≠ 0 → U v = b • v → b = 1 := by
    intro b v hv hb
    have h1 : T v = (c * b) • v := by rw [hTU, LinearMap.smul_apply, hb, smul_smul]
    have h2 := h _ v hv h1
    exact mul_left_cancel₀ hc (h2.trans (mul_one c).symm)
  have pw : ∀ v, U v = v → ∀ k : ℕ, (U ^ k) v = v := fun v hv k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, Module.End.mul_apply, hv, ih]
  have hUm : U ^ m = 1 := by
    obtain ⟨b, v, -, hv, hb⟩ := eigen_in U ⊤ top_ne_bot fun _ _ ↦ trivial
    obtain rfl := hUe b v hv hb
    rw [one_smul] at hb
    have h1 : U ^ m = ((c⁻¹) ^ m * a) • 1 := by rw [hU, smul_pow, hT, smul_smul]
    have h2 := pw v hb m
    rw [h1, LinearMap.smul_apply, Module.End.one_apply] at h2
    have h4 : (c⁻¹) ^ m * a = 1 := smul_left_injective _ hv (by simpa using h2)
    rw [h1, h4, one_smul]
  set N : End (Fbar ℓ) V := ∑ i ∈ Finset.range m, U ^ i with hN
  have hNU : N * (U - 1) = 0 := by rw [hN, geom_sum_mul, hUm, sub_self]
  have hcom : N * U = U * N := by
    rw [hN, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (pow_succ U i).symm.trans (pow_succ' U i)
  have hker : LinearMap.ker N = ⊥ := by
    by_contra hk
    obtain ⟨b, v, hvN, hv, hb⟩ := eigen_in U (LinearMap.ker N) hk fun v hv ↦ by
      rw [LinearMap.mem_ker] at hv ⊢
      rw [← Module.End.mul_apply, hcom, Module.End.mul_apply, hv, map_zero]
    obtain rfl := hUe b v hv hb
    rw [one_smul] at hb
    have h4 : N v = (m : Fbar ℓ) • v := by
      rw [hN, LinearMap.sum_apply, Finset.sum_congr rfl fun i _ ↦ pw v hb i, Finset.sum_const,
        Finset.card_range, Nat.cast_smul_eq_nsmul]
    rw [LinearMap.mem_ker, h4] at hvN
    exact hv ((smul_eq_zero.1 hvN).resolve_left (natCast_ne hm hml))
  have h1 : U = 1 := by
    refine LinearMap.ext fun v ↦ sub_eq_zero.1 ?_
    have h2 : (U - 1) v ∈ LinearMap.ker N := by
      rw [LinearMap.mem_ker, ← Module.End.mul_apply, hNU]; rfl
    rw [hker, Submodule.mem_bot] at h2
    exact h2
  rw [hTU, h1]

end

/-- The index of a subgroup above `S` is a power of `m`. -/
theorem index_pow {G : Type} [Group G] {S S' : Subgroup G} {m k : ℕ} (hm : m.Prime) (h : S ≤ S')
    (hS : S.index = m ^ k) : ∃ k', S'.index = m ^ k' := by
  obtain ⟨k', -, h1⟩ := (Nat.dvd_prime_pow hm).1 (hS ▸ index_dvd_of_le h)
  exact ⟨k', h1⟩

theorem rho_ne {G V : Type} [Group G] [AddCommGroup V] [Module (Fbar ℓ) V]
    (ρ : G →* End (Fbar ℓ) V) (g : G) {v : V} (hv : v ≠ 0) : ρ g v ≠ 0 := by
  intro h
  apply hv
  have : ρ g⁻¹ (ρ g v) = v := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
  rw [← this, h, map_zero]

/-- The elements that act by scalars. -/
def scalars {G V : Type} [Group G] [AddCommGroup V] [Module (Fbar ℓ) V]
    (τ : G →* End (Fbar ℓ) V) : Subgroup G where
  carrier := {g | ∃ c : Fbar ℓ, τ g = c • 1}
  one_mem' := ⟨1, by rw [map_one, one_smul]⟩
  mul_mem' := by
    rintro a b ⟨c, hc⟩ ⟨c', hc'⟩
    exact ⟨c * c', by rw [map_mul, hc, hc', smul_mul_smul_comm, mul_one]⟩
  inv_mem' := by
    rintro a ⟨c, hc⟩
    by_cases hc0 : c = 0
    · refine ⟨0, ?_⟩
      have h1 : (1 : End (Fbar ℓ) V) = 0 := by
        rw [← map_one τ, ← mul_inv_cancel a, map_mul, hc, hc0, zero_smul, zero_mul]
      rw [zero_smul, ← mul_one (τ a⁻¹), h1, mul_zero]
    · refine ⟨c⁻¹, ?_⟩
      have h1 : τ a * τ a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      rw [hc, smul_mul_assoc, one_mul] at h1
      rw [← h1, smul_smul, inv_mul_cancel₀ hc0, one_smul]

theorem mem_scalars {G V : Type} [Group G] [AddCommGroup V] [Module (Fbar ℓ) V]
    (τ : G →* End (Fbar ℓ) V) (g : G) : g ∈ scalars τ ↔ ∃ c : Fbar ℓ, τ g = c • 1 := Iff.rfl

/-- The commuting case: `k + 1 ≤ dim V`. -/
theorem rank_comm {m : ℕ} (hm : m.Prime) (hml : m ≠ ℓ) (n : ℕ) : ∀ (V : Type) [AddCommGroup V]
    [Module (Fbar ℓ) V] [FiniteDimensional (Fbar ℓ) V], finrank (Fbar ℓ) V = n → 0 < n →
    ∀ (G : Type) [Group G] (ρ : G →* End (Fbar ℓ) V) (S : Subgroup G) (k : ℕ),
      (∀ g, g ∈ S ↔ ∃ c : Fbar ℓ, ρ g = c • 1) → (∀ g, ∃ c : Fbar ℓ, ρ g ^ m = c • 1) →
      (∀ g h, ρ g * ρ h = ρ h * ρ g) → S.index = m ^ k → k + 1 ≤ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ _ hn hn0 G _ ρ S k hS hpow hcom hk
  haveI : Nontrivial V := Module.finrank_pos_iff.1 (by rw [hn]; exact hn0)
  by_cases hT : S = ⊤
  · rw [hT, index_top] at hk
    have : k = 0 := by
      by_contra h; have := Nat.one_lt_pow h hm.one_lt; omega
    omega
  obtain ⟨g, hg⟩ : ∃ g, g ∉ S := by
    by_contra h; push Not at h; exact hT ((eq_top_iff' S).2 h)
  obtain ⟨c, v₀, -, hv₀, hc⟩ := eigen_in (ρ g) ⊤ top_ne_bot fun _ _ ↦ trivial
  let W := (ρ g).eigenspace c
  have hWinv : ∀ h, ∀ w ∈ W, ρ h w ∈ W := fun h w hw ↦ by
    rw [End.mem_eigenspace_iff] at hw ⊢
    rw [← Module.End.mul_apply, hcom, Module.End.mul_apply, hw, map_smul]
  have hW0 : W ≠ ⊥ := fun h ↦ by
    have h1 : v₀ ∈ W := End.mem_eigenspace_iff.2 hc
    rw [h] at h1
    exact hv₀ ((Submodule.mem_bot _).1 h1)
  have hW1 : W ≠ ⊤ := fun h ↦ hg ((hS g).2 ⟨c, LinearMap.ext fun v ↦ by
    have : v ∈ W := by rw [h]; trivial
    rw [End.mem_eigenspace_iff] at this
    rw [this]; rfl⟩)
  have d1 : finrank (Fbar ℓ) W < n := hn ▸ Submodule.finrank_lt hW1
  haveI nW : Nontrivial W := Submodule.nontrivial_iff_ne_bot.2 hW0
  have d0 : 0 < finrank (Fbar ℓ) W := finrank_pos
  have d2 := Submodule.finrank_quotient_add_finrank W
  rw [hn] at d2
  haveI nQ : Nontrivial (V ⧸ W) := (Module.finrank_pos_iff (R := Fbar ℓ)).1 (by omega)
  let ρ1 := subRep ρ W hWinv
  let ρ2 := quotRep ρ W hWinv
  have e1 : ∀ g (w : W), ((ρ1 g w : W) : V) = ρ g w := fun _ _ ↦ rfl
  have e2 : ∀ g (v : V), ρ2 g (W.mkQ v) = W.mkQ (ρ g v) := fun _ _ ↦ rfl
  let S1 := scalars ρ1
  let S2 := scalars ρ2
  have hS1 : S ≤ S1 := fun h hh ↦ by
    obtain ⟨c, hc⟩ := (hS h).1 hh
    exact ⟨c, LinearMap.ext fun w ↦ Subtype.ext (by rw [e1, hc]; rfl)⟩
  have hS2 : S ≤ S2 := fun h hh ↦ by
    obtain ⟨c, hc⟩ := (hS h).1 hh
    refine ⟨c, LinearMap.ext fun w ↦ ?_⟩
    obtain ⟨v, rfl⟩ := W.mkQ_surjective w
    rw [e2, hc]; rfl
  obtain ⟨k1, hk1⟩ := index_pow hm hS1 hk
  obtain ⟨k2, hk2⟩ := index_pow hm hS2 hk
  have pow1 : ∀ h, ∃ c : Fbar ℓ, ρ1 h ^ m = c • 1 := fun h ↦ by
    obtain ⟨c, hc⟩ := hpow h
    refine ⟨c, LinearMap.ext fun w ↦ Subtype.ext ?_⟩
    rw [← map_pow, e1, map_pow, hc]; rfl
  have pow2 : ∀ h, ∃ c : Fbar ℓ, ρ2 h ^ m = c • 1 := fun h ↦ by
    obtain ⟨c, hc⟩ := hpow h
    refine ⟨c, LinearMap.ext fun w ↦ ?_⟩
    obtain ⟨v, rfl⟩ := W.mkQ_surjective w
    rw [← map_pow, e2, map_pow, hc]; rfl
  have i1 := ih _ d1 W rfl d0 G ρ1 S1 k1 (mem_scalars ρ1) pow1 (fun a b ↦ LinearMap.ext fun w ↦
    Subtype.ext (congrArg (fun T : End (Fbar ℓ) V ↦ T w) (hcom a b))) hk1
  have i2 := ih _ (by omega : finrank (Fbar ℓ) (V ⧸ W) < n) (V ⧸ W) rfl (by omega) G ρ2 S2 k2
    (mem_scalars ρ2) pow2 (fun a b ↦ LinearMap.ext fun w ↦ by
      obtain ⟨v, rfl⟩ := W.mkQ_surjective w
      exact congrArg (fun T : End (Fbar ℓ) V ↦ W.mkQ (T v)) (hcom a b)) hk2
  -- `|S1 ∩ S2 : S| ≤ m`
  have h3 : S.relIndex (S1 ⊓ S2) ≤ m := by
    haveI : NeZero m := ⟨hm.ne_zero⟩
    obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
    obtain ⟨u₀, hu₀⟩ := exists_ne (0 : V ⧸ W)
    choose c1 hc1 using fun x : ↥(S1 ⊓ S2) ↦ (mem_inf.1 x.2).1
    choose c2 hc2 using fun x : ↥(S1 ⊓ S2) ↦ (mem_inf.1 x.2).2
    have n1 : ∀ x, c1 x ≠ 0 := fun x h ↦ rho_ne ρ1 x hw₀ (by rw [hc1, h, zero_smul]; rfl)
    have n2 : ∀ x, c2 x ≠ 0 := fun x h ↦ rho_ne ρ2 x hu₀ (by rw [hc2, h, zero_smul]; rfl)
    have m1 : ∀ x y, c1 (x * y) = c1 x * c1 y := fun x y ↦ by
      have h1 := hc1 (x * y)
      rw [coe_mul, map_mul, hc1, hc1, smul_mul_smul_comm, mul_one] at h1
      have h2 := congrArg (fun T : End (Fbar ℓ) W ↦ T w₀) h1
      exact (smul_left_injective _ hw₀ h2).symm
    have m2 : ∀ x y, c2 (x * y) = c2 x * c2 y := fun x y ↦ by
      have h1 := hc2 (x * y)
      rw [coe_mul, map_mul, hc2, hc2, smul_mul_smul_comm, mul_one] at h1
      have h2 := congrArg (fun T : End (Fbar ℓ) (V ⧸ W) ↦ T u₀) h1
      exact (smul_left_injective _ hu₀ h2).symm
    let χ : ↥(S1 ⊓ S2) →* (Fbar ℓ)ˣ := MonoidHom.mk' (fun x ↦ Units.mk0 (c1 x / c2 x)
      (div_ne_zero (n1 x) (n2 x))) fun x y ↦ Units.ext (by
        rw [Units.val_mul, Units.val_mk0, Units.val_mk0, Units.val_mk0, m1, m2, mul_div_mul_comm])
    have hχv : ∀ x, (χ x : Fbar ℓ) = c1 x / c2 x := fun _ ↦ rfl
    have hχ : χ.ker = S.subgroupOf (S1 ⊓ S2) := by
      ext x
      rw [mem_subgroupOf, hS, MonoidHom.mem_ker]
      constructor
      · intro h
        have h1 : c1 x = c2 x := by
          have h0 := hχv x
          rw [h, Units.val_one] at h0
          exact (div_eq_one_iff_eq (n2 x)).1 h0.symm
        obtain ⟨a, ha⟩ := hpow x
        refine ⟨c1 x, scalar_of_one_eigenvalue hm hml _ ha (n1 x) fun b v hv hb ↦ ?_⟩
        by_cases hvW : v ∈ W
        · have h2 := congrArg (fun T : End (Fbar ℓ) W ↦ ((T ⟨v, hvW⟩ : W) : V)) (hc1 x)
          have h3 : ρ x v = c1 x • v := h2
          rw [hb] at h3
          exact smul_left_injective _ hv h3
        · have h2 := congrArg (fun T : End (Fbar ℓ) (V ⧸ W) ↦ T (W.mkQ v)) (hc2 x)
          have h3 : W.mkQ (ρ x v) = c2 x • W.mkQ v := h2
          rw [hb, map_smul] at h3
          rw [h1]
          exact smul_left_injective _ (fun h ↦ hvW ((Submodule.Quotient.mk_eq_zero W).1 h)) h3
      · rintro ⟨c, hc⟩
        have h1 : c1 x = c := by
          have h2 := congrArg (fun T : End (Fbar ℓ) W ↦ ((T w₀ : W) : V)) (hc1 x)
          have h3 : ρ x w₀ = c1 x • (w₀ : V) := h2
          rw [hc] at h3
          exact (smul_left_injective _ (fun h ↦ hw₀ (Subtype.ext h)) h3).symm
        have h2 : c2 x = c := by
          obtain ⟨v, rfl⟩ := W.mkQ_surjective u₀
          have h2 := congrArg (fun T : End (Fbar ℓ) (V ⧸ W) ↦ T (W.mkQ v)) (hc2 x)
          have h3 : W.mkQ (ρ x v) = c2 x • W.mkQ v := h2
          rw [hc] at h3
          exact (smul_left_injective _ hu₀ (h3 : c • W.mkQ v = _)).symm
        refine Units.ext ?_
        rw [hχv, h1, h2, Units.val_one, div_self]
        rw [← h1]; exact n1 x
    have hr : χ.range ≤ rootsOfUnity m (Fbar ℓ) := by
      rintro _ ⟨x, rfl⟩
      rw [mem_rootsOfUnity, ← map_pow]
      have h1 : x ^ m ∈ χ.ker := by
        rw [hχ, mem_subgroupOf, hS, coe_pow, map_pow]; exact hpow _
      exact h1
    calc S.relIndex (S1 ⊓ S2) = χ.ker.index := by rw [hχ]; rfl
      _ = Nat.card χ.range := index_ker _
      _ ≤ Nat.card (rootsOfUnity m (Fbar ℓ)) := Nat.le_of_dvd Nat.card_pos (card_dvd_of_le hr)
      _ ≤ m := card_rootsOfUnity (Fbar ℓ) m
  have h4 : S.index ≤ m * (m ^ k1 * m ^ k2) := by
    rw [← relIndex_mul_index (le_inf hS1 hS2)]
    refine Nat.mul_le_mul h3 ?_
    rw [← hk1, ← hk2]; exact index_inf_le
  rw [hk, ← pow_add, ← pow_succ'] at h4
  have := (Nat.pow_le_pow_iff_right hm.one_lt).1 h4
  omega

set_option maxHeartbeats 1000000 in
-- one induction step with many equations between scalars
theorem rank_core {m : ℕ} (hm : m.Prime) (hml : m ≠ ℓ) (n : ℕ) : ∀ (V : Type) [AddCommGroup V]
    [Module (Fbar ℓ) V] [FiniteDimensional (Fbar ℓ) V], finrank (Fbar ℓ) V = n → 0 < n →
    ∀ (G : Type) [Group G] (ρ : G →* End (Fbar ℓ) V) (S : Subgroup G) (k : ℕ),
      (∀ g, g ∈ S ↔ ∃ c : Fbar ℓ, ρ g = c • 1) → (∀ g, ∃ c : Fbar ℓ, ρ g ^ m = c • 1) →
      (∀ g h, ∃ c : Fbar ℓ, ρ g * ρ h = c • (ρ h * ρ g)) → S.index = m ^ k →
        ∃ s, 2 * s ≤ k ∧ m ^ s * (k - 2 * s + 1) ≤ n := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ _ hn hn0 G _ ρ S k hS hpow hcom hk
  haveI : Nontrivial V := Module.finrank_pos_iff.1 (by rw [hn]; exact hn0)
  by_cases hab : ∀ g h, ρ g * ρ h = ρ h * ρ g
  · have := rank_comm hm hml n V hn hn0 G ρ S k hS hpow hab hk
    exact ⟨0, by omega, by simpa using this⟩
  push Not at hab
  obtain ⟨x, y, hxy⟩ := hab
  haveI : NeZero m := ⟨hm.ne_zero⟩
  obtain ⟨v₁, hv₁⟩ := exists_ne (0 : V)
  have hinj : ∀ g h, ρ g * ρ h ≠ 0 := fun g h h0 ↦ by
    rw [← map_mul] at h0
    exact rho_ne ρ (g * h) hv₁ (by rw [h0]; rfl)
  choose cc hcc using hcom
  have ccu : ∀ {g h} {c : Fbar ℓ}, ρ g * ρ h = c • (ρ h * ρ g) → c = cc g h := fun {g h c} e ↦
    smul_left_injective (Fbar ℓ) (hinj h g) (e.symm.trans (hcc g h))
  have cc0 : ∀ g h, cc g h ≠ 0 := fun g h h0 ↦ hinj g h (by rw [hcc, h0, zero_smul])
  have ccm : ∀ g g' h, cc (g * g') h = cc g h * cc g' h := fun g g' h ↦ by
    refine (ccu ?_).symm
    calc ρ (g * g') * ρ h = ρ g * (ρ g' * ρ h) := by rw [map_mul, mul_assoc]
      _ = cc g' h • ((ρ g * ρ h) * ρ g') := by rw [hcc g' h, mul_smul_comm, mul_assoc]
      _ = (cc g h * cc g' h) • (ρ h * ρ (g * g')) := by
        rw [hcc g h, smul_mul_assoc, smul_smul, mul_comm (cc g' h), map_mul, mul_assoc]
  have ccs : ∀ g ∈ S, ∀ h, cc g h = 1 := fun g hg h ↦ by
    obtain ⟨c, hc⟩ := (hS g).1 hg
    refine (ccu ?_).symm
    rw [hc, one_smul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  have cci : ∀ g h, cc g h * cc h g = 1 := fun g h ↦ by
    have h1 := hcc g h
    rw [hcc h g, smul_smul] at h1
    have h2 : (1 : Fbar ℓ) • (ρ g * ρ h) = (cc g h * cc h g) • (ρ g * ρ h) := by rw [one_smul]; exact h1
    exact (smul_left_injective (Fbar ℓ) (hinj g h) h2).symm
  have ccg : ∀ g, cc g g = 1 := fun g ↦ (ccu (by rw [one_smul])).symm
  have hSm : ∀ g, g ^ m ∈ S := fun g ↦ by rw [hS, map_pow]; exact hpow g
  let Χ : G →* (Fbar ℓ)ˣ × (Fbar ℓ)ˣ := MonoidHom.mk' (fun g ↦
    (Units.mk0 (cc g x) (cc0 g x), Units.mk0 (cc g y) (cc0 g y))) fun g h ↦
      Prod.ext (Units.ext (ccm g h x)) (Units.ext (ccm g h y))
  let G' := Χ.ker
  have mG' : ∀ g, g ∈ G' ↔ cc g x = 1 ∧ cc g y = 1 := fun g ↦ by
    rw [MonoidHom.mem_ker]
    constructor
    · intro h
      exact ⟨congrArg (fun p : (Fbar ℓ)ˣ × (Fbar ℓ)ˣ ↦ (p.1 : Fbar ℓ)) h,
        congrArg (fun p : (Fbar ℓ)ˣ × (Fbar ℓ)ˣ ↦ (p.2 : Fbar ℓ)) h⟩
    · rintro ⟨h1, h2⟩; exact Prod.ext (Units.ext h1) (Units.ext h2)
  have hSG' : S ≤ G' := fun g hg ↦ (mG' g).2 ⟨ccs g hg x, ccs g hg y⟩
  set ζ := cc x y with hζ
  have hζ1 : ζ ≠ 1 := fun h ↦ hxy (by rw [hcc x y, ← hζ, h, one_smul])
  have ccp : ∀ g h (i : ℕ), cc (g ^ i) h = cc g h ^ i := fun g h i ↦ by
    induction i with
    | zero => rw [pow_zero, pow_zero]; exact ccs 1 (one_mem S) h
    | succ i ihi => rw [pow_succ, ccm, ihi, pow_succ]
  have hζm : ζ ^ m = 1 := by rw [hζ, ← ccp]; exact ccs _ (hSm x) y
  haveI : Fact m.Prime := ⟨hm⟩
  have hζo : orderOf ζ = m := orderOf_eq_prime hζm hζ1
  have hyx : cc y x = ζ⁻¹ := eq_inv_of_mul_eq_one_right (cci x y)
  -- `|G : G'| = m²`
  have hidx : G'.index = m ^ 2 := by
    rw [index_ker]
    refine le_antisymm ?_ ?_
    · have h1 : Χ.range ≤ (rootsOfUnity m (Fbar ℓ)).prod (rootsOfUnity m (Fbar ℓ)) := by
        rintro _ ⟨g, rfl⟩
        have h2 : Χ g ^ m = 1 := by rw [← map_pow]; exact hSG' (hSm g)
        exact mem_prod.2 ⟨(mem_rootsOfUnity _ _).2 (congrArg Prod.fst h2),
          (mem_rootsOfUnity _ _).2 (congrArg Prod.snd h2)⟩
      haveI : Finite ((rootsOfUnity m (Fbar ℓ)).prod (rootsOfUnity m (Fbar ℓ))) :=
        Finite.of_equiv _ (prodEquiv _ _).symm.toEquiv
      refine (Nat.le_of_dvd Nat.card_pos (card_dvd_of_le h1)).trans ?_
      rw [Nat.card_congr (prodEquiv _ _).toEquiv, Nat.card_prod, pow_two]
      exact Nat.mul_le_mul (card_rootsOfUnity _ m) (card_rootsOfUnity _ m)
    · let θ : Fin m × Fin m → Χ.range := fun p ↦ ⟨Χ (x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ)), _, rfl⟩
      have hθ : Function.Injective θ := by
        rintro ⟨i, j⟩ ⟨i', j'⟩ h
        have h1 := congrArg Subtype.val h
        have h2 : cc (x ^ (i : ℕ) * y ^ (j : ℕ)) x = cc (x ^ (i' : ℕ) * y ^ (j' : ℕ)) x :=
          congrArg (fun p : (Fbar ℓ)ˣ × (Fbar ℓ)ˣ ↦ (p.1 : Fbar ℓ)) h1
        have h3 : cc (x ^ (i : ℕ) * y ^ (j : ℕ)) y = cc (x ^ (i' : ℕ) * y ^ (j' : ℕ)) y :=
          congrArg (fun p : (Fbar ℓ)ˣ × (Fbar ℓ)ˣ ↦ (p.2 : Fbar ℓ)) h1
        rw [ccm, ccm, ccp, ccp, ccp, ccp, ccg, one_pow, one_pow, one_mul, one_mul, hyx, inv_pow,
          inv_pow, inv_inj] at h2
        rw [ccm, ccm, ccp, ccp, ccp, ccp, ccg, one_pow, one_pow, mul_one, mul_one, ← hζ] at h3
        have inj : ∀ a b : Fin m, ζ ^ (a : ℕ) = ζ ^ (b : ℕ) → a = b := fun a b hab ↦
          Fin.ext (pow_injOn_Iio_orderOf (by rw [hζo]; exact a.2) (by rw [hζo]; exact b.2) hab)
        exact Prod.ext (inj _ _ h3) (inj _ _ h2)
      haveI : Finite Χ.range := by
        have h1 : G'.index ≠ 0 := ne_zero_of_dvd_ne_zero (by rw [hk]; exact pow_ne_zero _ hm.ne_zero)
          (index_dvd_of_le hSG')
        rw [index_ker] at h1
        exact Nat.finite_of_card_ne_zero h1
      have := Nat.card_le_card_of_injective θ hθ
      rwa [Nat.card_prod, Nat.card_fin, ← pow_two] at this
  have h5 : S.relIndex G' * m ^ 2 = m ^ k := by rw [← hidx, relIndex_mul_index hSG', hk]
  have hk2 : 2 ≤ k := (Nat.pow_dvd_pow_iff_le_right hm.one_lt).1 ⟨_, by rw [← h5, mul_comm]⟩
  have h6 : (S.subgroupOf G').index = m ^ (k - 2) := by
    refine Nat.eq_of_mul_eq_mul_right (pow_pos hm.pos 2) (h5.trans ?_)
    rw [← pow_add]; congr 1; omega
  -- an eigenspace of `x`
  obtain ⟨c, v₀, -, hv₀, hc⟩ := eigen_in (ρ x) ⊤ top_ne_bot fun _ _ ↦ trivial
  have hc0 : c ≠ 0 := fun h ↦ rho_ne ρ x hv₀ (by rw [hc, h, zero_smul])
  let W := (ρ x).eigenspace c
  have mW : ∀ v, v ∈ W ↔ ρ x v = c • v := fun v ↦ End.mem_eigenspace_iff
  have hW0 : W ≠ ⊥ := fun h ↦ hv₀ ((Submodule.mem_bot _).1 (h ▸ (mW v₀).2 hc))
  have hWinv : ∀ h : G', ∀ w ∈ W, (ρ.comp G'.subtype) h w ∈ W := fun h w hw ↦ by
    rw [mW] at hw ⊢
    have h1 := hcc h x
    rw [((mG' h).1 h.2).1, one_smul] at h1
    change ρ x (ρ h w) = c • ρ h w
    rw [← Module.End.mul_apply, ← h1, Module.End.mul_apply, hw, map_smul]
  -- `y^i` moves the eigenspace
  have hmove : ∀ (i : ℕ) (b : Fbar ℓ) (v : V), ρ x v = b • v →
      ρ x (ρ (y ^ i) v) = (ζ ^ i * b) • ρ (y ^ i) v := by
    intro i b v hv
    have h1 := hcc x (y ^ i)
    have h2 : cc x (y ^ i) = ζ ^ i := by
      have h3 := cci x (y ^ i)
      rw [ccp, hyx, inv_pow] at h3
      exact (mul_inv_eq_one₀ (pow_ne_zero _ (cc0 x y))).1 h3
    rw [h2] at h1
    rw [← Module.End.mul_apply, h1, LinearMap.smul_apply, Module.End.mul_apply, hv, map_smul, smul_smul]
  have hdim : finrank (Fbar ℓ) W * m ≤ n := by
    have h3 : Function.Injective fun i : Fin m ↦ fun _ : Unit ↦ ζ ^ (i : ℕ) * c := fun a b hab ↦
      Fin.ext (pow_injOn_Iio_orderOf (by rw [hζo]; exact a.2) (by rw [hζo]; exact b.2)
        (mul_right_cancel₀ hc0 (congrFun hab ())))
    have h1 := card_mul_le_finrank (κ := Unit) (fun _ ↦ ρ x) (fun _ _ ↦ Commute.refl _)
      (Set.range fun i : Fin m ↦ fun _ : Unit ↦ ζ ^ (i : ℕ) * c) (Set.finite_range _)
      (finrank (Fbar ℓ) W) (by
        rintro _ ⟨i, rfl⟩
        have h2 : (⨅ _ : Unit, (ρ x).eigenspace (ζ ^ (i : ℕ) * c)) =
          (ρ x).eigenspace (ζ ^ (i : ℕ) * c) := iInf_const
        change _ ≤ finrank (Fbar ℓ) ↥(⨅ _ : Unit, (ρ x).eigenspace (ζ ^ (i : ℕ) * c))
        rw [h2]
        refine LinearMap.finrank_le_finrank_of_injective
          (f := ((ρ (y ^ (i : ℕ))).comp W.subtype).codRestrict _
            fun w ↦ End.mem_eigenspace_iff.2 (hmove i c w ((mW w).1 w.2))) ?_
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro w hw
        by_contra hw0
        exact rho_ne ρ (y ^ (i : ℕ)) (fun h ↦ hw0 (Subtype.ext h)) (congrArg Subtype.val hw))
    rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective h3, Nat.card_fin, hn] at h1
    exact h1
  have d0 : 0 < finrank (Fbar ℓ) W := by
    haveI := Submodule.nontrivial_iff_ne_bot.2 hW0; exact finrank_pos
  have hm2 := hm.two_le
  have hsc : ∀ h : G', h ∈ S.subgroupOf G' ↔
      ∃ b : Fbar ℓ, subRep (ρ.comp G'.subtype) W hWinv h = b • 1 := by
    intro h
    rw [mem_subgroupOf, hS]
    constructor
    · rintro ⟨b, hb⟩
      exact ⟨b, LinearMap.ext fun w ↦ Subtype.ext (by
        change ρ h w = _
        rw [hb]; rfl)⟩
    · rintro ⟨b, hb⟩
      have hbW : ∀ w ∈ W, ρ h w = b • w := fun w hw ↦
        congrArg (fun T : End (Fbar ℓ) W ↦ ((T ⟨w, hw⟩ : W) : V)) hb
      have hb0 : b ≠ 0 := fun h0 ↦ rho_ne ρ h hv₀ (by rw [hbW v₀ ((mW v₀).2 hc), h0, zero_smul])
      obtain ⟨a, ha⟩ := hpow h
      refine ⟨b, scalar_of_one_eigenvalue hm hml _ ha hb0 fun b' v hv hb' ↦ ?_⟩
      have hcx := hcc h x
      have hcy := hcc h y
      rw [((mG' h).1 h.2).1, one_smul] at hcx
      rw [((mG' h).1 h.2).2, one_smul] at hcy
      let U := (ρ h).eigenspace b'
      have mU : ∀ v, v ∈ U ↔ ρ h v = b' • v := fun v ↦ End.mem_eigenspace_iff
      have hUx : ∀ u ∈ U, ρ x u ∈ U := fun u hu ↦ by
        rw [mU] at hu ⊢
        rw [← Module.End.mul_apply, hcx, Module.End.mul_apply, hu, map_smul]
      have hUy : ∀ (i : ℕ), ∀ u ∈ U, ρ (y ^ i) u ∈ U := fun i ↦ by
        induction i with
        | zero => intro u hu; rw [pow_zero, map_one]; exact hu
        | succ i ihi =>
          intro u hu
          rw [pow_succ', map_mul, Module.End.mul_apply]
          have h1 := ihi u hu
          rw [mU] at h1 ⊢
          rw [← Module.End.mul_apply, hcy, Module.End.mul_apply, h1, map_smul]
      obtain ⟨e, u, huU, hu0, hu⟩ := eigen_in (ρ x) U
        (fun h0 ↦ hv ((Submodule.mem_bot _).1 (h0 ▸ (mU v).2 hb'))) hUx
      have pw : ∀ (b : Fbar ℓ) (v : V), ρ x v = b • v → ∀ i : ℕ, (ρ x ^ i) v = b ^ i • v := by
        intro b v hv i
        induction i with
        | zero => simp
        | succ i ihi => rw [pow_succ, Module.End.mul_apply, hv, map_smul, ihi, smul_smul, pow_succ']
      obtain ⟨a', ha'⟩ := hpow x
      have e1 : c ^ m = a' := by
        have h1 := pw c v₀ hc m
        rw [ha'] at h1
        exact (smul_left_injective _ hv₀ (h1 : a' • v₀ = _)).symm
      have e2 : e ^ m = a' := by
        have h1 := pw e u hu m
        rw [ha'] at h1
        exact (smul_left_injective _ hu0 (h1 : a' • u = _)).symm
      have he0 : e ≠ 0 := fun h0 ↦ rho_ne ρ x hu0 (by rw [hu, h0, zero_smul])
      have e3 : (c / e) ^ m = 1 := by
        rw [div_pow, e1, ← e2, div_self (pow_ne_zero _ he0)]
      have hprim : IsPrimitiveRoot ζ m := hζo ▸ IsPrimitiveRoot.orderOf ζ
      obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one e3
      have h7 := hmove i e u hu
      have h8 : ζ ^ i * e = c := by rw [hi, div_mul_cancel₀ _ he0]
      rw [h8] at h7
      have h9 := hbW _ ((mW _).2 h7)
      have h10 := (mU _).1 (hUy i u huU)
      rw [h9] at h10
      exact (smul_left_injective _ (rho_ne ρ (y ^ i) hu0) h10).symm
  obtain ⟨s, s1, s2⟩ := ih _ (by nlinarith) W rfl d0 G' (subRep (ρ.comp G'.subtype) W hWinv)
    (S.subgroupOf G') (k - 2) hsc (fun h ↦ by
      obtain ⟨b, hb⟩ := hpow h
      refine ⟨b, LinearMap.ext fun w ↦ Subtype.ext ?_⟩
      rw [← map_pow]
      change ρ ((h ^ m : G') : G) w = _
      rw [coe_pow, map_pow, hb]; rfl) (fun a b ↦ ⟨cc a b, LinearMap.ext fun w ↦ Subtype.ext
        (congrArg (fun T : End (Fbar ℓ) V ↦ T w) (hcc a b))⟩) h6
  refine ⟨s + 1, by omega, ?_⟩
  calc m ^ (s + 1) * (k - 2 * (s + 1) + 1) = m ^ s * (k - 2 - 2 * s + 1) * m := by
        rw [show k - 2 * (s + 1) = k - 2 - 2 * s by omega, pow_succ]; ring
    _ ≤ finrank (Fbar ℓ) W * m := Nat.mul_le_mul_right _ s2
    _ ≤ n := hdim

theorem _root_.Kourovka.Blueprint.lS_25 : LS_25 := by
  intro ℓ _ m k d E hm hml hd hE hab hk
  let G : Subgroup (GL (Fin d) (Fbar ℓ)) := E.comap Matrix.ProjGenLinGroup.mk
  let A := Matrix.toLinAlgEquiv' (R := Fbar ℓ) (n := Fin d)
  let ρ : G →* End (Fbar ℓ) (Fin d → Fbar ℓ) :=
    (A.toMulEquiv.toMonoidHom.comp (Units.coeHom _)).comp G.subtype
  let π : G →* E := (Matrix.ProjGenLinGroup.mk.comp G.subtype).codRestrict E fun g ↦ g.2
  have hπ : Function.Surjective π := by
    rintro ⟨e, he⟩
    obtain ⟨g, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective e
    exact ⟨⟨g, he⟩, rfl⟩
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hS : ∀ g : G, g ∈ π.ker ↔ ∃ c : Fbar ℓ, ρ g = c • 1 := by
    intro g
    have h1 : g ∈ π.ker ↔ Matrix.ProjGenLinGroup.mk (g : GL (Fin d) (Fbar ℓ)) = 1 := by
      rw [MonoidHom.mem_ker, Subtype.ext_iff]; rfl
    rw [h1, Matrix.ProjGenLinGroup.mk_eq_one, Matrix.GeneralLinearGroup.center_eq_range_scalar]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨c, LinearMap.ext fun v ↦ ?_⟩
      change ((g : GL (Fin d) (Fbar ℓ)) : Matrix (Fin d) (Fin d) (Fbar ℓ)).mulVec v = _
      rw [← hc]
      simp [Matrix.GeneralLinearGroup.scalar]
    · rintro ⟨c, hc⟩
      have hc0 : c ≠ 0 := by
        rintro rfl
        obtain ⟨v, hv⟩ := exists_ne (0 : Fin d → Fbar ℓ)
        exact rho_ne ρ g hv (by rw [hc, zero_smul]; rfl)
      refine ⟨Units.mk0 c hc0, Units.ext ?_⟩
      have h2 : A ((g : GL (Fin d) (Fbar ℓ)) : Matrix (Fin d) (Fin d) (Fbar ℓ)) = c • 1 := hc
      refine A.injective ?_
      rw [h2]
      refine LinearMap.ext fun v ↦ ?_
      change (((Matrix.GeneralLinearGroup.scalar (Fin d)) (Units.mk0 c hc0) : GL (Fin d) (Fbar ℓ)) :
        Matrix (Fin d) (Fin d) (Fbar ℓ)).mulVec v = _
      simp [Matrix.GeneralLinearGroup.scalar]
  refine rank_core hm hml d (Fin d → Fbar ℓ) (by simp) hd G ρ π.ker k hS (fun g ↦ ?_) (fun g h ↦ ?_) ?_
  · rw [← map_pow, ← hS, MonoidHom.mem_ker, map_pow]
    exact Subtype.ext (hE _ (π g).2)
  · have h1 : g * h * (h * g)⁻¹ ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul]
      exact Subtype.ext (hab _ (π g).2 _ (π h).2)
    obtain ⟨c, hc⟩ := (hS _).1 h1
    refine ⟨c, ?_⟩
    rw [← map_mul, ← map_mul, ← inv_mul_cancel_right (g * h) (h * g), map_mul, hc, smul_mul_assoc,
      one_mul]
  · rw [index_ker, MonoidHom.range_eq_top.2 hπ, card_top, hk]

end Kourovka.Blueprint.TF
