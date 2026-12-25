import KourovkaLean.External.Allowed
import TauCeti.GroupTheory.SpecificGroups.CFSG.Suzuki.Candidate

/-!
# The centre of a Sylow 2-subgroup of `Sz(q)`

`Ext_SuzukiCentre` follows from `Ext_Orders`, for every `m`. TauCeti supplies the group law of the
unipotent elements `u(a,b)`, the action of the torus on them, and the isomorphism between `d.Group`
and the group `suzukiGroup m` of `4 × 4` matrices. The order of `Sz(q)` is used only to see that the
subgroup of all `u(a,b)` is a Sylow 2-subgroup.
-/

namespace Kourovka.Proved

open TauCeti Subgroup Kourovka.Allowed

namespace SuzCentre

section Field
variable (m : ℕ)

local notation "Fq" => GaloisField 2 (2 * m + 1)

theorem card_Fq : Nat.card Fq = 2 ^ (2 * m + 1) := GaloisField.card 2 _ (by omega)

theorem pow_q (x : Fq) : x ^ 2 ^ (2 * m + 1) = x := by
  let _ : Fintype Fq := Fintype.ofFinite _
  have h := FiniteField.pow_card x
  rwa [← Nat.card_eq_fintype_card, card_Fq] at h

/-- `x ↦ x^θ` is not the identity for `m ≥ 1`. -/
theorem exists_theta_ne (hm : 1 ≤ m) : ∃ c : Fq, c ^ 2 ^ (m + 1) ≠ c := by
  by_contra! h
  let _ : Fintype Fq := Fintype.ofFinite _
  have hc : Fintype.card Fq = 2 ^ (2 * m + 1) := by rw [← Nat.card_eq_fintype_card, card_Fq]
  have h4 : 2 ^ 2 ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right two_pos (by omega)
  have hlt : 2 ^ (m + 1) < 2 ^ (2 * m + 1) := Nat.pow_lt_pow_right one_lt_two (by omega)
  have hd : Fintype.card Fq - 1 ∣ 2 ^ (m + 1) - 1 := by
    rw [← FiniteField.forall_pow_eq_one_iff Fq]
    intro x
    have hx : x ^ 2 ^ (m + 1) = x := Units.ext (by simpa using h x)
    rw [pow_sub _ (by omega), hx, pow_one, mul_inv_cancel]
  have := Nat.le_of_dvd (by omega) hd
  omega

/-- `gcd(1+θ, q-1) = 1`, in the form used here. -/
theorem eq_one_of_pow (c : Fqˣ) (h : c ^ (1 + 2 ^ (m + 1)) = 1) : c = 1 := by
  have h2 : (c ^ 2 ^ (m + 1)) ^ 2 ^ (m + 1) = c ^ 2 :=
    Units.ext (by simp)
  have h1 : c ^ 2 ^ (m + 1) = c⁻¹ := by
    rw [pow_add, pow_one] at h
    exact (eq_inv_of_mul_eq_one_right h)
  rw [h1, inv_pow, h1, inv_inv, pow_two] at h2
  exact (mul_eq_left.mp h2.symm)

end Field

/-- The statement for a group `G` with elements `v a b`, `t κ` that satisfy the relations proved by TauCeti. -/
theorem centre_of_relations (m : ℕ) (hm : 1 ≤ m) {G : Type} [Group G] [Finite G]
    (v : GaloisField 2 (2 * m + 1) → GaloisField 2 (2 * m + 1) → G)
    (t : (GaloisField 2 (2 * m + 1))ˣ →* G) (U : Subgroup G)
    (hinj : ∀ a b c d, v a b = v c d → a = c ∧ b = d)
    (hmul : ∀ a b c d, v a b * v c d = v (a + c) (b + d + a * c ^ 2 ^ (m + 1)))
    (hU : ∀ g, g ∈ U ↔ ∃ a b, v a b = g)
    (ht : Function.Injective t)
    (hact : ∀ κ a b, t κ * v a b * (t κ)⁻¹ =
      v ((κ : GaloisField 2 (2 * m + 1)) ^ 2 ^ (m + 1) / (κ : GaloisField 2 (2 * m + 1)) ^ 2 * a)
        (b / (κ : GaloisField 2 (2 * m + 1)) ^ 2 ^ (m + 1)))
    (hP : IsPGroup 2 U) (hidx : ¬ 2 ∣ U.index) :
    ∃ (U : Sylow 2 G)
      (ι : Multiplicative (GaloisField 2 (2 * m + 1)) ≃* center (U : Subgroup G))
      (h : (GaloisField 2 (2 * m + 1))ˣ →* G), Function.Injective h ∧
      (∀ c, h c ∈ normalizer (U : Set G)) ∧
      ∀ c b, h c * (ι (.ofAdd b) : ↥(U : Subgroup G)) * (h c)⁻¹ =
        ((ι (.ofAdd ((c : GaloisField 2 (2 * m + 1)) ^ (1 + 2 ^ (m + 1)) * b)) :
          ↥(U : Subgroup G)) : G) := by
  classical
  let P : Sylow 2 G := hP.toSylow hidx
  have hPU : (P : Subgroup G) = U := rfl
  -- the centre
  have hvU : ∀ a b, v a b ∈ (P : Subgroup G) := fun a b ↦ (hU _).2 ⟨a, b, rfl⟩
  have hcen : ∀ b, (⟨v 0 b, hvU 0 b⟩ : ↥(P : Subgroup G)) ∈ center ↥(P : Subgroup G) := by
    intro b
    rw [mem_center_iff]
    rintro ⟨g, hg⟩
    obtain ⟨c, d, rfl⟩ := (hU _).1 hg
    apply Subtype.ext
    simp only [Subgroup.coe_mul]
    rw [hmul, hmul]
    congr 1
    · ring
    · rw [zero_pow (by positivity)]; ring
  let f : Multiplicative (GaloisField 2 (2 * m + 1)) →* center ↥(P : Subgroup G) :=
    MonoidHom.mk' (fun b ↦ ⟨⟨v 0 (Multiplicative.toAdd b), hvU 0 _⟩, hcen _⟩) (by
      intro b c
      apply Subtype.ext; apply Subtype.ext
      simp only [Subgroup.coe_mul]
      rw [hmul]
      simp)
  have hf : Function.Bijective f := by
    constructor
    · intro b c h
      have h1 := congrArg (fun x : center ↥(P : Subgroup G) ↦ ((x : ↥(P : Subgroup G)) : G)) h
      exact Multiplicative.toAdd.injective (hinj _ _ _ _ h1).2
    · rintro ⟨⟨g, hg⟩, hz⟩
      obtain ⟨a, b, rfl⟩ := (hU _).1 hg
      have ha : a = 0 := by
        by_contra ha
        have key : ∀ c, a * c ^ 2 ^ (m + 1) = c * a ^ 2 ^ (m + 1) := by
          intro c
          have h1 := (mem_center_iff.1 hz) ⟨v c 0, hvU c 0⟩
          have h2 := congrArg (fun x : ↥(P : Subgroup G) ↦ (x : G)) h1
          simp only [Subgroup.coe_mul] at h2
          rw [hmul, hmul] at h2
          have h3 := (hinj _ _ _ _ h2).2
          simp only [zero_add, add_zero] at h3
          exact (add_left_cancel h3).symm
        obtain ⟨c, hc⟩ := exists_theta_ne m hm
        have h1 := key 1
        simp only [one_pow, mul_one, one_mul] at h1
        have h2 := key c
        rw [← h1, mul_comm c a] at h2
        exact hc (mul_left_cancel₀ ha h2)
      subst ha
      exact ⟨Multiplicative.ofAdd b, rfl⟩
  -- the torus
  let h : (GaloisField 2 (2 * m + 1))ˣ →* G :=
    t.comp ((powMonoidHom ((1 + 2 ^ (m + 1)) * 2 ^ m)).comp invMonoidHom)
  have hh : ∀ c, h c = t (c⁻¹ ^ ((1 + 2 ^ (m + 1)) * 2 ^ m)) := fun c ↦ rfl
  have hκ : ∀ c : (GaloisField 2 (2 * m + 1))ˣ,
      (((c⁻¹ ^ ((1 + 2 ^ (m + 1)) * 2 ^ m) : (GaloisField 2 (2 * m + 1))ˣ) :
        GaloisField 2 (2 * m + 1)) ^ 2 ^ (m + 1)) = ((c : GaloisField 2 (2 * m + 1)) ^ (1 + 2 ^ (m + 1)))⁻¹ := by
    intro c
    have e : 2 ^ m * 2 ^ (m + 1) = 2 ^ (2 * m + 1) := by ring
    rw [Units.val_pow_eq_pow_val, ← pow_mul, mul_assoc, e, pow_mul, pow_q, Units.val_inv_eq_inv_val,
      inv_pow]
  refine ⟨P, MulEquiv.ofBijective f hf, h, ?_, ?_, ?_⟩
  · rw [injective_iff_map_eq_one]
    intro c hc
    rw [hh] at hc
    have h1 : c⁻¹ ^ ((1 + 2 ^ (m + 1)) * 2 ^ m) = 1 := ht (by rw [hc, map_one])
    have h2 := hκ c
    rw [h1, Units.val_one, one_pow] at h2
    apply eq_one_of_pow m
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    exact inv_eq_one.1 h2.symm
  · intro c
    have hsub : ∀ κ, ∀ g ∈ U, t κ * g * (t κ)⁻¹ ∈ U := by
      intro κ g hg
      obtain ⟨a, b, rfl⟩ := (hU _).1 hg
      exact (hU _).2 ⟨_, _, (hact κ a b).symm⟩
    rw [hh]
    refine mem_normalizer_iff.2 fun g ↦ ⟨fun hg ↦ hsub _ g hg, fun hg ↦ ?_⟩
    have h1 := hsub (c⁻¹ ^ ((1 + 2 ^ (m + 1)) * 2 ^ m))⁻¹ _ hg
    have h2 : g ∈ U := by simpa [mul_assoc] using h1
    exact h2
  · intro c b
    change h c * v 0 b * (h c)⁻¹ = v 0 _
    rw [hh, hact, hκ, mul_zero, div_inv_eq_mul, mul_comm b]
    rfl

end SuzCentre

open SuzCentre in
/-- **`Ext_SuzukiCentre` follows from `Ext_Orders`.** -/
theorem ext_SuzukiCentre (hO : Ext_Orders) : Ext_SuzukiCentre := by
  rintro ⟨d, hv⟩ m hd
  obtain rfl : d = .suzuki m := hd
  have hm : 1 ≤ m := (LieTypeIndex.inStandardRange_iff _).mp ((LieTypeIndex.valid_iff _).mp hv).1
  have e : Nonempty (ValidLieTypeIndex.Group ⟨.suzuki m, hv⟩ ≃* ↥(suzukiGroup m)) := by
    unfold ValidLieTypeIndex.Group
    rw [ValidLieTypeIndex.steinberg_suzuki]
    exact ⟨SuzukiLieIndex.groupEquivSuzukiGroup m hv⟩
  obtain ⟨e⟩ := e
  have : Finite ↥(suzukiGroup m) := inferInstance
  have : Finite (ValidLieTypeIndex.Group ⟨.suzuki m, hv⟩) := Finite.of_equiv _ e.symm.toEquiv
  let v := fun a b ↦ e.symm ⟨Suzuki.unipotent m a b, Suzuki.unipotent_mem_suzukiGroup a b⟩
  let t : (GaloisField 2 (2 * m + 1))ˣ →* ValidLieTypeIndex.Group ⟨.suzuki m, hv⟩ :=
    e.symm.toMonoidHom.comp ((Suzuki.torus m).codRestrict (suzukiGroup m) (Suzuki.torus_mem_suzukiGroup m))
  let U : Subgroup (ValidLieTypeIndex.Group ⟨.suzuki m, hv⟩) :=
    (Suzuki.unipotentSubgroupOf m).comap e.toMonoidHom
  have hU : ∀ g, g ∈ U ↔ ∃ a b, v a b = g := by
    intro g
    change (e g : GL (Fin 4) (GaloisField 2 (2 * m + 1))) ∈ Suzuki.unipotentSubgroup m ↔ _
    rw [Suzuki.mem_unipotentSubgroup]
    refine exists_congr fun a ↦ exists_congr fun b ↦ ?_
    change _ ↔ e.symm _ = g
    rw [MulEquiv.symm_apply_eq, Subtype.ext_iff]
  have hinj : ∀ a b c d, v a b = v c d → a = c ∧ b = d := by
    intro a b c d h
    have h1 := congrArg Subtype.val (e.symm.injective h)
    exact (Suzuki.unipotent_inj m).1 h1
  have hP : IsPGroup 2 U := (Suzuki.isPGroup_unipotentSubgroupOf m).comap_of_injective _ e.injective
  -- the order of `U` is `q²`, the index is `(q²+1)(q-1)`
  have hcU : Nat.card U = (2 ^ (2 * m + 1)) ^ 2 := by
    have hb : Function.Bijective (fun x : GaloisField 2 (2 * m + 1) × GaloisField 2 (2 * m + 1) ↦
        (⟨v x.1 x.2, (hU _).2 ⟨_, _, rfl⟩⟩ : U)) := by
      constructor
      · rintro ⟨a, b⟩ ⟨c, d⟩ h
        have := hinj _ _ _ _ (congrArg Subtype.val h)
        exact Prod.ext this.1 this.2
      · rintro ⟨g, hg⟩
        obtain ⟨a, b, h⟩ := (hU g).1 hg
        exact ⟨(a, b), Subtype.ext h⟩
    rw [← Nat.card_eq_of_bijective _ hb, Nat.card_prod, card_Fq, pow_two]
  have hidx : ¬ 2 ∣ U.index := by
    have h1 := U.card_mul_index
    rw [hO ⟨.suzuki m, hv⟩, hcU] at h1
    have h2 : lieOrder (.suzuki m) =
        (2 ^ (2 * m + 1)) ^ 2 * (((2 ^ (2 * m + 1)) ^ 2 + 1) * (2 ^ (2 * m + 1) - 1)) := by
      simp [lieOrder, inndiagOrder, diagNumber]
    rw [show ((⟨.suzuki m, hv⟩ : ValidLieTypeIndex) : LieTypeIndex) = .suzuki m from rfl, h2] at h1
    have h3 := Nat.eq_of_mul_eq_mul_left (by positivity) h1
    rw [h3, Nat.prime_two.dvd_mul]
    have h5 : 2 ^ (2 * m + 1) = 2 * 2 ^ (2 * m) := by ring
    have h6 : 1 ≤ 2 ^ (2 * m) := Nat.one_le_two_pow
    have h7 : (2 ^ (2 * m + 1)) ^ 2 = 2 * (2 ^ (2 * m) * 2 ^ (2 * m + 1)) := by ring
    rintro (h | h)
    · rw [h7] at h; omega
    · rw [h5] at h; omega
  refine centre_of_relations m hm v t U hinj ?_ hU ?_ ?_ hP hidx
  · intro a b c d
    change e.symm _ * e.symm _ = e.symm _
    rw [← map_mul]
    congr 1
    exact Subtype.ext (Suzuki.unipotent_mul_unipotent m a b c d)
  · intro κ μ h
    have h1 := congrArg Subtype.val (e.symm.injective h)
    have h2 := congrArg (fun g : GL (Fin 4) (GaloisField 2 (2 * m + 1)) ↦
      (g : Matrix (Fin 4) (Fin 4) (GaloisField 2 (2 * m + 1))) 0 0) h1
    apply Units.ext
    simpa using h2
  · intro κ a b
    change e.symm _ * e.symm _ * (e.symm _)⁻¹ = e.symm _
    rw [← map_mul, ← map_inv, ← map_mul]
    congr 1
    exact Subtype.ext (Suzuki.torus_mul_unipotent_mul_torus_inv m κ a b)

end Kourovka.Proved
