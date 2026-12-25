import KourovkaLean.TrackF.ExcL
import KourovkaLean.TrackC.Orthogonal
import KourovkaLean.TrackD.LieGen
import Mathlib.GroupTheory.NoncommPiCoprod

/-!
# TEXT M, 3.5: the abelian radical of a singular line

Difference: `A` is the product of the root subgroups of the roots `γ` with `f(γ) = c`, `c` the largest
value of a functional `f` on the roots (twice the first coordinate). That the product is direct follows
with the torus over the algebraically closed field: for two roots there is a torus element that
centralizes one root subgroup and not the other. The centre has order prime to `p`.
-/

namespace Kourovka.Blueprint.TF

open TauCeti Allowed Subgroup Module DynkinType Matrix

section

variable {t : DynkinType} {ht : t.Valid} {S : Type} [Fintype S] [DecidableEq S]
  {r : S → Fin t.numRoots} {f : (Fin t.rank → ℤ) →+ ℤ} {c : ℤ}

local notation "R" => RootPairing.root (simplyConnectedRootDatum t ht)

/-- The product of the root subgroups. -/
noncomputable def radHom (D : t.ChevalleyDatum ht) (hc : c ≠ 0) (hf : ∀ s, f (R (r s)) = c)
    (hno : ∀ γ, f (R γ) ≠ 2 * c) (K : Type) [Field K] : (S → Multiplicative K) →* D.points K :=
  MonoidHom.noncommPiCoprod (fun s ↦ D.rootSubgroupPoints (r s) K) fun s s' _ u v ↦
    D.commute_rootSubgroup (by
      rintro ⟨γ, hγ⟩
      refine hno γ ?_
      rw [hγ, map_add, hf, hf]; ring) (fun h0 ↦ by
        have := congrArg f h0
        rw [map_add, hf, hf, map_zero] at this; omega) K u.toAdd v.toAdd

variable (D : t.ChevalleyDatum ht) (hr : Function.Injective r) (hc : c ≠ 0)
  (hf : ∀ s, f ((simplyConnectedRootDatum t ht).root (r s)) = c)
  (hno : ∀ γ, f ((simplyConnectedRootDatum t ht).root γ) ≠ 2 * c) (K : Type) [Field K]

theorem radHom_single (s : S) (u : Multiplicative K) :
    radHom D hc hf hno K (Pi.mulSingle s u) = D.rootSubgroupPoints (r s) K u :=
  MonoidHom.noncommPiCoprod_mulSingle _ _ _

include hc hf in
/-- The coordinate roots of two members of the family are not proportional. -/
theorem coord_indep {s s' : S} (h : r s ≠ r s') {a b : ℤ}
    (hab : a • D.coordinateRoot (r s) = b • D.coordinateRoot (r s')) : a = 0 := by
  have h1 : a • (⟨_, D.root_mem_weightLattice (r s)⟩ : D.weightLattice) =
      b • ⟨_, D.root_mem_weightLattice (r s')⟩ := by
    apply D.weightLatticeBasis.repr.injective
    rw [map_zsmul, map_zsmul]
    refine DFunLike.coe_injective ?_
    exact hab
  have h2 : a • R (r s) = b • R (r s') := congrArg Subtype.val h1
  have h3 := congrArg f h2
  rw [map_zsmul, map_zsmul, hf, hf, smul_eq_mul, smul_eq_mul] at h3
  have h4 : a = b := mul_right_cancel₀ hc h3
  subst h4
  by_contra ha
  exact h ((simplyConnectedRootDatum t ht).root.injective (smul_right_injective _ ha h2))

include hc hf in
/-- A torus point that centralizes `x_{r s}` and not `x_{r s'}`. -/
theorem exists_torus [Infinite K] {s s' : S} (h : r s ≠ r s') : ∃ τ : Fin t.rank → Kˣ,
    torusCharacter τ (D.coordinateRoot (r s)) = 1 ∧ torusCharacter τ (D.coordinateRoot (r s')) ≠ 1 := by
  set v := D.coordinateRoot (r s) with hv
  set w := D.coordinateRoot (r s') with hw
  let l : Fin t.rank → ℤ := (v ⬝ᵥ v) • w - (v ⬝ᵥ w) • v
  have h1 : l ⬝ᵥ v = 0 := by
    simp only [l, sub_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm w v]; ring
  have h2 : l ⬝ᵥ w ≠ 0 := by
    intro h0
    -- `|l|² = (v·v)(l·w)`
    have h3 : l ⬝ᵥ l = 0 := by
      have : l ⬝ᵥ l = (v ⬝ᵥ v) * (l ⬝ᵥ w) - (v ⬝ᵥ w) * (l ⬝ᵥ v) := by
        conv_lhs => rw [show l = (v ⬝ᵥ v) • w - (v ⬝ᵥ w) • v from rfl]
        rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      rw [this, h0, h1]; ring
    have h4 : l = 0 := dotProduct_self_eq_zero.1 h3
    have h5 : v ⬝ᵥ v = 0 := coord_indep D hc hf h.symm (sub_eq_zero.1 h4)
    have h6 : v = 0 := dotProduct_self_eq_zero.1 h5
    have h7 := coord_indep D hc hf (s := s) (s' := s') h (a := 1) (b := 0)
      (by rw [← hv, h6, smul_zero, zero_smul])
    exact one_ne_zero h7
  have char : ∀ (x : Kˣ) (μ : Fin t.rank → ℤ), torusCharacter (fun i ↦ x ^ l i) μ = x ^ (l ⬝ᵥ μ) := by
    intro x μ
    rw [torusCharacter_def, dotProduct]
    change ∏ j, (x ^ l j) ^ μ j = _
    simp only [← _root_.zpow_mul]
    have h3 : ∀ (g : Fin t.rank → ℤ) (F : Finset (Fin t.rank)),
        ∏ i ∈ F, x ^ g i = x ^ ∑ i ∈ F, g i := by
      intro g F
      induction F using Finset.induction_on with
      | empty => simp
      | insert a F ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, _root_.zpow_add, ih]
    exact h3 _ _
  obtain ⟨x, hx⟩ : ∃ x : Kˣ, x ^ (l ⬝ᵥ w) ≠ 1 := by
    by_contra hall
    push Not at hall
    haveI : NeZero (l ⬝ᵥ w).natAbs := ⟨Int.natAbs_ne_zero.2 h2⟩
    have h3 : ∀ x : Kˣ, x ∈ rootsOfUnity (l ⬝ᵥ w).natAbs K := by
      intro x
      rw [mem_rootsOfUnity]
      rcases Int.natAbs_eq (l ⬝ᵥ w) with h | h
      · rw [← zpow_natCast, ← h]; exact hall x
      · have h4 := hall x
        rw [h, _root_.zpow_neg, inv_eq_one, zpow_natCast] at h4; exact h4
    haveI : Finite Kˣ := Finite.of_injective
      (fun x ↦ (⟨x, h3 x⟩ : rootsOfUnity (l ⬝ᵥ w).natAbs K)) fun a b h ↦ congrArg Subtype.val h
    classical
    haveI : Finite K := Finite.of_injective
      (fun x : K ↦ if h : x = 0 then none else some (Units.mk0 x h)) fun a b h ↦ by
        by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp_all
    exact not_finite K
  exact ⟨fun i ↦ x ^ l i, by rw [char, h1, zpow_zero], by rw [char]; exact hx⟩

/-- The scaling by a torus element. -/
def scaleHom (e : S → K) : (S → Multiplicative K) →* (S → Multiplicative K) :=
  MonoidHom.mk' (fun u s ↦ .ofAdd (e s * (u s).toAdd)) fun u v ↦ by
    funext s
    change Multiplicative.ofAdd (e s * ((u s).toAdd + (v s).toAdd)) = _
    rw [mul_add, ofAdd_add]; rfl

theorem scaleHom_single (e : S → K) (s : S) (u : Multiplicative K) :
    scaleHom K e (Pi.mulSingle s u) = Pi.mulSingle s (.ofAdd (e s * u.toAdd)) := by
  funext s'
  change Multiplicative.ofAdd (e s' * ((Pi.mulSingle s u : S → Multiplicative K) s').toAdd) = _
  by_cases h : s' = s
  · subst h; rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
  · rw [Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne h, toAdd_one, mul_zero, ofAdd_zero]

theorem radHom_conj (τ : Fin t.rank → Kˣ) (u : S → Multiplicative K) :
    D.torusPoints K τ * radHom D hc hf hno K u * (D.torusPoints K τ)⁻¹ =
      radHom D hc hf hno K (scaleHom K (fun s ↦ torusCharacter τ (D.coordinateRoot (r s))) u) := by
  have h : ((MulAut.conj (D.torusPoints K τ)).toMonoidHom).comp (radHom D hc hf hno K) =
      (radHom D hc hf hno K).comp
        (scaleHom K (fun s ↦ torusCharacter τ (D.coordinateRoot (r s)))) := by
    refine MonoidHom.pi_ext fun s u ↦ ?_
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, scaleHom_single, radHom_single, radHom_single]
    exact D.torusPoints_conj_rootSubgroupPoints (r s) K τ u.toAdd
  exact DFunLike.congr_fun h u

include hr in
theorem radHom_injective [Infinite K] : Function.Injective (radHom D hc hf hno K) := by
  classical
  rw [injective_iff_map_eq_one]
  have key : ∀ n : ℕ, ∀ u : S → Multiplicative K, (Finset.univ.filter fun s ↦ u s ≠ 1).card ≤ n →
      radHom D hc hf hno K u = 1 → u = 1 := by
    intro n
    induction n with
    | zero =>
      intro u hu _
      funext s
      by_contra h
      have := Finset.card_eq_zero.1 (Nat.le_zero.1 hu)
      exact Finset.notMem_empty s (this ▸ Finset.mem_filter.2 ⟨Finset.mem_univ s, h⟩)
    | succ n ih =>
      intro u hu h1
      by_contra hne
      obtain ⟨s, hs⟩ : ∃ s, u s ≠ 1 := by
        by_contra hc'; push Not at hc'; exact hne (funext hc')
      by_cases h2 : ∃ s', s' ≠ s ∧ u s' ≠ 1
      · obtain ⟨s', hss, hs'⟩ := h2
        obtain ⟨τ, t1, t2⟩ := exists_torus D hc hf K (fun h ↦ hss (hr h).symm : r s ≠ r s')
        set e : S → K := fun s ↦ torusCharacter τ (D.coordinateRoot (r s)) with he
        have h3 : radHom D hc hf hno K (scaleHom K e u * u⁻¹) = 1 := by
          rw [map_mul, map_inv, ← radHom_conj, h1]; simp
        have hval : ∀ x, ((scaleHom K e u * u⁻¹) x).toAdd = (e x - 1) * (u x).toAdd := fun x ↦ by
          change e x * (u x).toAdd + -(u x).toAdd = _; ring
        have h4 := ih _ (by
          have h5 : (Finset.univ.filter fun x ↦ (scaleHom K e u * u⁻¹) x ≠ 1) ⊆
              (Finset.univ.filter fun x ↦ u x ≠ 1).erase s := by
            intro x hx
            rw [Finset.mem_filter] at hx
            refine Finset.mem_erase.2 ⟨?_, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
            · rintro rfl
              apply hx.2
              apply Multiplicative.toAdd.injective
              rw [hval, he]
              simp only [t1, Units.val_one, sub_self, zero_mul, toAdd_one]
            · intro h
              apply hx.2
              apply Multiplicative.toAdd.injective
              rw [hval, h, toAdd_one, mul_zero]
          have h6 := Finset.card_le_card h5
          have h7 : s ∈ Finset.univ.filter fun x ↦ u x ≠ 1 :=
            Finset.mem_filter.2 ⟨Finset.mem_univ s, hs⟩
          rw [Finset.card_erase_of_mem h7] at h6
          omega) h3
        have h5 := hval s'
        rw [h4] at h5
        rcases mul_eq_zero.1 h5.symm with h6 | h6
        · exact t2 (Units.ext (sub_eq_zero.1 h6))
        · exact hs' (Multiplicative.toAdd.injective h6)
      · push Not at h2
        have h3 : u = Pi.mulSingle s (u s) := by
          funext x
          by_cases h : x = s
          · subst h; rw [Pi.mulSingle_eq_same]
          · rw [Pi.mulSingle_eq_of_ne h, h2 x h]
        rw [h3, radHom_single] at h1
        exact hs (D.rootSubgroupPoints_injective (r s) K (h1.trans (map_one _).symm))
  exact fun u hu ↦ key _ u le_rfl hu

end

/-- From the points of a Chevalley datum to the group of the list. -/
theorem radical_of_datum {t : DynkinType} {ht : t.Valid} {S : Type} [Fintype S] [DecidableEq S]
    {r : S → Fin t.numRoots} {f : (Fin t.rank → ℤ) →+ ℤ} {c : ℤ} (hr : Function.Injective r)
    (hc : c ≠ 0) (hf : ∀ s, f ((t.simplyConnectedRootDatum ht).root (r s)) = c)
    (hno : ∀ γ, f ((t.simplyConnectedRootDatum ht).root γ) ≠ 2 * c) (hq : Ext_Quasisimple)
    (d : ValidLieTypeIndex) (hd : d.val ≠ .tits) (D : t.ChevalleyDatum ht)
    (e : D.points d.Closure ≃* d.AmbientGroup)
    (he : ∀ g, e (D.frobenius d.characteristic d.fieldExponent d.Closure g) = d.steinberg (e g)) :
    ∃ A : Subgroup d.Group, (∀ x ∈ A, x ^ d.val.characteristic = 1) ∧
      (∀ x ∈ A, ∀ y ∈ A, x * y = y * x) ∧ Nat.card A = d.val.fieldOrder ^ Fintype.card S := by
  have hp : d.val.characteristic.Prime := d.val.characteristic_prime
  have hcomp : (e : D.points d.Closure →* d.AmbientGroup).comp
      (D.frobenius d.characteristic d.fieldExponent d.Closure) =
      d.steinberg.comp (e : D.points d.Closure →* d.AmbientGroup) := MonoidHom.ext he
  set Φ := D.frobenius d.characteristic d.fieldExponent d.Closure with hΦ
  let i := fixedSubgroupCongr e hcomp
  haveI : Finite (fixedSubgroup Φ) := Finite.of_equiv d.FixedPoints i.symm.toEquiv
  have hperf : commutator (fixedSubgroup Φ) = ⊤ := by
    have h1 := (hq d hd).1
    have h2 := map_commutator_eq i.symm.toMonoidHom
    rw [h1, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top.2 i.symm.surjective] at h2
    rw [commutator_def]
    exact h2.symm
  have hcen : Nat.card (center (fixedSubgroup Φ)) = diagNumber d.val := by
    rw [← (hq d hd).2]
    exact Nat.card_congr (Subgroup.centerCongr i).toEquiv
  haveI : Finite d.fixedField := Nat.finite_of_card_ne_zero (by
    rw [d.card_fixedField]; exact (d.val.fieldOrder_pos).ne')
  haveI : Infinite d.Closure := IsAlgClosed.instInfinite
  let F := d.fixedField
  let j : (S → Multiplicative F) →* (S → Multiplicative d.Closure) :=
    MonoidHom.mk' (fun u s ↦ .ofAdd (((u s).toAdd : F) : d.Closure)) fun u v ↦ rfl
  have hj : Function.Injective j := fun u v h ↦ funext fun s ↦
    Multiplicative.toAdd.injective (Subtype.ext (Multiplicative.ofAdd.injective (congrFun h s)))
  have hjs : ∀ s u, j (Pi.mulSingle s u) = Pi.mulSingle s (.ofAdd ((u.toAdd : F) : d.Closure)) := by
    intro s u
    funext s'
    change Multiplicative.ofAdd (((Pi.mulSingle s u : S → Multiplicative F) s').toAdd : d.Closure) = _
    by_cases h : s' = s
    · subst h; rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
    · rw [Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne h]; rfl
  let X := (radHom D hc hf hno d.Closure).comp j
  have hX : Function.Injective X := (radHom_injective D hr hc hf hno d.Closure).comp hj
  have hfix : ∀ u, Φ (X u) = X u := by
    intro u
    have h : Φ.comp X = X := by
      refine MonoidHom.pi_ext fun s u ↦ ?_
      change Φ (radHom D hc hf hno d.Closure (j _)) = radHom D hc hf hno d.Closure (j _)
      rw [hjs, radHom_single, hΦ, D.frobenius_rootSubgroupPoints, ← d.fieldOrder_eq_characteristic_pow,
        (d.mem_fixedField).1 u.toAdd.2]
    exact DFunLike.congr_fun h u
  let Y : (S → Multiplicative F) →* fixedSubgroup Φ := X.codRestrict _ hfix
  have hY : Function.Injective Y := fun u v h ↦ hX (congrArg Subtype.val h)
  obtain ⟨π, hπ⟩ := exists_toDCQ hperf
  have hup : ∀ u : S → Multiplicative F, u ^ d.val.characteristic = 1 := fun u ↦ funext fun s ↦ by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    rw [Pi.pow_apply, toAdd_pow]
    change ((d.val.characteristic • (u s).toAdd : F) : d.Closure) = 0
    haveI : CharP d.Closure d.val.characteristic := inferInstance
    rw [nsmul_eq_mul]; push_cast
    rw [CharP.cast_eq_zero, zero_mul]
  let θ : (S → Multiplicative F) →* d.Group :=
    (FixedPointCandidate.congr e hcomp).toMonoidHom.comp (π.comp Y)
  have hθ : Function.Injective θ := by
    rw [injective_iff_map_eq_one]
    intro u hu
    have h1 : π (Y u) = 1 := (FixedPointCandidate.congr e hcomp).injective (hu.trans (map_one _).symm)
    have h2 : Y u ∈ center (fixedSubgroup Φ) := hπ (MonoidHom.mem_ker.2 h1)
    have h3 : Y u ^ diagNumber d.val = 1 := by
      rw [← hcen]
      exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨Y u, h2⟩ : center (fixedSubgroup Φ))))
    have h4 : Y u ^ d.val.characteristic = 1 := by rw [← map_pow, hup, map_one]
    obtain ⟨-, -, -, -, hdg⟩ := TD.form d.val d.property.1
    have h5 := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h4) (orderOf_dvd_of_pow_eq_one h3)
    rw [Nat.Coprime.gcd_eq_one (hp.coprime_iff_not_dvd.2 hdg), Nat.dvd_one, orderOf_eq_one_iff] at h5
    exact hY (h5.trans (map_one Y).symm)
  refine ⟨θ.range, ?_, ?_, ?_⟩
  · rintro _ ⟨u, rfl⟩; rw [← map_pow, hup, map_one]
  · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩; rw [← map_mul, ← map_mul, mul_comm]
  · rw [← Nat.card_congr (MonoidHom.ofInjective hθ).toEquiv, Nat.card_fun,
      Nat.card_eq_fintype_card (α := S)]
    change Nat.card d.fixedField ^ _ = _
    rw [d.card_fixedField]

/-- `e_0 ± e_{i+1}`. -/
theorem radical_D (hq : Ext_Quasisimple) (d : ValidLieTypeIndex) (n : ℕ) (q : PrimePower)
    (h : d.val = .D n q) : ∃ A : Subgroup d.Group, (∀ x ∈ A, x ^ q.p = 1) ∧
      (∀ x ∈ A, ∀ y ∈ A, x * y = y * x) ∧ Nat.card A = q.card ^ (2 * n - 2) := by
  obtain ⟨d, hv⟩ := d
  dsimp only at h
  subst h
  have hn : 4 ≤ n := (TypeDLieIndex.toTypeDDiagramLieIndex ⟨⟨.D n q, hv⟩, by simp⟩).four_le_rank
  have hdat : (D n).simplyConnectedRootDatum (valid_D.mpr hn) =
    typeDSimplyConnectedRootDatum n hn := simplyConnectedRootDatum_D n _
  let i0 : Fin n := ⟨0, by omega⟩
  let ii : Fin (n - 1) → Fin n := fun i ↦ ⟨i + 1, by have := i.isLt; omega⟩
  have hii : ∀ i, ii i ≠ i0 := fun i ↦ by simp [ii, i0]
  let v : Bool × Fin (n - 1) → Fin n → ℤ := fun s ↦
    Pi.single i0 1 + (if s.1 then 1 else -1 : ℤ) • Pi.single (ii s.2) 1
  have hv2 : ∀ s, v s ⬝ᵥ v s = 2 := fun s ↦ by
    rcases s with ⟨_ | _, i⟩ <;> simp [v, dotProduct_add, add_dotProduct, hii i, (hii i).symm]
  let r : Bool × Fin (n - 1) → Fin (D n).numRoots := fun s ↦
    (typeDRootEquiv n hn).symm ⟨v s, hv2 s⟩
  have hvr : ∀ s, (typeDRootEquiv n hn (r s) : Fin n → ℤ) = v s := fun s ↦
    congrArg Subtype.val ((typeDRootEquiv n hn).apply_symm_apply _)
  have hinj : Function.Injective r := by
    rintro ⟨b, i⟩ ⟨b', i'⟩ h
    have h1 : v (b, i) = v (b', i') := by rw [← hvr, ← hvr, h]
    have h2 := congrFun h1 (ii i)
    by_cases hi : i = i'
    · subst hi
      rcases b <;> rcases b' <;> simp [v, hii i] at h2 ⊢
    · have h3 : ii i ≠ ii i' := fun h ↦ hi (Fin.ext (by simpa [ii] using congrArg Fin.val h))
      rcases b <;> rcases b' <;> simp [v, hii i, h3] at h2
  let y : Fin n → ℤ := (2 : ℤ) • Pi.single i0 1
  have hy : Even (∑ a, y a) := ⟨1, by simp [y, ← Finset.mul_sum]⟩
  let co := typeDSimpleRootCoordinates n (by omega) y
  let f : (Fin (D n).rank → ℤ) →+ ℤ :=
    { toFun := fun x ↦ x ⬝ᵥ co, map_zero' := zero_dotProduct co,
      map_add' := fun x y ↦ add_dotProduct x y co }
  have hfr : ∀ γ : Fin (2 * n * (n - 1)), f ((typeDSimplyConnectedRootDatum n hn).root γ) =
      2 * (typeDRootEquiv n hn γ : Fin n → ℤ) i0 := fun γ ↦ by
    refine (root_dotProduct_typeDSimpleRootCoordinates hn γ hy).trans ?_
    simp [y, dotProduct_smul]; ring
  have hvn := @radical_of_datum (D n) (valid_D.mpr hn) (Bool × Fin (n - 1)) _ _ r f 2 hinj two_ne_zero
    (fun s ↦ by
      rw [hdat]
      refine (hfr (r s)).trans ?_
      rw [hvr]
      obtain ⟨b, i⟩ := s
      rcases b <;> simp [v, (hii i).symm]) (fun γ ↦ by
      rw [hdat]
      intro h1
      have h2 := (hfr γ).symm.trans h1
      have h3 : (typeDRootEquiv n hn γ : Fin n → ℤ) ⬝ᵥ (typeDRootEquiv n hn γ : Fin n → ℤ) = 2 :=
        (typeDRootEquiv n hn γ).property
      have h4 : (typeDRootEquiv n hn γ : Fin n → ℤ) i0 * (typeDRootEquiv n hn γ : Fin n → ℤ) i0 ≤ 2 := by
        refine le_trans ?_ h3.le
        exact Finset.single_le_sum
          (f := fun i ↦ (typeDRootEquiv n hn γ : Fin n → ℤ) i * (typeDRootEquiv n hn γ : Fin n → ℤ) i)
          (fun i _ ↦ mul_self_nonneg _) (Finset.mem_univ i0)
      have h5 : (typeDRootEquiv n hn γ : Fin n → ℤ) i0 = 2 := by linarith
      rw [h5] at h4; norm_num at h4) hq ⟨.D n q, hv⟩ (by simp)
    (TypeDSpinCarrier.chevalleyDatum n hn)
    (TypeDSpinCarrier.chevalleyDatumPointsEquiv n hn (ValidLieTypeIndex.Closure ⟨.D n q, hv⟩))
    (fun g ↦ by
      refine (TypeDSpinCarrier.chevalleyDatumPointsEquiv_frobenius n hn _ _ _ g).trans ?_
      rw [ValidLieTypeIndex.steinberg_D, GraphTwistedIndex.steinberg_D, TypeDLieIndex.steinberg_def,
        TypeDDiagramLieIndex.frobenius_def]
      rfl)
  have hc : Fintype.card (Bool × Fin (n - 1)) = 2 * n - 2 := by
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; omega
  rw [hc] at hvn
  simpa using hvn

/-- `e_0`, `e_0 ± e_{i+1}`. -/
theorem radical_B (hq : Ext_Quasisimple) (d : ValidLieTypeIndex) (l : ℕ) (q : PrimePower)
    (h : d.val = .B l q) (hl : 3 ≤ l) : ∃ A : Subgroup d.Group, (∀ x ∈ A, x ^ q.p = 1) ∧
      (∀ x ∈ A, ∀ y ∈ A, x * y = y * x) ∧ Nat.card A = q.card ^ (2 * l - 1) := by
  obtain ⟨d, hv⟩ := d
  dsimp only at h
  subst h
  obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by omega⟩
  have ht : (B (n + 1)).Valid := ValidLieTypeIndex.dynkinType_valid ⟨.B (n + 1) q, hv⟩
  have hdat : (B (n + 1)).simplyConnectedRootDatum ht = typeBSimplyConnectedRootDatum (n + 1) :=
    simplyConnectedRootDatum_B (n + 1) _
  have hR : ∀ x : Fin (n + 1) → ℤ, x ∈ Set.range ((B (n + 1)).simplyConnectedRootDatum ht).root ↔
      ∃ u v : Fin (2 * (n + 1)), TypeB.IsPair u v ∧ x = TypeB.rootOfPair u v := by
    intro x
    rw [hdat]; exact mem_range_root_typeBSimplyConnectedRootDatum_iff
  have hpos : ∀ a, (h : a < n + 1) → TypeB.signedWeight (⟨a, by omega⟩ : Fin (2 * (n + 1))) =
      TypeB.weight (n + 1) a ∧ TypeB.axis (⟨a, by omega⟩ : Fin (2 * (n + 1))) = a := by
    intro a h
    have h1 : TypeB.axis (⟨a, by omega⟩ : Fin (2 * (n + 1))) = a := by simp [TypeB.axis_def, h]
    have h2 : TypeB.sgn (⟨a, by omega⟩ : Fin (2 * (n + 1))) = 1 := by simp [TypeB.sgn_def, h]
    exact ⟨by rw [TypeB.signedWeight_def, h1, h2, one_smul], h1⟩
  have hneg : ∀ a, (h : a < n + 1) → TypeB.signedWeight (⟨a + (n + 1), by omega⟩ : Fin (2 * (n + 1))) =
      -TypeB.weight (n + 1) a ∧ TypeB.axis (⟨a + (n + 1), by omega⟩ : Fin (2 * (n + 1))) = a := by
    intro a h
    have h1 : TypeB.axis (⟨a + (n + 1), by omega⟩ : Fin (2 * (n + 1))) = a := by
      simp [TypeB.axis_def]; omega
    have h2 : TypeB.sgn (⟨a + (n + 1), by omega⟩ : Fin (2 * (n + 1))) = -1 := by
      simp [TypeB.sgn_def]; omega
    exact ⟨by rw [TypeB.signedWeight_def, h1, h2, neg_one_smul], h1⟩
  have hw : ∀ a b, a < n + 1 → TypeB.weight (n + 1) a ⬝ᵥ TypeB.coweight (n + 1) b =
      if a = b then 2 else 0 := fun a b h ↦ TypeB.weight_dotProduct_coweight h
  let v : Option (Bool × Fin n) → Fin (n + 1) → ℤ
    | none => TypeB.weight (n + 1) 0
    | some s => TypeB.weight (n + 1) 0 + (if s.1 then 1 else -1 : ℤ) • TypeB.weight (n + 1) (s.2 + 1)
  have hmem : ∀ s, v s ∈ Set.range ((B (n + 1)).simplyConnectedRootDatum ht).root := by
    have hsum : ∀ u v : Fin (2 * (n + 1)), TypeB.axis u ≠ TypeB.axis v →
        TypeB.signedWeight u + TypeB.signedWeight v ∈
          Set.range ((B (n + 1)).simplyConnectedRootDatum ht).root := by
      intro u v h
      rw [hR]
      exact ⟨u, v, (TypeB.isPair_iff u v).2 (.inr h),
        (TypeB.rootOfPair_of_ne (TypeB.ne_of_axis_ne h)).symm⟩
    rintro (_ | ⟨b, i⟩)
    · rw [hR]
      refine ⟨⟨0, by omega⟩, ⟨0, by omega⟩, (TypeB.isPair_iff _ _).2 (.inl rfl), ?_⟩
      rw [TypeB.rootOfPair_self, (hpos 0 (by omega)).1]
    · have hi := i.isLt
      rcases b with _ | _
      · have h1 : v (some (false, i)) = TypeB.weight (n + 1) 0 + -TypeB.weight (n + 1) (i + 1) := by
          simp [v]
        rw [h1, ← (hpos 0 (by omega)).1, ← (hneg (i + 1) (by omega)).1]
        refine hsum _ _ ?_
        rw [(hpos 0 (by omega)).2, (hneg (i + 1) (by omega)).2]; omega
      · have h1 : v (some (true, i)) = TypeB.weight (n + 1) 0 + TypeB.weight (n + 1) (i + 1) := by
          simp [v]
        rw [h1, ← (hpos 0 (by omega)).1, ← (hpos (i + 1) (by omega)).1]
        refine hsum _ _ ?_
        rw [(hpos 0 (by omega)).2, (hpos (i + 1) (by omega)).2]; omega
  choose r hrv using hmem
  have hval : ∀ (b : Bool) (i : Fin n) (k : ℕ), v (some (b, i)) ⬝ᵥ TypeB.coweight (n + 1) (k + 1) =
      (if b then 1 else -1) * if (i : ℕ) + 1 = k + 1 then 2 else 0 := fun b i k ↦ by
    have := i.isLt
    change (_ + _ • _) ⬝ᵥ _ = _
    rw [add_dotProduct, smul_dotProduct, hw _ _ (by omega), hw _ _ (by omega), if_neg (by omega),
      zero_add, smul_eq_mul]
  have hvinj : Function.Injective v := by
    have key : ∀ b i s', v (some (b, i)) = v s' → some (b, i) = s' := by
      intro b i s' h
      have h1 := congrArg (· ⬝ᵥ TypeB.coweight (n + 1) (i + 1)) h
      rw [hval, if_pos rfl] at h1
      rcases s' with _ | ⟨b', i'⟩
      · have h2 : v none ⬝ᵥ TypeB.coweight (n + 1) (i + 1) = 0 := by
          change TypeB.weight (n + 1) 0 ⬝ᵥ _ = 0
          rw [hw _ _ (by omega), if_neg (by omega)]
        rw [h2] at h1
        rcases b <;> simp at h1
      · rw [hval] at h1
        by_cases hii : i' = i
        · subst hii
          rcases b <;> rcases b' <;> simp at h1 ⊢
        · have : ¬ (i' : ℕ) + 1 = i + 1 := fun h ↦ hii (Fin.ext (by omega))
          rw [if_neg this] at h1
          rcases b <;> simp at h1
    rintro (_ | ⟨b, i⟩) s' h
    · rcases s' with _ | ⟨b', i'⟩
      · rfl
      · exact (key b' i' none h.symm).symm
    · exact key b i s' h
  have hinj : Function.Injective r := fun a b h ↦ hvinj (by rw [← hrv, ← hrv, h])
  let co := TypeB.coweight (n + 1) 0
  let f : (Fin (B (n + 1)).rank → ℤ) →+ ℤ :=
    { toFun := fun x ↦ x ⬝ᵥ co, map_zero' := zero_dotProduct co,
      map_add' := fun x y ↦ add_dotProduct x y co }
  have hfd : ∀ x, f x = x ⬝ᵥ co := fun _ ↦ rfl
  -- the value on a signed vector
  have hsw : ∀ u : Fin (2 * (n + 1)), TypeB.axis u < n + 1 ∧
      (TypeB.axis u ≠ 0 → TypeB.signedWeight u ⬝ᵥ co = 0) ∧ TypeB.signedWeight u ⬝ᵥ co ≤ 2 := by
    intro u
    have hu := u.isLt
    rcases Nat.lt_or_ge (u : ℕ) (n + 1) with h | h
    · obtain ⟨h1, h2⟩ := hpos u h
      have h3 : (⟨(u : ℕ), by omega⟩ : Fin (2 * (n + 1))) = u := rfl
      rw [h3] at h1 h2
      rw [h1, h2, hw _ _ h]
      exact ⟨h, fun h ↦ if_neg h, by split_ifs <;> norm_num⟩
    · obtain ⟨h1, h2⟩ := hneg (u - (n + 1)) (by omega)
      have h3 : (⟨(u : ℕ) - (n + 1) + (n + 1), by omega⟩ : Fin (2 * (n + 1))) = u :=
        Fin.ext (Nat.sub_add_cancel h)
      rw [h3] at h1 h2
      rw [h1, h2, neg_dotProduct, hw _ _ (by omega)]
      exact ⟨by omega, fun h ↦ by rw [if_neg h, neg_zero], by split_ifs <;> norm_num⟩
  have hvn := @radical_of_datum (B (n + 1)) ht (Option (Bool × Fin n)) _ _ r f 2 hinj two_ne_zero
    (fun s ↦ by
      rw [hrv]
      change v s ⬝ᵥ TypeB.coweight (n + 1) 0 = 2
      rcases s with _ | ⟨b, i⟩
      · change TypeB.weight (n + 1) 0 ⬝ᵥ _ = 2
        rw [hw _ _ (by omega), if_pos rfl]
      · have := i.isLt
        change (_ + _ • _) ⬝ᵥ _ = _
        rw [add_dotProduct, smul_dotProduct, hw _ _ (by omega), hw _ _ (by omega)]
        simp) (fun γ ↦ by
      obtain ⟨u, w, huw, he⟩ := (hR _).1 ⟨γ, rfl⟩
      rw [he]
      change TypeB.rootOfPair u w ⬝ᵥ co ≠ 2 * 2
      obtain ⟨-, u2, u3⟩ := hsw u
      obtain ⟨-, w2, w3⟩ := hsw w
      rcases (TypeB.isPair_iff u w).1 huw with rfl | h1
      · rw [TypeB.rootOfPair_self]; omega
      · rw [TypeB.rootOfPair_of_ne (TypeB.ne_of_axis_ne h1), add_dotProduct]
        by_cases h2 : TypeB.axis u = 0
        · have := w2 (fun h3 ↦ h1 (h2.trans h3.symm)); omega
        · have := u2 h2; omega) hq ⟨.B (n + 1) q, hv⟩ (by simp)
    (datumB n ht) (datumBEquiv n ht (ValidLieTypeIndex.Closure ⟨.B (n + 1) q, hv⟩))
    (fun g ↦ by
      refine (datumBEquiv_frobenius n ht _ _ _ g).trans ?_
      rw [ValidLieTypeIndex.steinberg_B, GraphTwistedIndex.steinberg_B, TypeBLieIndex.steinberg_def,
        TypeBLieIndex.frobenius_def]
      rfl)
  have hc : Fintype.card (Option (Bool × Fin n)) = 2 * (n + 1) - 1 := by
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; omega
  rw [hc] at hvn
  simpa using hvn

theorem _root_.Kourovka.Blueprint.lS_radical : LS_radical := by
  rintro hq d n m q (⟨h, -, hn, rfl⟩ | ⟨h, rfl⟩)
  · exact radical_B hq d n q h hn
  · exact radical_D hq d n q h

end Kourovka.Blueprint.TF
