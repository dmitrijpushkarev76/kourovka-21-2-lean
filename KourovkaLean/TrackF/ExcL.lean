import KourovkaLean.TrackF.HeisL
import KourovkaLean.TrackC.Exceptional

/-!
# TEXT M, 4.3, 4.5, 4.6: `E₆`, `E₇`, `E₈`, every `w`

The proofs are those of `TrackC/Exceptional.lean`, over `F̄_ℓ`; all roots have the same length, so the
structure constants are `±1`.
-/

namespace Kourovka.Blueprint.TF

open TauCeti Allowed Subgroup Module
open Item4 (Fbar)

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

open DynkinType

/-- From the points of a Chevalley datum to the group of the list: the Steinberg endomorphism is a
Frobenius endomorphism. -/
theorem orbit_of_datum {t : DynkinType} {ht : t.Valid} {S : Type} {θ : Fin t.numRoots}
    {α β : S → Fin t.numRoots} {f : (Fin t.rank → ℤ) →+ ℤ} [Fintype S] [DecidableEq S] [Nonempty S]
    [(t.rationalRootSystem ht).IsNotG2] (h : HighRoot t ht S θ α β f) (hq : Ext_Quasisimple)
    (d : ValidLieTypeIndex) (hd : d.val ≠ .tits)
    (D : t.ChevalleyDatum ht)
    (e : D.points d.Closure ≃* d.AmbientGroup)
    (he : ∀ g, e (D.frobenius d.characteristic d.fieldExponent d.Closure g) = d.steinberg (e g))
    (hcst : ∀ s, ((t.structureConstant ht (α s) (β s) : ℤ) : d.fixedField) ≠ 0) :
    OrbitBoundL ℓ d.Group d.val.characteristic (d.val.fieldOrder ^ Fintype.card S) := by
  have hp : d.val.characteristic.Prime := d.val.characteristic_prime
  have hcomp : (e : D.points d.Closure →* d.AmbientGroup).comp
      (D.frobenius d.characteristic d.fieldExponent d.Closure) =
      d.steinberg.comp (e : D.points d.Closure →* d.AmbientGroup) := MonoidHom.ext he
  let i := fixedSubgroupCongr e hcomp
  haveI : Finite (fixedSubgroup (D.frobenius d.characteristic d.fieldExponent d.Closure)) :=
    Finite.of_equiv d.FixedPoints i.symm.toEquiv
  have hperf : commutator (fixedSubgroup (D.frobenius d.characteristic d.fieldExponent d.Closure)) =
      ⊤ := by
    have h1 := (hq d hd).1
    have h2 := map_commutator_eq i.symm.toMonoidHom
    rw [h1, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top.2 i.symm.surjective] at h2
    rw [commutator_def]
    exact h2.symm
  haveI : Finite d.fixedField := Nat.finite_of_card_ne_zero (by
    rw [d.card_fixedField]; exact (d.val.fieldOrder_pos).ne')
  have h1 := datum_orbitBound (ℓ := ℓ) D hp (D.frobenius d.characteristic d.fieldExponent d.Closure)
    hperf d.fixedField (fun γ u ↦ by
      rw [D.frobenius_rootSubgroupPoints, ← d.fieldOrder_eq_characteristic_pow,
        (d.mem_fixedField).1 u.2]) h hcst
  haveI := d.finite
  rw [d.card_fixedField] at h1
  exact lS_O_mono ℓ _ _ (FixedPointCandidate.congr e hcomp).toMonoidHom
    _ _ (FixedPointCandidate.congr e hcomp).injective h1

/-- The structure constants of a highest-root datum do not vanish in odd characteristic. -/
theorem cst_odd {t : DynkinType} {ht : t.Valid} {S : Type} {θ : Fin t.numRoots}
    {α β : S → Fin t.numRoots} {f : (Fin t.rank → ℤ) →+ ℤ} [(t.rationalRootSystem ht).IsNotG2]
    (h : HighRoot t ht S θ α β f) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (K : Type*) [Field K]
    [CharP K p] (s : S) : ((t.structureConstant ht (α s) (β s) : ℤ) : K) ≠ 0 := h.constant s hp hp2 K

/-- If `β s - α s` is not a root, the structure constant is `±1`. -/
theorem cst_one {t : DynkinType} {ht : t.Valid} {S : Type} {θ : Fin t.numRoots}
    {α β : S → Fin t.numRoots} {f : (Fin t.rank → ℤ) →+ ℤ}
    (h : HighRoot t ht S θ α β f) (s : S)
    (hs : (t.simplyConnectedRootDatum ht).root (β s) - (t.simplyConnectedRootDatum ht).root (α s) ∉
      Set.range (t.simplyConnectedRootDatum ht).root) (K : Type*) [Field K] :
    ((t.structureConstant ht (α s) (β s) : ℤ) : K) ≠ 0 := by
  have := t.isReduced_simplyConnectedRootDatum ht
  have h1 : (t.simplyConnectedRootDatum ht).root (α s) + (t.simplyConnectedRootDatum ht).root (β s) ∈
      Set.range (t.simplyConnectedRootDatum ht).root := ⟨θ, h.add s⟩
  have hli := (t.simplyConnectedRootDatum ht).linearIndependent_of_add_mem_range_root' h1
  have h2 : (t.simplyConnectedRootDatum ht).chainBotCoeff (α s) (β s) = 0 := by
    by_contra hc
    have h3 := (RootPairing.root_sub_nsmul_mem_range_iff_le_chainBotCoeff hli (n := 1)).2 (by omega)
    rw [one_smul] at h3
    exact hs h3
  have h4 := natAbs_structureConstant (h.add s)
  rw [h2, zero_add] at h4
  rcases Int.natAbs_eq_iff.1 h4 with h5 | h5 <;> rw [h5] <;> simp

theorem orbit_E8 (hq : Ext_Quasisimple) (d : ValidLieTypeIndex) (q : PrimePower)
    (h : d.val = .E8 q) : OrbitBoundL ℓ d.Group q.p (q.card ^ 28) := by
  obtain ⟨d, hv⟩ := d
  dsimp only at h
  subst h
  have key := orbit_of_datum (ℓ := ℓ) highRoot_E8 hq ⟨.E8 q, hv⟩ (by simp)
    (E8.geckChevalleyDatum valid_E8)
    (E8.geckChevalleyDatumPointsEquiv valid_E8 (ValidLieTypeIndex.Closure ⟨.E8 q, hv⟩)) (fun g ↦ by
      refine (E8.geckChevalleyDatumPointsEquiv_frobenius valid_E8 _ _ _ g).trans ?_
      rw [ValidLieTypeIndex.steinberg_E8, GraphTwistedIndex.steinberg_E8,
      UnimodularExceptionalIndex.steinberg_eq_geckFrobenius, ValidLieTypeIndex.geckFrobenius_def]
      rfl)
    (fun s ↦ cst_one highRoot_E8 s (by
      have hr : (E8.simplyConnectedRootDatum valid_E8).root = e8Root := by
        rw [simplyConnectedRootDatum_E8, e8SimplyConnectedRootDatum_root]
      rw [hr, Set.mem_range, not_exists]
      revert s; decide +kernel) _)
  simpa using key

theorem orbit_E7 (hq : Ext_Quasisimple) (d : ValidLieTypeIndex) (q : PrimePower)
    (h : d.val = .E7 q) : OrbitBoundL ℓ d.Group q.p (q.card ^ 16) := by
  obtain ⟨d, hv⟩ := d
  dsimp only at h
  subst h
  have key := orbit_of_datum (ℓ := ℓ) highRoot_E7 hq ⟨.E7 q, hv⟩ (by simp)
    E7Minuscule.chevalleyDatum
    (E7Minuscule.chevalleyDatumPointsEquiv (ValidLieTypeIndex.Closure ⟨.E7 q, hv⟩)) (fun g ↦ by
      refine (E7Minuscule.chevalleyDatumPointsEquiv_frobenius _ _ _ g).trans ?_
      rw [ValidLieTypeIndex.steinberg_E7, GraphTwistedIndex.steinberg_E7, TypeE7LieIndex.steinberg_def]
      rfl)
    (fun s ↦ cst_one highRoot_E7 s (by
      have hr : (E7.simplyConnectedRootDatum valid_E7).root = e7Root := by
        rw [simplyConnectedRootDatum_E7, e7SimplyConnectedRootDatum_root]
      rw [hr, Set.mem_range, not_exists]
      revert s; decide +kernel) _)
  simpa using key

theorem orbit_E6 (hq : Ext_Quasisimple) (d : ValidLieTypeIndex) (q : PrimePower)
    (h : d.val = .E6 q) : OrbitBoundL ℓ d.Group q.p (q.card ^ 10) := by
  obtain ⟨d, hv⟩ := d
  dsimp only at h
  subst h
  have key := orbit_of_datum (ℓ := ℓ) highRoot_E6 hq ⟨.E6 q, hv⟩ (by simp)
    E6Minuscule.chevalleyDatum
    (E6Minuscule.chevalleyDatumPointsEquiv (ValidLieTypeIndex.Closure ⟨.E6 q, hv⟩)) (fun g ↦ by
      refine (E6Minuscule.chevalleyDatumPointsEquiv_frobenius _ _ _ g).trans ?_
      rw [ValidLieTypeIndex.steinberg_E6, GraphTwistedIndex.steinberg_E6, TypeE6LieIndex.steinberg_def]
      rfl)
    (fun s ↦ cst_one highRoot_E6 s (by
      have hr : (E6.simplyConnectedRootDatum valid_E6).root = e6Root := by
        rw [simplyConnectedRootDatum_E6, e6SimplyConnectedRootDatum_root]
      rw [hr, Set.mem_range, not_exists]
      revert s; decide +kernel) _)
  simpa using key

end Kourovka.Blueprint.TF
