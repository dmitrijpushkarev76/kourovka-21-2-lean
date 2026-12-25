import KourovkaLean.TrackB.IV.TorDiv
import KourovkaLean.TrackB.IV.TorInj

/-!
# `IV_torus_link` from the statement that the split torus is a maximal torus
-/

namespace Kourovka.Blueprint.TB4

open Subgroup Allowed
open TauCeti (LieTypeIndex ValidLieTypeIndex fixedSubgroup)

section
variable (d : ValidLieTypeIndex)

instance factChar : Fact d.val.characteristic.Prime := ⟨d.val.characteristic_prime⟩

/-- `X = ι(X)` as a subgroup of `GL_N`, and what `IsRealization` says about it. -/
structure Real (N : ℕ) (ι : d.AmbientGroup →* GL (Fin N) d.Closure) : Prop where
  inj : Function.Injective ι
  frob : ∀ g, frobGL 1 (ι g) = ι (d.primeFrobenius g)
  stein : ∃ F : ι.range →* ι.range, IsSteinberg d.val.characteristic F ∧
    ∀ g, ((F ⟨ι g, g, rfl⟩ : ι.range) : GL (Fin N) d.Closure) = ι (d.steinberg g)
  cen : ∀ s ∈ ι.range, IsSemisimpleElt s → IsConnReductive (centralizer {s} ⊓ ι.range) ∧
    ∀ T, IsMaxTorus T (centralizer {s} ⊓ ι.range) → s ∈ T ∧ IsMaxTorus T ι.range

variable {d}

theorem Real.of {N : ℕ} {ι : d.AmbientGroup →* GL (Fin N) d.Closure} (h : IsRealization d N ι) :
    Real d N ι := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, fun g ↦ Units.ext (Matrix.ext fun i j ↦ ?_), h3, h4⟩
  rw [frobGL_apply, h2, pow_one]

variable {N : ℕ} {ι : d.AmbientGroup →* GL (Fin N) d.Closure} (h : Real d N ι)
include h

theorem Real.fr : ∀ g ∈ ι.range, frobGL 1 g ∈ ι.range := by
  rintro _ ⟨g, rfl⟩
  exact ⟨_, (h.frob g).symm⟩

theorem Real.red : IsConnReductive ι.range := by
  have h1 := (h.cen 1 (one_mem _) ⟨1, fun t ht ↦ by
    rw [zpowers_one_eq_bot, mem_bot] at ht
    subst ht
    simpa using Matrix.isDiag_one⟩).1
  have h2 : centralizer {(1 : GL (Fin N) d.Closure)} ⊓ ι.range = ι.range := by
    refine inf_eq_right.2 fun x _ ↦ ?_
    rw [mem_centralizer_singleton_iff]; exact Commute.one_right x
  rwa [h2] at h1

/-- `T₀ = ι(weightTorus)`. -/
theorem Real.split_facts :
    (∀ s ∈ d.weightTorus.range.map ι, ∀ t ∈ d.weightTorus.range.map ι, s * t = t * s) ∧
    (∀ s ∈ d.weightTorus.range.map ι, ∃ n, ¬ d.val.characteristic ∣ n ∧ s ^ n = 1) ∧
    ∀ s ∈ d.weightTorus.range.map ι, ∀ n : ℕ, n ≠ 0 → ∃ t ∈ d.weightTorus.range.map ι, t ^ n = s := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩ _ ⟨_, ⟨t, rfl⟩, rfl⟩
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, mul_comm]
  · rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
    obtain ⟨m, hm, hfix⟩ := exists_frob_fix (p := d.val.characteristic)
      (Finset.univ.image fun i ↦ ((s i : d.Closureˣ) : d.Closure))
    have hp := d.val.characteristic_prime
    refine ⟨d.val.characteristic ^ m - 1, fun hd ↦ ?_, ?_⟩
    · have h1 : d.val.characteristic ∣ d.val.characteristic ^ m := dvd_pow_self _ (by omega)
      have h2 : 1 ≤ d.val.characteristic ^ m := Nat.one_le_pow _ _ hp.pos
      have h3 := (Nat.dvd_sub_iff_right (by omega) h1).1 hd
      exact hp.one_lt.not_ge (Nat.le_of_dvd one_pos h3)
    · rw [← map_pow, ← map_pow]
      have h1 : s ^ (d.val.characteristic ^ m - 1) = 1 := by
        funext i
        have h2 := hfix _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        have h3 : (s i) ^ d.val.characteristic ^ m = s i := Units.ext (by
          rw [Units.val_pow_eq_pow_val]; exact h2)
        have h4 : 1 ≤ d.val.characteristic ^ m := Nat.one_le_pow _ _ hp.pos
        have h5 : (s i) ^ (d.val.characteristic ^ m - 1) * s i = s i := by
          rw [← pow_succ, Nat.sub_add_cancel h4, h3]
        rw [Pi.pow_apply, Pi.one_apply]
        exact mul_eq_right.1 h5
      rw [h1, map_one, map_one]
  · rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩ n hn
    have h1 : ∀ i, ∃ t : d.Closureˣ, t ^ n = s i := by
      intro i
      obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq ((s i : d.Closureˣ) : d.Closure)
        (Nat.pos_of_ne_zero hn)
      have ht0 : t ≠ 0 := by
        rintro rfl; rw [zero_pow hn] at ht; exact (s i).ne_zero ht.symm
      exact ⟨Units.mk0 t ht0, Units.ext (by rw [Units.val_pow_eq_pow_val]; exact ht)⟩
    choose t ht using h1
    refine ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, ?_⟩
    rw [← map_pow, ← map_pow]
    congr 2
    exact funext ht

theorem Real.split_diag : IsDiagonalizable (d.weightTorus.range.map ι) :=
  diagz_comm h.split_facts.1 h.split_facts.2.1

theorem map_cj (g : d.AmbientGroup) (T : Subgroup d.AmbientGroup) :
    (T.map (MulAut.conj g).toMonoidHom).map ι = cj (ι g) (T.map ι) := by
  ext x
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    refine mem_cj.2 ⟨t, ht, ?_⟩
    simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply, map_mul, map_inv]
    group
  · intro hx
    obtain ⟨t, ht, h1⟩ := mem_cj.1 hx
    refine ⟨g * t * g⁻¹, ⟨t, ht, rfl⟩, ?_⟩
    rw [map_mul, map_mul, h1, map_inv]; group

/-- The link, if the split torus is maximal. -/
theorem link_of (hTP : Ext_TorusParametrization)
    (h0 : IsMaxTorus (d.weightTorus.range.map ι) ι.range) (T : Subgroup d.AmbientGroup) :
    IsMaxTorus (T.map ι) ι.range ↔ IsAmbientTorus d T := by
  constructor
  · intro hT
    obtain ⟨⟨_, g, rfl⟩, hg⟩ := maxTorus_conj h.cen h.fr hTP h.red hT h0
    refine ⟨g, ?_⟩
    refine Subgroup.map_injective h.inj ?_
    rw [map_cj h]; exact hg
  · rintro ⟨g, rfl⟩
    rw [map_cj h]
    exact maxTorus_cj h0 ⟨g, rfl⟩

/-- The split torus is maximal, if it is its own centralizer. -/
theorem max_of_cent (hU : Ext_UnipotentCount) (hTC : Ext_TorusCount) (hTP : Ext_TorusParametrization)
    (hc : ∀ g : d.AmbientGroup, (∀ t ∈ d.weightTorus.range, g * t = t * g) →
      g ∈ d.weightTorus.range) : IsMaxTorus (d.weightTorus.range.map ι) ι.range := by
  have hS : d.weightTorus.range.map ι ≤ ι.range := by rintro _ ⟨x, -, rfl⟩; exact ⟨x, rfl⟩
  obtain ⟨T, hT, hST⟩ := le_maxTorus h.cen h.fr hU hTC hTP hS h.split_diag h.split_facts.2.2
  have h1 : T = d.weightTorus.range.map ι := by
    refine le_antisymm (fun t ht ↦ ?_) hST
    obtain ⟨g, rfl⟩ := hT.2.1 ht
    refine ⟨g, hc g fun u hu ↦ h.inj ?_, rfl⟩
    obtain ⟨P, hP⟩ := hT.1.2
    rw [map_mul, map_mul]
    exact Blueprint.diag_comm hP ht (hST ⟨u, hu, rfl⟩)
  rwa [← h1]

/-- The split torus is maximal, if the rank of the maximal tori is at most `rank d`. -/
theorem max_of_rank (hd : TorusCase d.val) (hU : Ext_UnipotentCount) (hTC : Ext_TorusCount)
    (hTP : Ext_TorusParametrization)
    (hr : ∀ T, IsMaxTorus T ι.range → ∃ r, IsRank T r ∧ r ≤ d.rank) :
    IsMaxTorus (d.weightTorus.range.map ι) ι.range := by
  have hS : d.weightTorus.range.map ι ≤ ι.range := by rintro _ ⟨x, -, rfl⟩; exact ⟨x, rfl⟩
  obtain ⟨T, hT, hST⟩ := le_maxTorus h.cen h.fr hU hTC hTP hS h.split_diag h.split_facts.2.2
  obtain ⟨r, hr1, hr2⟩ := hr T hT
  have h1 := eq_of_torsion hT.1.2 hST hr1 hr2 (ι.comp d.weightTorus)
    (h.inj.comp (weightTorus_inj d hd)) (by rw [MonoidHom.range_comp])
  rwa [h1]
end

end Kourovka.Blueprint.TB4
