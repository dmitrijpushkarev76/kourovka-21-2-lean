import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.RingTheory.IntegralDomain
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.LinearAlgebra.End.FiniteOrder

/-!
# Joint eigenvalues of commuting endomorphisms, and centralizers of elements with simple eigenvalues
-/

namespace Kourovka.Blueprint.Eigen

open Module Module.End Polynomial

variable {K V : Type*} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- `(a, b)` is a joint eigenvalue of `f` and `h`. -/
def JE (f h : End K V) (a b : K) : Prop := ∃ v : V, v ≠ 0 ∧ f v = a • v ∧ h v = b • v

theorem semisimple {f : End K V} {u : ℕ} (hu : (u : K) ≠ 0) (hf : f ^ u = 1) : f.IsSemisimple :=
  isSemisimple_of_pow_eq_one hu hf

theorem finrank_eigen {f : End K V} (hf : f.IsSemisimple) (a : K) :
    finrank K (f.eigenspace a) = f.charpoly.rootMultiplicity a := by
  rw [← LinearMap.finrank_maxGenEigenspace_eq,
    (isFinitelySemisimple_iff_isSemisimple.mpr hf).maxGenEigenspace_eq_eigenspace]

/-- A joint left eigenvalue is a joint right eigenvalue. -/
theorem JE.of_left {f h : End K V} (hf : f.IsSemisimple) (hc : Commute f h) {φ : V →ₗ[K] K}
    (hφ : φ ≠ 0) {a b : K} (h1 : ∀ v, φ (f v) = a * φ v) (h2 : ∀ v, φ (h v) = b * φ v) :
    JE f h a b := by
  by_contra hn
  have hW : ∀ v ∈ f.eigenspace a, (h - b • 1) v ∈ f.eigenspace a := by
    intro v hv
    rw [mem_eigenspace_iff] at hv ⊢
    have := congrArg (fun g : End K V ↦ g v) hc.eq
    simp only [Module.End.mul_apply] at this
    simp [this, hv, smul_sub, smul_comm a b]
  let L : f.eigenspace a →ₗ[K] f.eigenspace a := (h - b • 1).restrict hW
  have hL : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra hv0
    refine hn ⟨v, fun h ↦ hv0 (Subtype.ext h), mem_eigenspace_iff.1 v.2, ?_⟩
    have h3 : (h - b • 1) (v : V) = 0 := congrArg Subtype.val hv
    simpa [sub_eq_zero] using h3
  have hL' := LinearMap.injective_iff_surjective.1 hL
  refine hφ (LinearMap.ext fun v ↦ ?_)
  have hv : v ∈ ⨆ c, f.eigenspace c := by rw [hf.iSup_eigenspace_eq_top]; trivial
  have hle : ⨆ c, f.eigenspace c ≤ LinearMap.ker φ := by
    refine iSup_le fun c w hw ↦ ?_
    rw [LinearMap.mem_ker]
    by_cases hca : c = a
    · subst hca
      obtain ⟨w', hw'⟩ := hL' ⟨w, hw⟩
      have h3 : (h - b • 1) (w' : V) = w := congrArg Subtype.val hw'
      rw [← h3]
      simp [h2]
    · have h3 := h1 w
      rw [mem_eigenspace_iff.1 hw, map_smul, smul_eq_mul] at h3
      have : (c - a) * φ w = 0 := by rw [sub_mul, h3, sub_self]
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hca)
  exact hle hv

/-- The character of the centralizer on a one-dimensional eigenspace. -/
theorem exists_char {Γ : Type*} [Group Γ] (ρ : Γ →* End K V) {f : End K V}
    (hc : ∀ g, Commute f (ρ g)) {a : K} (ha : finrank K (f.eigenspace a) = 1) :
    ∃ χ : Γ →* Kˣ, (∀ g, ∀ v, f v = a • v → ρ g v = (χ g : K) • v) ∧
      ∀ g b, JE f (ρ g) a b ↔ b = χ g := by
  obtain ⟨⟨v, hv⟩, hv0, hspan⟩ := finrank_eq_one_iff'.1 ha
  have hv0' : v ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
  have key : ∀ g, ∃ b : K, ρ g v = b • v := by
    intro g
    have h1 : ρ g v ∈ f.eigenspace a := by
      rw [mem_eigenspace_iff] at hv ⊢
      have := congrArg (fun g : End K V ↦ g v) (hc g).eq
      simp only [Module.End.mul_apply] at this
      rw [this, hv, map_smul]
    obtain ⟨b, hb⟩ := hspan ⟨_, h1⟩
    exact ⟨b, (congrArg Subtype.val hb).symm⟩
  choose c hc' using key
  have inj : ∀ {b b' : K}, b • v = b' • v → b = b' := fun h ↦ smul_left_injective K hv0' h
  let χ₀ : Γ →* K :=
    { toFun := c
      map_one' := inj (by rw [← hc', map_one, one_smul]; rfl)
      map_mul' := fun g h ↦ inj (by
        rw [← hc', map_mul, Module.End.mul_apply, hc', map_smul, hc', smul_smul, mul_comm]) }
  have h1 : ∀ g, ∀ w, f w = a • w → ρ g w = c g • w := by
    intro g w hw
    obtain ⟨b, hb⟩ := hspan ⟨w, mem_eigenspace_iff.2 hw⟩
    have hb' : b • v = w := congrArg Subtype.val hb
    rw [← hb', map_smul, hc', smul_comm]
  refine ⟨χ₀.toHomUnits, h1, fun g b ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨w, hw0, hw, hw'⟩
    have := (h1 g w hw).symm.trans hw'
    exact (smul_left_injective K hw0 this).symm
  · rintro rfl
    exact ⟨v, hv0', mem_eigenspace_iff.1 hv, hc' g⟩

theorem exists_ne_one {f : End K V} (hs : f.IsSemisimple) (hf : f ≠ 1) :
    ∃ a, a ≠ 1 ∧ f.HasEigenvalue a := by
  by_contra! h
  refine hf (LinearMap.ext fun v ↦ ?_)
  have hv : v ∈ ⨆ c, f.eigenspace c := by rw [hs.iSup_eigenspace_eq_top]; trivial
  have hle : ⨆ c, f.eigenspace c ≤ LinearMap.ker (f - 1) := by
    refine iSup_le fun c w hw ↦ ?_
    rw [LinearMap.mem_ker, LinearMap.sub_apply, mem_eigenspace_iff.1 hw, Module.End.one_apply]
    by_cases hc : c = 1
    · rw [hc, one_smul, sub_self]
    · have h1 : f.eigenspace c = ⊥ := by
        have := h c hc
        rwa [HasEigenvalue, HasUnifEigenvalue, not_not] at this
      rw [h1, Submodule.mem_bot] at hw
      rw [hw, smul_zero, sub_self]
  simpa [sub_eq_zero] using hle hv

theorem card_dvd_of_char {Γ : Type*} [Group Γ] [Finite Γ] (χ : Γ →* Kˣ) (hχ : Function.Injective χ)
    {k : ℕ} (hk : ∀ g, χ g ^ k = 1) : Nat.card Γ ∣ k := by
  haveI : IsCyclic Γ := isCyclic_of_injective_ringHom ((Units.coeHom K).comp χ)
    (Units.val_injective.comp hχ)
  rw [← IsCyclic.exponent_eq_card]
  refine Monoid.exponent_dvd_of_forall_pow_eq_one fun g ↦ hχ ?_
  rw [map_pow, hk, map_one]

theorem zpow_eq_iff {a : K} {u : ℕ} (hu : u ≠ 0) (ha : orderOf a = u) (s t : ℤ) :
    a ^ s = a ^ t ↔ (s : ZMod u) = t := by
  have ha0 : a ≠ 0 := by rintro rfl; rw [orderOf_zero] at ha; exact hu ha.symm
  have h1 := zpow_eq_zpow_iff_modEq (x := Units.mk0 a ha0) (m := s) (n := t)
  rw [← orderOf_units, Units.val_mk0, ha, ← ZMod.intCast_eq_intCast_iff] at h1
  rw [← h1, Units.ext_iff]
  simp

theorem prod_zpow_range {a : K} (ha : a ≠ 0) (e : ℕ → ℤ) (m : ℕ) :
    ∏ i ∈ Finset.range m, a ^ e i = a ^ ∑ i ∈ Finset.range m, e i := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.prod_range_succ, Finset.sum_range_succ, ih, zpow_add₀ ha]

open Classical in
/-- Simultaneous diagonalization when all characteristic roots are simple. -/
theorem diag {Γ : Type*} [Group Γ] (ρ : Γ →* End K V) {f : End K V} (hs : f.IsSemisimple)
    (hc : ∀ g, Commute f (ρ g)) (hnd : f.charpoly.roots.Nodup) (hne : 0 < finrank K V) :
    ∃ χ : K → Γ →* Kˣ, (∀ r ∈ f.charpoly.roots, ∀ g b, JE f (ρ g) r b ↔ b = χ r g) ∧
      (∀ g, LinearMap.det (ρ g) = ∏ r ∈ f.charpoly.roots.toFinset, (χ r g : K)) ∧
      ∀ g, (∀ r ∈ f.charpoly.roots, χ r g = 1) → ρ g = 1 := by
  classical
  have h1 : ∀ r ∈ f.charpoly.roots, finrank K (f.eigenspace r) = 1 := by
    intro r hr
    rw [finrank_eigen hs, ← count_roots]
    exact Multiset.count_eq_one_of_mem hnd hr
  have h2 : ∀ r : K, ∃ χ : Γ →* Kˣ, r ∈ f.charpoly.roots →
      (∀ g, ∀ v, f v = r • v → ρ g v = (χ g : K) • v) ∧ ∀ g b, JE f (ρ g) r b ↔ b = χ g := by
    intro r
    by_cases hr : r ∈ f.charpoly.roots
    · obtain ⟨χ, h⟩ := exists_char ρ hc (h1 r hr)
      exact ⟨χ, fun _ ↦ h⟩
    · exact ⟨1, fun h ↦ absurd h hr⟩
  choose χ hχ using h2
  have h3 : ∀ r : f.charpoly.roots.toFinset, ∃ v, f.HasEigenvector r v := fun r ↦
    ((hasEigenvalue_iff_isRoot_charpoly f _).2
      (isRoot_of_mem_roots (Multiset.mem_toFinset.1 r.2))).exists_hasEigenvector
  choose v hv using h3
  have hcard : Fintype.card f.charpoly.roots.toFinset = finrank K V := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup hnd,
      ← (IsAlgClosed.splits f.charpoly).natDegree_eq_card_roots, LinearMap.charpoly_natDegree]
  haveI : Nonempty f.charpoly.roots.toFinset := Fintype.card_pos_iff.1 (hcard ▸ hne)
  let b := basisOfLinearIndependentOfCardEqFinrank
    (eigenvectors_linearIndependent' f (fun r : f.charpoly.roots.toFinset ↦ (r : K))
      Subtype.val_injective v hv) hcard
  have hb : ∀ r, b r = v r := fun r ↦ by simp [b]
  have hg : ∀ g r, ρ g (b r) = (χ r g : K) • b r := fun g r ↦ by
    rw [hb]
    exact (hχ r (Multiset.mem_toFinset.1 r.2)).1 g _ (mem_eigenspace_iff.1 (hv r).1)
  refine ⟨χ, fun r hr ↦ (hχ r hr).2, fun g ↦ ?_, fun g h ↦ ?_⟩
  · rw [← LinearMap.det_toMatrix b]
    have : LinearMap.toMatrix b b (ρ g) = Matrix.diagonal fun r : f.charpoly.roots.toFinset ↦ (χ r g : K) := by
      ext i j
      rw [LinearMap.toMatrix_apply, hg, map_smul, Finsupp.smul_apply, b.repr_self,
        Matrix.diagonal_apply, Finsupp.single_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    rw [this, Matrix.det_diagonal]
    exact Finset.prod_coe_sort f.charpoly.roots.toFinset fun r ↦ (χ r g : K)
  · refine b.ext fun r ↦ ?_
    rw [hg, h r (Multiset.mem_toFinset.1 r.2)]
    simp

/-- Centralizers of elements of prime order `u` with one orbit of eigenvalues under `a ↦ a ^ Q`, and
at most one eigenvalue more. `Γ` is the centralizer, `x` the element. -/
theorem card_centralizer {Γ : Type*} [Group Γ] [Finite Γ] (ρ : Γ →* End K V)
    (hρ : Function.Injective ρ) (x : Γ) {u m : ℕ} (hu : u.Prime) (huK : (u : K) ≠ 0)
    (hx : orderOf x = u) (hc : ∀ g, Commute x g) {Q : ℤ} (hQ : orderOf (Q : ZMod u) = m)
    (hm : 2 ≤ m)
    (H : ∀ g a b, JE (ρ x) (ρ g) a b → JE (ρ x) (ρ g) (a ^ Q) (b ^ Q))
    (hdet : ∀ g, LinearMap.det (ρ g) = 1) :
    (finrank K V = m ∨ finrank K V = m + 1 → IsMulCommutative Γ) ∧
    (finrank K V = m → Nat.card Γ * (Q - 1).natAbs ∣ (Q ^ m - 1).natAbs) ∧
      (finrank K V = m + 1 → Nat.card Γ ∣ (Q ^ m - 1).natAbs) := by
  classical
  set f := ρ x with hfd
  have hf : f ^ u = 1 := by rw [hfd, ← map_pow, ← hx, pow_orderOf_eq_one, map_one]
  have hs := semisimple huK hf
  have hf1 : f ≠ 1 := by
    intro h
    have h1 : x = 1 := hρ (by rw [map_one]; exact h)
    rw [h1, orderOf_one] at hx
    exact hu.one_lt.ne hx
  have hcf : ∀ g, Commute f (ρ g) := fun g ↦ (hc g).map ρ
  obtain ⟨a, ha1, ha⟩ := exists_ne_one hs hf1
  haveI := Fact.mk hu
  have hau : orderOf a = u := orderOf_eq_prime (pow_eq_one_of_hasEigenvalue hf ha) ha1
  have ha0 : a ≠ 0 := by rintro rfl; rw [orderOf_zero] at hau; exact hu.ne_zero hau.symm
  have H' : ∀ i : ℕ, ∀ g a b, JE f (ρ g) a b → JE f (ρ g) (a ^ Q ^ i) (b ^ Q ^ i) := by
    intro i
    induction i with
    | zero => intro g a b h; simpa using h
    | succ i ih =>
      intro g a b h
      have := H g _ _ (ih g a b h)
      rwa [← zpow_mul, ← zpow_mul, ← pow_succ] at this
  have hpow : ∀ i j : ℕ, i < m → j < m → a ^ Q ^ i = a ^ Q ^ j → i = j := by
    intro i j hi hj h
    rw [zpow_eq_iff hu.ne_zero hau] at h
    push_cast at h
    exact pow_injOn_Iio_orderOf (x := (Q : ZMod u)) (by simpa [hQ] using hi)
      (by simpa [hQ] using hj) h
  have hQ1 : (Q : ZMod u) ≠ 1 := by intro h; rw [h, orderOf_one] at hQ; omega
  have hQ0 : (Q : ZMod u) ≠ 0 := by intro h; rw [h, orderOf_zero] at hQ; omega
  have hQm : (Q : ZMod u) ^ m = 1 := hQ ▸ pow_orderOf_eq_one _
  have heig : ∀ i, a ^ Q ^ i ∈ f.charpoly.roots := by
    intro i
    obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
    obtain ⟨w, hw, hw1, -⟩ := H' i 1 a 1 ⟨v, hv.2, mem_eigenspace_iff.1 hv.1, by simp⟩
    rw [mem_roots (LinearMap.charpoly_monic f).ne_zero, ← hasEigenvalue_iff_isRoot_charpoly]
    exact hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.2 hw1, hw⟩
  set S : Finset K := (Finset.range m).image fun i ↦ a ^ Q ^ i with hS
  have hinj : Set.InjOn (fun i : ℕ ↦ a ^ Q ^ i) (Finset.range m : Set ℕ) := fun i hi j hj h ↦
    hpow i j (by simpa using hi) (by simpa using hj) h
  have hScard : S.card = m := by rw [hS, Finset.card_image_of_injOn hinj, Finset.card_range]
  have hSle : S.val ≤ f.charpoly.roots := by
    rw [Multiset.le_iff_subset S.nodup]
    intro r hr
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (show _ ∈ S from hr)
    exact heig i
  have hsp := IsAlgClosed.splits f.charpoly
  have hcard : f.charpoly.roots.card = finrank K V := by
    rw [← hsp.natDegree_eq_card_roots, LinearMap.charpoly_natDegree]
  set s : ℤ := ∑ i ∈ Finset.range m, Q ^ i with hsig
  have hgeom : s * (Q - 1) = Q ^ m - 1 := geom_sum_mul Q m
  have haS : a ^ s = 1 := by
    rw [← zpow_zero a, zpow_eq_iff hu.ne_zero hau]
    have h1 := congrArg (Int.cast : ℤ → ZMod u) hgeom
    push_cast at h1 ⊢
    rw [hQm, sub_self] at h1
    exact (mul_eq_zero.1 h1).resolve_right (sub_ne_zero.2 hQ1)
  have hprodS : (∏ r ∈ S, r) = 1 := by
    rw [hS, Finset.prod_image hinj, prod_zpow_range ha0, haS]
  have hne : ∀ g (χ : K → Γ →* Kˣ), (χ a g : K) ≠ 0 := fun g χ ↦ (χ a g).ne_zero
  -- the values of the characters on the orbit
  have hchar : ∀ (χ : K → Γ →* Kˣ), (∀ r ∈ f.charpoly.roots, ∀ g b, JE f (ρ g) r b ↔ b = χ r g) →
      ∀ g i, ((χ (a ^ Q ^ i) g : Kˣ) : K) = (χ a g : K) ^ Q ^ i := by
    intro χ h1 g i
    have h2 : JE f (ρ g) a (χ a g) := (h1 a (by simpa using heig 0) g _).2 rfl
    exact ((h1 _ (heig i) g _).1 (H' i g _ _ h2)).symm
  have natAbs : ∀ (c : Kˣ) (n : ℤ), (c : K) ^ n = 1 → c ^ n.natAbs = 1 := by
    intro c n h
    have h1 : c ^ n = 1 := Units.ext (by rw [Units.val_zpow_eq_zpow_val, h, Units.val_one])
    rcases Int.natAbs_eq n with h2 | h2
    · rw [h2, zpow_natCast] at h1; exact h1
    · rw [h2, zpow_neg, zpow_natCast, inv_eq_one] at h1; exact h1
  have comm : ∀ χ : Γ →* Kˣ, Function.Injective χ → IsMulCommutative Γ := fun χ h ↦
    ⟨⟨fun g g' ↦ h (by rw [map_mul, map_mul, mul_comm])⟩⟩
  have hfin : m ≤ finrank K V := by
    rw [← hcard, ← hScard]; exact Multiset.card_le_card hSle
  have caseA : finrank K V = m → ∃ χ : Γ →* Kˣ, Function.Injective χ ∧
      ∀ g, χ g ^ s.natAbs = 1 := by
    intro hN
    have hR : S.val = f.charpoly.roots :=
      Multiset.eq_of_le_of_card_le hSle (by rw [hcard, hN]; exact hScard.ge)
    obtain ⟨χ, h1, h2, h3⟩ := diag ρ hs hcf (hR ▸ S.nodup) (by omega)
    refine ⟨χ a, ?_, fun g ↦ natAbs _ _ ?_⟩
    · rw [injective_iff_map_eq_one]
      intro g hg
      refine hρ ((h3 g fun r hr ↦ ?_).trans (map_one ρ).symm)
      rw [← hR] at hr
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (show _ ∈ S from hr)
      exact Units.ext (by rw [hchar χ h1, hg]; simp)
    · have h4 := h2 g
      rw [hdet, ← hR, Finset.val_toFinset, hS, Finset.prod_image hinj] at h4
      rw [← prod_zpow_range (hne g χ), h4]
      exact Finset.prod_congr rfl fun i _ ↦ (hchar χ h1 g i).symm
  have caseB : finrank K V = m + 1 → ∃ χ : Γ →* Kˣ, Function.Injective χ ∧
      ∀ g, χ g ^ (Q ^ m - 1).natAbs = 1 := by
    intro hN
    obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.1 hSle
    have ht1 : t.card = 1 := by
      have := congrArg Multiset.card ht
      rw [Multiset.card_add, hcard, hN] at this
      have h5 : S.val.card = m := hScard
      omega
    obtain ⟨η, rfl⟩ := Multiset.card_eq_one.1 ht1
    have hη : η = 1 := by
      have h1 := det_eq_prod_roots_charpoly_of_splits hsp
      rw [hfd, hdet, ← hfd, ht, Multiset.prod_add, Multiset.prod_singleton] at h1
      have h2 : S.val.prod = 1 := by
        rw [← hprodS, Finset.prod_eq_multiset_prod]; simp
      rw [h2, one_mul] at h1
      exact h1.symm
    subst hη
    have h1S : (1 : K) ∉ S := by
      intro h
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
      rw [← zpow_zero a, zpow_eq_iff hu.ne_zero hau] at hi
      push_cast at hi
      exact pow_ne_zero i hQ0 hi
    have hR : f.charpoly.roots = (insert 1 S).val := by
      rw [ht, Finset.insert_val_of_notMem h1S, ← Multiset.singleton_add, add_comm]
    obtain ⟨χ, h1, h2, h3⟩ := diag ρ hs hcf (hR ▸ (insert 1 S).nodup) (by omega)
    have h5 : ∀ g, (χ 1 g : K) * (χ a g : K) ^ s = 1 := by
      intro g
      have h4 := h2 g
      rw [hdet, hR, Finset.val_toFinset, Finset.prod_insert h1S, hS, Finset.prod_image hinj] at h4
      rw [← prod_zpow_range (hne g χ), Finset.prod_congr rfl fun i _ ↦ (hchar χ h1 g i).symm]
      exact h4.symm
    refine ⟨χ a, ?_, fun g ↦ natAbs _ _ ?_⟩
    · rw [injective_iff_map_eq_one]
      intro g hg
      refine hρ ((h3 g fun r hr ↦ ?_).trans (map_one ρ).symm)
      rw [hR, Finset.mem_val, Finset.mem_insert] at hr
      rcases hr with rfl | hr
      · have := h5 g
        rw [hg, Units.val_one, one_zpow, mul_one] at this
        exact Units.ext this
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hr
        exact Units.ext (by rw [hchar χ h1, hg]; simp)
    · have h6 := hchar χ h1 g m
      have h7 : a ^ Q ^ m = a := by
        conv_rhs => rw [← zpow_one a]
        rw [zpow_eq_iff hu.ne_zero hau]
        push_cast
        exact hQm
      rw [h7] at h6
      rw [zpow_sub₀ (hne g χ), ← h6, zpow_one, div_self (hne g χ)]
  refine ⟨?_, fun hN ↦ ?_, fun hN ↦ ?_⟩
  · rintro (hN | hN)
    · obtain ⟨χ, h1, -⟩ := caseA hN
      exact comm χ h1
    · obtain ⟨χ, h1, -⟩ := caseB hN
      exact comm χ h1
  · obtain ⟨χ, h1, h2⟩ := caseA hN
    rw [← hgeom, Int.natAbs_mul]
    exact Nat.mul_dvd_mul_right (card_dvd_of_char χ h1 h2) _
  · obtain ⟨χ, h1, h2⟩ := caseB hN
    exact card_dvd_of_char χ h1 h2

end Kourovka.Blueprint.Eigen
