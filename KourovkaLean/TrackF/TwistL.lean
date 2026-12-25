import KourovkaLean.TrackF.ExcL
import KourovkaLean.TrackC.TwistedInput

/-!
# TEXT M, 2.4, for graph-field endomorphisms, over `F̄_ℓ`

The proofs are those of `TrackC/TwistedDatum.lean`, `TrackC/TwistedInput.lean`; the structure constants
are a hypothesis.
-/

namespace Kourovka.Blueprint.TF

open TauCeti Allowed Subgroup Module
open Item4 (Fbar)

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

section

open DynkinType

variable {t : DynkinType} {ht : t.Valid} {S₁ S₂ : Type} {θ : Fin t.numRoots}
  {α₁ β₁ : S₁ → Fin t.numRoots} {α₂ α₂' β₂ β₂' : S₂ → Fin t.numRoots}
  {f : (Fin t.rank → ℤ) →+ ℤ} {K : Type} [Field K]

theorem twisted_orbitBound [Fintype S₁] [Fintype S₂] [DecidableEq S₁] [DecidableEq S₂]
    [(t.rationalRootSystem ht).IsNotG2] [IsAlgClosed K] (D : t.ChevalleyDatum ht) {p : ℕ}
    [hp : Fact p.Prime] [CharP K p] {k : ℕ} (hk : k ≠ 0)
    (Φ : D.points K →* D.points K) [Finite (fixedSubgroup Φ)]
    (hperf : commutator (fixedSubgroup Φ) = ⊤) (ρ : Fin t.numRoots → Fin t.numRoots)
    (hΦ : ∀ γ, ∃ e : K, e ≠ 0 ∧ ∀ u : K, Φ (D.rootSubgroupPoints γ K (.ofAdd u)) =
      D.rootSubgroupPoints (ρ γ) K (.ofAdd (e * u ^ p ^ k)))
    (hΦ2 : ∀ γ, ∀ u : K, Φ (Φ (D.rootSubgroupPoints γ K (.ofAdd u))) =
      D.rootSubgroupPoints γ K (.ofAdd (u ^ p ^ (k * 2))))
    (h : HighRoot t ht (S₁ ⊕ (S₂ ⊕ S₂)) θ (Sum.elim α₁ (Sum.elim α₂ α₂'))
      (Sum.elim β₁ (Sum.elim β₂ β₂')) f)
    (hcst : ∀ s, ((t.structureConstant ht (Sum.elim α₁ (Sum.elim α₂ α₂') s)
      (Sum.elim β₁ (Sum.elim β₂ β₂') s) : ℤ) : K) ≠ 0)
    (hθ : ρ θ = θ) (hθ' : ρ ((t.simplyConnectedRootDatum ht).reflectionPerm θ θ) =
      (t.simplyConnectedRootDatum ht).reflectionPerm θ θ)
    (hα₁ : ∀ s, ρ (α₁ s) = α₁ s) (hβ₁ : ∀ s, ρ (β₁ s) = β₁ s)
    (hα₂ : ∀ s, ρ (α₂ s) = α₂' s) (hα₂' : ∀ s, ρ (α₂' s) = α₂ s)
    (hβ₂ : ∀ s, ρ (β₂ s) = β₂' s) (hβ₂' : ∀ s, ρ (β₂' s) = β₂ s) :
    OrbitBoundL ℓ (FixedPointCandidate Φ) p
      ((p ^ k) ^ Fintype.card S₁ * (p ^ (k * 2)) ^ Fintype.card S₂) := by
  classical
  obtain ⟨π, hπ⟩ := exists_toDCQ hperf
  choose e he0 he using hΦ
  have hq : p ^ k ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  have hk2 : k * 2 ≠ 0 := by omega
  let x := fun γ ↦ D.rootSubgroupPoints γ K
  have xinj : ∀ γ {u v : K}, x γ (.ofAdd u) = x γ (.ofAdd v) → u = v := fun γ u v h ↦
    Multiplicative.ofAdd.injective (D.rootSubgroupPoints_injective γ K h)
  -- the elements over `K`
  let X : S₁ ⊕ S₂ → Multiplicative K →* D.points K := Sum.elim (fun s ↦ x (α₁ s))
    (fun s ↦ twistHom (p := p) D k (α₂ s) (α₂' s) (e (α₂ s))
      (h.comm_αα D K (.inr (.inl s)) (.inr (.inr s))))
  let Y : S₁ ⊕ S₂ → Multiplicative K →* D.points K := Sum.elim (fun s ↦ x (β₁ s))
    (fun s ↦ twistHom (p := p) D k (β₂ s) (β₂' s) (e (β₂ s))
      (h.comm_ββ D K (.inr (.inl s)) (.inr (.inr s))))
  have hX2 : ∀ s (u : K), X (.inr s) (.ofAdd u) =
    x (α₂ s) (.ofAdd u) * x (α₂' s) (.ofAdd (e (α₂ s) * u ^ p ^ k)) := fun _ _ ↦ rfl
  have hY2 : ∀ s (u : K), Y (.inr s) (.ofAdd u) =
    x (β₂ s) (.ofAdd u) * x (β₂' s) (.ofAdd (e (β₂ s) * u ^ p ^ k)) := fun _ _ ↦ rfl
  let AA : S₁ ⊕ S₂ → AddSubgroup K := Sum.elim (fun s ↦ solSet K p k (e (α₁ s)))
    (fun _ ↦ solSet K p (k * 2) 1)
  let BB : S₁ ⊕ S₂ → AddSubgroup K := Sum.elim (fun s ↦ solSet K p k (e (β₁ s)))
    (fun _ ↦ solSet K p (k * 2) 1)
  -- fixed points
  have fix2 : ∀ γ γ', ρ γ = γ' → ρ γ' = γ →
      (∀ u v : K, Commute (x γ (.ofAdd u)) (x γ' (.ofAdd v))) → ∀ u : K,
      u ∈ solSet K p (k * 2) 1 → Φ (x γ (.ofAdd u) * x γ' (.ofAdd (e γ * u ^ p ^ k))) =
        x γ (.ofAdd u) * x γ' (.ofAdd (e γ * u ^ p ^ k)) := by
    intro γ γ' h1 h2 hc u hu
    have h3 : Φ (x γ (.ofAdd u)) = x γ' (.ofAdd (e γ * u ^ p ^ k)) := by rw [← h1]; exact he γ u
    have h4 := hΦ2 γ u
    rw [mem_solSet, one_mul] at hu
    rw [hu] at h4
    have h5 : Φ (x γ' (.ofAdd (e γ * u ^ p ^ k))) = x γ (.ofAdd u) := by rw [← h3]; exact h4
    rw [map_mul, h3, h5, (hc _ _).eq]
  have hXf : ∀ s (u : K), u ∈ AA s → Φ (X s (.ofAdd u)) = X s (.ofAdd u) := by
    rintro (s | s) u hu
    · have h1 := he (α₁ s) u
      rw [hα₁, mem_solSet.1 hu] at h1
      exact h1
    · exact fix2 _ _ (hα₂ s) (hα₂' s) (h.comm_αα D K (.inr (.inl s)) (.inr (.inr s))) u hu
  have hYf : ∀ s (u : K), u ∈ BB s → Φ (Y s (.ofAdd u)) = Y s (.ofAdd u) := by
    rintro (s | s) u hu
    · have h1 := he (β₁ s) u
      rw [hβ₁, mem_solSet.1 hu] at h1
      exact h1
    · exact fix2 _ _ (hβ₂ s) (hβ₂' s) (h.comm_ββ D K (.inr (.inl s)) (.inr (.inr s))) u hu
  have hθf : ∀ c : K, Φ (x θ (.ofAdd c)) = x θ (.ofAdd c) ↔ c ∈ solSet K p k (e θ) := by
    intro c
    have h1 := he θ c
    rw [hθ] at h1
    change Φ (x θ (.ofAdd c)) = x θ _ at h1
    rw [h1, mem_solSet]
    exact ⟨fun h ↦ xinj θ h, fun h ↦ by rw [h]⟩
  -- the commutator pairing
  let N : S₁ ⊕ (S₂ ⊕ S₂) → K := fun s ↦ ((t.structureConstant ht
    (Sum.elim α₁ (Sum.elim α₂ α₂') s) (Sum.elim β₁ (Sum.elim β₂ β₂') s) : ℤ) : K)
  have hN : ∀ s, N s ≠ 0 := hcst
  let b : S₁ ⊕ S₂ → K → K → K := Sum.elim (fun s v u ↦ N (.inl s) * (u * v))
    (fun s v u ↦ N (.inr (.inl s)) * (u * v) +
      N (.inr (.inr s)) * ((e (α₂ s) * u ^ p ^ k) * (e (β₂ s) * v ^ p ^ k)))
  have hrelK : ∀ s (u v : K), X s (.ofAdd u) * Y s (.ofAdd v) =
      x θ (.ofAdd (b s v u)) * (Y s (.ofAdd v) * X s (.ofAdd u)) := by
    rintro (s | s) u v
    · exact h.rel D K (.inl s) u v
    · have r1 := h.rel D K (.inr (.inl s)) u v
      have r2 := h.rel D K (.inr (.inr s)) (e (α₂ s) * u ^ p ^ k) (e (β₂ s) * v ^ p ^ k)
      have c1 := h.comm_αβ D K (.inr (.inl s)) (.inr (.inr s)) (by simp) u (e (β₂ s) * v ^ p ^ k)
      have c2 := h.comm_αβ D K (.inr (.inr s)) (.inr (.inl s)) (by simp) (e (α₂ s) * u ^ p ^ k) v
      have z1 := fun c w ↦ h.comm_θα D K (.inr (.inl s)) c w
      have z2 := fun c w ↦ h.comm_θβ D K (.inr (.inl s)) c w
      rw [hX2, hY2]
      simp only [Sum.elim_inr, Sum.elim_inl] at r1 r2 c1 c2 z1 z2
      change x (α₂ s) _ * x (α₂' s) _ * (x (β₂ s) _ * x (β₂' s) _) =
        x θ (.ofAdd (N (.inr (.inl s)) * (u * v) +
      N (.inr (.inr s)) * ((e (α₂ s) * u ^ p ^ k) * (e (β₂ s) * v ^ p ^ k)))) *
          (x (β₂ s) _ * x (β₂' s) _ * (x (α₂ s) _ * x (α₂' s) _))
      rw [ofAdd_add, (x θ).map_mul]
      exact pair_rel r1 r2 c1 c2 (z1 _ u) (z2 _ v)
  have hbC : ∀ s v u, v ∈ BB s → u ∈ AA s → b s v u ∈ solSet K p k (e θ) := by
    intro s v u hv hu
    rw [← hθf]
    have h1 : x θ (.ofAdd (b s v u)) =
        X s (.ofAdd u) * Y s (.ofAdd v) * (Y s (.ofAdd v) * X s (.ofAdd u))⁻¹ := by
      rw [hrelK, mul_inv_cancel_right]
    rw [h1, map_mul, map_mul, map_inv, map_mul, hXf s u hu, hYf s v hv]
  -- commutation over `K`
  have hXX : ∀ s s' (u v : K), Commute (X s (.ofAdd u)) (X s' (.ofAdd v)) := by
    rintro (s | s) (s' | s') u v
    · exact h.comm_αα D K (.inl s) (.inl s') u v
    · exact (h.comm_αα D K (.inl s) (.inr (.inl s')) u _).mul_right
        (h.comm_αα D K (.inl s) (.inr (.inr s')) u _)
    · exact (h.comm_αα D K (.inr (.inl s)) (.inl s') _ v).mul_left
        (h.comm_αα D K (.inr (.inr s)) (.inl s') _ v)
    · exact ((h.comm_αα D K (.inr (.inl s)) (.inr (.inl s')) _ _).mul_right
        (h.comm_αα D K (.inr (.inl s)) (.inr (.inr s')) _ _)).mul_left
        ((h.comm_αα D K (.inr (.inr s)) (.inr (.inl s')) _ _).mul_right
        (h.comm_αα D K (.inr (.inr s)) (.inr (.inr s')) _ _))
  have hYY : ∀ s s' (u v : K), Commute (Y s (.ofAdd u)) (Y s' (.ofAdd v)) := by
    rintro (s | s) (s' | s') u v
    · exact h.comm_ββ D K (.inl s) (.inl s') u v
    · exact (h.comm_ββ D K (.inl s) (.inr (.inl s')) u _).mul_right
        (h.comm_ββ D K (.inl s) (.inr (.inr s')) u _)
    · exact (h.comm_ββ D K (.inr (.inl s)) (.inl s') _ v).mul_left
        (h.comm_ββ D K (.inr (.inr s)) (.inl s') _ v)
    · exact ((h.comm_ββ D K (.inr (.inl s)) (.inr (.inl s')) _ _).mul_right
        (h.comm_ββ D K (.inr (.inl s)) (.inr (.inr s')) _ _)).mul_left
        ((h.comm_ββ D K (.inr (.inr s)) (.inr (.inl s')) _ _).mul_right
        (h.comm_ββ D K (.inr (.inr s)) (.inr (.inr s')) _ _))
  have hXY : ∀ s s', s ≠ s' → ∀ u v : K, Commute (X s (.ofAdd u)) (Y s' (.ofAdd v)) := by
    rintro (s | s) (s' | s') hss u v
    · exact h.comm_αβ D K (.inl s) (.inl s') (by simpa using hss) u v
    · exact (h.comm_αβ D K (.inl s) (.inr (.inl s')) (by simp) u _).mul_right
        (h.comm_αβ D K (.inl s) (.inr (.inr s')) (by simp) u _)
    · exact (h.comm_αβ D K (.inr (.inl s)) (.inl s') (by simp) _ v).mul_left
        (h.comm_αβ D K (.inr (.inr s)) (.inl s') (by simp) _ v)
    · have hs : s ≠ s' := fun h ↦ hss (by rw [h])
      exact ((h.comm_αβ D K (.inr (.inl s)) (.inr (.inl s')) (by simpa using hs) _ _).mul_right
        (h.comm_αβ D K (.inr (.inl s)) (.inr (.inr s')) (by simp) _ _)).mul_left
        ((h.comm_αβ D K (.inr (.inr s)) (.inr (.inl s')) (by simp) _ _).mul_right
        (h.comm_αβ D K (.inr (.inr s)) (.inr (.inr s')) (by simpa using hs) _ _))
  have hθX : ∀ s (c u : K), Commute (x θ (.ofAdd c)) (X s (.ofAdd u)) := by
    rintro (s | s) c u
    · exact h.comm_θα D K (.inl s) c u
    · exact (h.comm_θα D K (.inr (.inl s)) c _).mul_right (h.comm_θα D K (.inr (.inr s)) c _)
  have hθY : ∀ s (c u : K), Commute (x θ (.ofAdd c)) (Y s (.ofAdd u)) := by
    rintro (s | s) c u
    · exact h.comm_θβ D K (.inl s) c u
    · exact (h.comm_θβ D K (.inr (.inl s)) c _).mul_right (h.comm_θβ D K (.inr (.inr s)) c _)
  -- scalars from the field with `Q` elements
  have hscal : ∀ s v u r, r ^ p ^ k = r → b s v (r * u) = r * b s v u := by
    rintro (s | s) v u r hr
    · change N _ * (r * u * v) = r * (N _ * (u * v)); ring
    · change N _ * (r * u * v) + N _ * ((e (α₂ s) * (r * u) ^ p ^ k) * _) = r * (N _ * (u * v) + _)
      rw [mul_pow, hr]; ring
  have hAscal : ∀ s u r, r ^ p ^ k = r → u ∈ AA s → r * u ∈ AA s := by
    rintro (s | s) u r hr hu
    · change e (α₁ s) * (r * u) ^ p ^ k = r * u
      rw [mul_pow, hr, mul_left_comm, mem_solSet.1 hu]
    · change 1 * (r * u) ^ p ^ (k * 2) = r * u
      have h1 : 1 * u ^ p ^ (k * 2) = u := hu
      have h2 : r ^ p ^ (k * 2) = r := by rw [mul_two, pow_add, pow_mul, hr, hr]
      rw [one_mul] at h1
      rw [one_mul, mul_pow, h1, h2]
  have hnz : ∀ s v, v ∈ BB s → v ≠ 0 → ∃ u ∈ AA s, b s v u ≠ 0 := by
    rintro (s | s) v hv hv0
    · obtain ⟨u, hu, hu0⟩ := exists_ne_zero_mem_solSet (K := K) (p := p) hk (he0 (α₁ s))
      exact ⟨u, hu, mul_ne_zero (hN _) (mul_ne_zero hu0 hv0)⟩
    · by_contra hc
      push Not at hc
      have hv1 : v ^ p ^ (k * 2) = v := by
        have : 1 * v ^ p ^ (k * 2) = v := hv
        rwa [one_mul] at this
      have h1 : ∀ w : K, w ^ p ^ (k * 2) = w → N (.inr (.inl s)) * w +
          N (.inr (.inr s)) * (e (α₂ s) * e (β₂ s)) * w ^ p ^ k = 0 := by
        intro w hw
        have h2 := hc (w / v) (by change 1 * _ = _; rw [one_mul, div_pow, hw, hv1])
        change N _ * (w / v * v) + N _ * ((e (α₂ s) * (w / v) ^ p ^ k) * (e (β₂ s) * v ^ p ^ k)) = 0
          at h2
        have h3 : (w / v) ^ p ^ k * v ^ p ^ k = w ^ p ^ k := by
          rw [← mul_pow, div_mul_cancel₀ _ hv0]
        rw [div_mul_cancel₀ _ hv0] at h2
        rw [← h2, ← h3]; ring
      have h2 := h1 1 (one_pow _)
      rw [one_pow, mul_one, mul_one] at h2
      have h3 : ∀ w : K, w ^ p ^ (k * 2) = w → w ^ p ^ k = w := by
        intro w hw
        have h4 := h1 w hw
        have h5 : N (.inr (.inl s)) * (w - w ^ p ^ k) = 0 := by
          linear_combination h4 - w ^ p ^ k * h2
        exact (sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left (hN _))).symm
      have h6 : solSet K p (k * 2) 1 ≤ solSet K p k 1 := fun w hw ↦ by
        rw [mem_solSet, one_mul] at hw ⊢
        exact h3 w hw
      haveI : Finite (solSet K p k (1 : K)) := Nat.finite_of_card_ne_zero (by
        rw [card_solSet hk one_ne_zero]; exact hq)
      have h7 := Nat.card_mono (Set.toFinite _) h6
      change Nat.card (solSet K p (k * 2) (1 : K)) ≤ Nat.card (solSet K p k (1 : K)) at h7
      rw [card_solSet hk2 one_ne_zero, card_solSet hk one_ne_zero] at h7
      exact absurd ((Nat.pow_le_pow_iff_right hp.out.one_lt).1 h7) (by omega)
  -- the elements in the fixed points
  let a' : ∀ s, Multiplicative (AA s) →* fixedSubgroup Φ := fun s ↦
    ((X s).comp (AA s).subtype.toMultiplicative).codRestrict _ fun u ↦ hXf s _ u.toAdd.2
  let b' : ∀ s, Multiplicative (BB s) →* fixedSubgroup Φ := fun s ↦
    ((Y s).comp (BB s).subtype.toMultiplicative).codRestrict _ fun u ↦ hYf s _ u.toAdd.2
  let z' : Multiplicative (solSet K p k (e θ)) →* fixedSubgroup Φ :=
    ((x θ).comp (solSet K p k (e θ)).subtype.toMultiplicative).codRestrict _
      fun u ↦ (hθf _).2 u.toAdd.2
  haveI : ∀ s, Finite (BB s) := by
    rintro (s | s)
    · exact Nat.finite_of_card_ne_zero (by
        change Nat.card (solSet K p k (e (β₁ s))) ≠ 0
        rw [card_solSet hk (he0 _)]; exact hq)
    · exact Nat.finite_of_card_ne_zero (by
        change Nat.card (solSet K p (k * 2) (1 : K)) ≠ 0
        rw [card_solSet hk2 one_ne_zero]; exact pow_ne_zero _ hp.out.ne_zero)
  have key := heis_orbitBound (ℓ := ℓ) (T := FixedPointCandidate Φ) (S := S₁ ⊕ S₂) (A := fun s ↦ AA s)
    (B := fun s ↦ BB s) (C := solSet K p k (e θ)) (p := p) (isPGroup_addSubgroup _)
    (fun _ ↦ isPGroup_addSubgroup _) (fun _ ↦ isPGroup_addSubgroup _)
    (fun s ↦ π.comp (a' s)) (fun s ↦ π.comp (b' s)) (π.comp z')
    (fun s v u ↦ ⟨b s v u, hbC s v u v.2 u.2⟩)
    (fun s s' u v ↦ Commute.map (Subtype.ext (hXX s s' _ _).eq) π)
    (fun s s' u v ↦ Commute.map (Subtype.ext (hYY s s' _ _).eq) π)
    (fun s u c ↦ Commute.map (Subtype.ext (hθX s _ _).eq) π)
    (fun s u c ↦ Commute.map (Subtype.ext (hθY s _ _).eq) π)
    (fun s s' hs u v ↦ Commute.map (Subtype.ext (hXY s s' hs _ _).eq) π) ?_ ?_ ?_ ?_
  · refine le_of_eq ?_ |> mono_boundL key
    rw [Fintype.prod_sum_type]
    congr 1
    · rw [Finset.prod_congr rfl fun s _ ↦ show Nat.card (BB (.inl s)) = p ^ k from
        card_solSet hk (he0 _), Finset.prod_const, Finset.card_univ]
    · rw [Finset.prod_congr rfl fun s _ ↦ show Nat.card (BB (.inr s)) = p ^ (k * 2) from
        card_solSet hk2 one_ne_zero, Finset.prod_const, Finset.card_univ]
  · intro s u v
    change π _ * π _ = π _ * π _ * π _
    rw [← π.map_mul, ← π.map_mul, ← π.map_mul]
    congr 1
    apply Subtype.ext
    rw [coe_mul, coe_mul, coe_mul, mul_assoc]
    exact hrelK s u v
  · intro s v v' u
    apply Subtype.ext
    change b s (v - v') u = b s v u - b s v' u
    rcases s with s | s
    · change N _ * (u * (v - v')) = N _ * (u * v) - N _ * (u * v'); ring
    · have h1 : ((v : K) - v') ^ p ^ k = (v : K) ^ p ^ k - (v' : K) ^ p ^ k := sub_pow_char_pow _ _ _
      change N _ * (u * (v - v')) + N _ * (_ * (e (β₂ s) * ((v : K) - v') ^ p ^ k)) =
        N _ * (u * v) + N _ * (_ * (e (β₂ s) * (v : K) ^ p ^ k)) -
        (N _ * (u * v') + N _ * (_ * (e (β₂ s) * (v' : K) ^ p ^ k)))
      rw [h1]; ring
  · intro s v hv c
    obtain ⟨u, hu, hu0⟩ := hnz s v v.2 fun h ↦ hv (Subtype.ext h)
    have hr := div_pow_eq c.2 (hbC s v u v.2 hu) hu0
    refine ⟨⟨c / b s v u * u, hAscal s u _ hr hu⟩, Subtype.ext ?_⟩
    change b s v (c / b s v u * u) = c
    rw [hscal s v u _ hr, div_mul_cancel₀ _ hu0]
  · intro hz
    obtain ⟨c, hc, hc0⟩ := exists_ne_zero_mem_solSet (K := K) (p := p) hk (he0 θ)
    obtain ⟨v, hv, hv0⟩ := exists_ne_zero_mem_solSet (K := K) (p := p) hk
      (he0 ((t.simplyConnectedRootDatum ht).reflectionPerm θ θ))
    have h0 : (π.comp z') (.ofAdd ⟨c, hc⟩) = 1 := by rw [hz, MonoidHom.one_apply]
    rw [MonoidHom.comp_apply] at h0
    have h1 := mem_center_iff.1 (hπ (MonoidHom.mem_ker.2 h0))
      ⟨x ((t.simplyConnectedRootDatum ht).reflectionPerm θ θ) (.ofAdd v), by
        have h2 := he ((t.simplyConnectedRootDatum ht).reflectionPerm θ θ) v
        rw [hθ', mem_solSet.1 hv] at h2
        exact h2⟩
    exact hc0 (eq_zero_of_commute_opposite D K θ hv0 (congrArg Subtype.val h1).symm)

end

open DynkinType

variable {t : DynkinType} {ht : t.Valid}

/-- From the points of a Chevalley datum to the twisted group of the list. -/
theorem orbit_of_twisted {S₁ S₂ : Type} {θ : Fin t.numRoots}
    {α₁ β₁ : S₁ → Fin t.numRoots} {α₂ α₂' β₂ β₂' : S₂ → Fin t.numRoots}
    {f : (Fin t.rank → ℤ) →+ ℤ} [Fintype S₁] [Fintype S₂] [DecidableEq S₁] [DecidableEq S₂]
    [(t.rationalRootSystem ht).IsNotG2]
    (h : HighRoot t ht (S₁ ⊕ (S₂ ⊕ S₂)) θ (Sum.elim α₁ (Sum.elim α₂ α₂'))
      (Sum.elim β₁ (Sum.elim β₂ β₂')) f)
    (hcst : ∀ (K : Type) [Field K] (s : S₁ ⊕ (S₂ ⊕ S₂)), ((t.structureConstant ht
      (Sum.elim α₁ (Sum.elim α₂ α₂') s) (Sum.elim β₁ (Sum.elim β₂ β₂') s) : ℤ) : K) ≠ 0)
    (hq : Ext_Quasisimple) (d : ValidLieTypeIndex) (hd : d.val ≠ .tits) (D : t.ChevalleyDatum ht)
    (e : D.points d.Closure ≃* d.AmbientGroup)
    {σ : Equiv.Perm (Fin t.rank)} (hσ : σ ∈ t.diagramSymmetry)
    (hpos : ∀ i (u : d.Closure), d.steinberg (e (D.rootSubgroupPoints (t.simpleIndex ht i) _
      (.ofAdd u))) = e (D.rootSubgroupPoints (t.simpleIndex ht (σ i)) _
        (.ofAdd (u ^ d.characteristic ^ d.fieldExponent))))
    (hneg : ∀ i (u : d.Closure), d.steinberg (e (D.rootSubgroupPoints
        ((t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht i) (t.simpleIndex ht i)) _
        (.ofAdd u))) = e (D.rootSubgroupPoints ((t.simplyConnectedRootDatum ht).reflectionPerm
        (t.simpleIndex ht (σ i)) (t.simpleIndex ht (σ i))) _
        (.ofAdd (u ^ d.characteristic ^ d.fieldExponent))))
    (h2 : ∀ g, d.steinberg (d.steinberg (e g)) =
      e (D.frobenius d.characteristic (d.fieldExponent * 2) d.Closure g))
    (hθ : diagramRootPerm ht hσ θ = θ)
    (hα₁ : ∀ s, diagramRootPerm ht hσ (α₁ s) = α₁ s)
    (hβ₁ : ∀ s, diagramRootPerm ht hσ (β₁ s) = β₁ s)
    (hα₂ : ∀ s, diagramRootPerm ht hσ (α₂ s) = α₂' s)
    (hα₂' : ∀ s, diagramRootPerm ht hσ (α₂' s) = α₂ s)
    (hβ₂ : ∀ s, diagramRootPerm ht hσ (β₂ s) = β₂' s)
    (hβ₂' : ∀ s, diagramRootPerm ht hσ (β₂' s) = β₂ s) :
    OrbitBoundL ℓ d.Group d.val.characteristic
      (d.val.fieldOrder ^ (Fintype.card S₁ + 2 * Fintype.card S₂)) := by
  haveI : Fact d.characteristic.Prime := ⟨d.val.characteristic_prime⟩
  let Φ : D.points d.Closure →* D.points d.Closure :=
    (e.symm : d.AmbientGroup →* D.points d.Closure).comp
      (d.steinberg.comp (e : D.points d.Closure →* d.AmbientGroup))
  have hΦ : ∀ g, e (Φ g) = d.steinberg (e g) := fun g ↦ e.apply_symm_apply _
  have hcomp : (e : D.points d.Closure →* d.AmbientGroup).comp Φ =
      d.steinberg.comp (e : D.points d.Closure →* d.AmbientGroup) := MonoidHom.ext hΦ
  let i := fixedSubgroupCongr e hcomp
  haveI : Finite (fixedSubgroup Φ) := Finite.of_equiv d.FixedPoints i.symm.toEquiv
  have hperf : commutator (fixedSubgroup Φ) = ⊤ := by
    have h1 := (hq d hd).1
    have h2 := map_commutator_eq i.symm.toMonoidHom
    rw [h1, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top.2 i.symm.surjective] at h2
    rw [commutator_def]
    exact h2.symm
  have hroot := graph_root D (iterateFrobenius d.Closure d.characteristic d.fieldExponent) hσ Φ
    (fun j u ↦ e.injective (by rw [hΦ, hpos, iterateFrobenius_def]))
    (fun j u ↦ e.injective (by rw [hΦ, hneg, iterateFrobenius_def]))
  have hθ' : diagramRootPerm ht hσ ((t.simplyConnectedRootDatum ht).reflectionPerm θ θ) =
      (t.simplyConnectedRootDatum ht).reflectionPerm θ θ := by
    have h3 := (t.diagramAut ht hσ).toHom.indexEquiv_reflectionPerm θ θ
    simp only [diagramAut_indexEquiv, hθ] at h3
    exact h3
  have h1 := twisted_orbitBound (ℓ := ℓ) (K := d.Closure) D (p := d.characteristic)
    (k := d.fieldExponent) d.fieldExponent_pos.ne' Φ hperf (diagramRootPerm ht hσ)
    (fun γ ↦ by
      obtain ⟨ε, hε⟩ := hroot γ
      refine ⟨((ε : ℤ) : d.Closure), ?_, fun u ↦ ?_⟩
      · rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
      · rw [hε, iterateFrobenius_def])
    (fun γ u ↦ e.injective (by rw [hΦ, hΦ, h2, D.frobenius_rootSubgroupPoints]))
    h (hcst d.Closure) hθ hθ' hα₁ hβ₁ hα₂ hα₂' hβ₂ hβ₂'
  haveI := d.finite
  rw [pow_mul, ← pow_mul (d.characteristic ^ d.fieldExponent) 2, ← pow_add,
    ← d.fieldOrder_eq_characteristic_pow] at h1
  exact lS_O_mono ℓ _ _ (FixedPointCandidate.congr e hcomp).toMonoidHom
    _ _ (FixedPointCandidate.congr e hcomp).injective h1

end Kourovka.Blueprint.TF
