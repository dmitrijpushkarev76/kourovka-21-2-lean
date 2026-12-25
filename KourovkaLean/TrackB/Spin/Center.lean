import KourovkaLean.TrackB.Spin.Fock
import TauCeti.GroupTheory.DerivedCentralQuotient

/-!
# Commutators of root elements, and the action of the centre of the derived group
-/

namespace Kourovka.Spin

open Matrix
open scoped commutatorElement

/-- The commutator of the root elements `1 + x y`, `1 + p r`. -/
theorem comm_elt {A : Type*} [CommRing A] {R : Type*} [Ring R] [Algebra A R] {x y p r : R} {s : A}
    (hx : x * x = 0) (hy : y * y = 0) (hxy : x * y + y * x = 0) (hxp : x * p + p * x = 0)
    (hyp : y * p + p * y = 1) (hxr : x * r + r * x = 0) (hyr : y * r + r * y = 0)
    (hp : p * p = 0) (hpr : p * r + r * p = 0) (hr : r * r = s • 1) :
    (1 + x * y) * (1 + p * r) * (1 - x * y) * (1 - p * r) = 1 + (x * r + s • (x * p)) := by
  have hX := prod_sq hx hxy
  have hXi : (1 - x * y) * (1 + x * y) = 1 := by
    rw [mul_add, mul_one, sub_mul, one_mul, hX]; abel
  have e1 : (1 + x * y) * p * (1 - x * y) = p + x := by
    have := conj_vector (A := A) (s := 0) (b := 0) (c := 1) (v := p) 1 hx hxy (by rw [hy, zero_smul])
      (by rw [hxp, zero_smul]) (by rw [hyp, one_smul])
    simpa using this
  have e2 : (1 + x * y) * r * (1 - x * y) = r := by
    have := conj_vector (A := A) (s := 0) (b := 0) (c := 0) (v := r) 1 hx hxy (by rw [hy, zero_smul])
      (by rw [hxr, zero_smul]) (by rw [hyr, zero_smul])
    simpa using this
  have e3 : (1 + x * y) * (p * r) * (1 - x * y) = (p + x) * r := by
    have e0 : p * r = p * ((1 - x * y) * (1 + x * y)) * r := by rw [hXi, mul_one]
    calc _ = ((1 + x * y) * p * (1 - x * y)) * ((1 + x * y) * r * (1 - x * y)) := by
          rw [e0]; simp only [mul_assoc]
      _ = _ := by rw [e1, e2]
  have e4 : (1 + x * y) * (1 - x * y) = 1 := by
    rw [mul_sub, mul_one, add_mul, one_mul, hX]; abel
  have hY := prod_sq hp hpr
  have hrp : r * p = -(p * r) := eq_neg_of_add_eq_zero_right hpr
  have e5 : x * r * (p * r) = -(s • (x * p)) := by
    calc x * r * (p * r) = x * (r * p) * r := by noncomm_ring
      _ = -(x * p * (r * r)) := by rw [hrp]; noncomm_ring
      _ = _ := by rw [hr, mul_smul_comm, mul_one]
  calc (1 + x * y) * (1 + p * r) * (1 - x * y) * (1 - p * r)
      = ((1 + x * y) * (1 - x * y) + (1 + x * y) * (p * r) * (1 - x * y)) * (1 - p * r) := by
        noncomm_ring
    _ = (1 + (p + x) * r) * (1 - p * r) := by rw [e4, e3]
    _ = 1 + x * r - p * r * (p * r) - x * r * (p * r) := by noncomm_ring
    _ = _ := by rw [hY, e5]; abel

variable {K : Type*} [Field K] {N m : ℕ} {G : Type*} [Group G] (ι : G →* GL (Fin m) K)

/-- `1 + X` is in the group. -/
def InG (X : Matrix (Fin m) (Fin m) K) : Prop := ∃ g : G, (ι g).val = 1 + X

/-- `1 + X` is in the derived group. -/
def InC (X : Matrix (Fin m) (Fin m) K) : Prop := ∃ g ∈ commutator G, (ι g).val = 1 + X

variable {ι}

theorem InG.comm {X Y Z : Matrix (Fin m) (Fin m) K} (hX : InG ι X) (hY : InG ι Y) (hX2 : X * X = 0)
    (hY2 : Y * Y = 0) (h : (1 + X) * (1 + Y) * (1 - X) * (1 - Y) = 1 + Z) : InC ι Z := by
  obtain ⟨g, hg⟩ := hX
  obtain ⟨k, hk⟩ := hY
  refine ⟨⁅g, k⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top k), ?_⟩
  rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv, Units.val_mul, Units.val_mul,
    Units.val_mul, inv_val_of_sq hX2 hg, inv_val_of_sq hY2 hk, hg, hk, h]

theorem InC.inG {X : Matrix (Fin m) (Fin m) K} (h : InC ι X) : InG ι X := by
  obtain ⟨g, -, hg⟩ := h; exact ⟨g, hg⟩

/-- An element that centralizes the derived group commutes with its root elements. -/
theorem InC.fix {X : Matrix (Fin m) (Fin m) K} (h : InC ι X) {z : G}
    (hz : ∀ g ∈ commutator G, z * g = g * z) : cj (ι z) X = X := by
  obtain ⟨g, hg, hgX⟩ := h
  have h1 := congrArg (fun a ↦ (ι a).val) (hz g hg)
  simp only [map_mul, Units.val_mul, hgX, mul_add, add_mul, mul_one, one_mul, add_right_inj] at h1
  rw [cj, h1, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]

variable [CharP K 2] {w : Fin N ⊕ Fin N → Matrix (Fin m) (Fin m) K}

theorem Fock.rel' (hw : Fock w) {k l : Fin N ⊕ Fin N} (h : l ≠ k.swap) : w k * w l + w l * w k = 0 := by
  rw [hw.rel, if_neg h]

/-- `c_i a_j ∈ G`, `c_j a_k ∈ G` give `c_i a_k ∈ G'`. -/
theorem comm_E (hw : Fock w) {i j k : Fin N} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (h1 : InG ι (w (.inl i) * w (.inr j))) (h2 : InG ι (w (.inl j) * w (.inr k))) :
    InC ι (w (.inl i) * w (.inr k)) := by
  refine h1.comm h2 (prod_sq (hw.sq _) (hw.rel' (by simpa using hij.symm)))
    (prod_sq (hw.sq _) (hw.rel' (by simpa using hjk.symm))) ?_
  have := comm_elt (A := K) (s := 0) (hw.sq (.inl i)) (hw.sq (.inr j))
    (hw.rel' (by simpa using hij.symm)) (p := w (.inl j)) (r := w (.inr k)) (hw.rel' (by simp))
    (by rw [hw.rel]; simp) (hw.rel' (by simpa using hik.symm)) (hw.rel' (by simp)) (hw.sq _)
    (hw.rel' (by simpa using hjk.symm)) (by rw [hw.sq, zero_smul])
  simpa using this

/-- From the simple root elements of the part `A_{M-1}` to all its root elements. -/
theorem chain (hw : Fock w) (M : ℕ) (hM : M ≤ N)
    (h1 : ∀ i (hi : i + 1 < M),
      InG ι (w (.inl ⟨i, by omega⟩) * w (.inr ⟨i + 1, by omega⟩)))
    (h2 : ∀ i (hi : i + 1 < M),
      InG ι (w (.inl ⟨i + 1, by omega⟩) * w (.inr ⟨i, by omega⟩))) (i j : Fin N) (hi : (i : ℕ) < M)
    (hj : (j : ℕ) < M) (hij : i ≠ j) : InG ι (w (.inl i) * w (.inr j)) := by
  have key : ∀ d i (hi : i + d + 1 < M),
      InG ι (w (.inl ⟨i, by omega⟩) * w (.inr ⟨i + d + 1, by omega⟩)) ∧
        InG ι (w (.inl ⟨i + d + 1, by omega⟩) * w (.inr ⟨i, by omega⟩)) := by
    intro d
    induction d with
    | zero => exact fun i hi ↦ ⟨h1 i hi, h2 i hi⟩
    | succ d ih =>
      intro i hi
      obtain ⟨a1, a2⟩ := ih i (by omega)
      have b1 := h1 (i + d + 1) (by omega)
      have b2 := h2 (i + d + 1) (by omega)
      constructor
      · exact (comm_E hw (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]; omega) a1 b1).inG
      · exact (comm_E hw (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]; omega)
          (by simp [Fin.ext_iff]; omega) b2 a2).inG
  have hne : (i : ℕ) ≠ j := fun h ↦ hij (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · obtain ⟨d, hd⟩ : ∃ d, (j : ℕ) = i + d + 1 := ⟨j - i - 1, by omega⟩
    have := (key d i (by omega)).1
    have e : (⟨i + d + 1, by omega⟩ : Fin N) = j := Fin.ext hd.symm
    rwa [e] at this
  · obtain ⟨d, hd⟩ : ∃ d, (i : ℕ) = j + d + 1 := ⟨i - j - 1, by omega⟩
    have := (key d j (by omega)).2
    have e : (⟨j + d + 1, by omega⟩ : Fin N) = i := Fin.ext hd.symm
    rwa [e] at this

/-- The indices below `M`. -/
def below (N M : ℕ) : Finset (Fin N) := Finset.univ.filter fun i ↦ (i : ℕ) < M

theorem mem_below {M : ℕ} {i : Fin N} : i ∈ below N M ↔ (i : ℕ) < M := by simp [below]

theorem card_below {M : ℕ} (h : M ≤ N) : (below N M).card = M := by
  have : below N M = (Finset.univ : Finset (Fin M)).map (Fin.castLEEmb h) := by
    ext i
    simp only [mem_below, Finset.mem_map, Finset.mem_univ, true_and, Fin.castLEEmb_apply]
    exact ⟨fun hi ↦ ⟨⟨i, hi⟩, rfl⟩, by rintro ⟨a, rfl⟩; exact a.2⟩
  rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- The centre of the derived group acts as a scalar on the `c_i`, `i < M`. -/
theorem center_scalar (hw : Fock w) (e : Fin m) (M : ℕ) (hM : M ≤ N) (hM3 : 3 ≤ M)
    (hE : ∀ i j : Fin N, (i : ℕ) < M → (j : ℕ) < M → i ≠ j → InG ι (w (.inl i) * w (.inr j)))
    {z : G} (hzU : Keeps2 w (ι z)) (hz : ∀ g ∈ commutator G, z * g = g * z) :
    ∃ s t : K, s * t = 1 ∧ (∀ i : Fin N, (i : ℕ) < M → cj (ι z) (w (.inl i)) = s • w (.inl i)) ∧
      ∀ i : Fin N, (i : ℕ) < M → cj (ι z) (w (.inr i)) = t • w (.inr i) := by
  obtain ⟨s, t, h1, h2, h3⟩ := scalar_on hw e hzU (below N M) (by rw [card_below hM]; exact hM3)
    (fun i hi j hj hij ↦ by
      rw [mem_below] at hi hj
      obtain ⟨k, hk, hki, hkj⟩ : ∃ k : Fin N, (k : ℕ) < M ∧ k ≠ i ∧ k ≠ j := by
        by_contra hcon
        push_neg at hcon
        have : below N M ⊆ {i, j} := fun k hk ↦ by
          by_cases h : k = i
          · simp [h]
          · simp [hcon k (mem_below.1 hk) h]
        have := (Finset.card_le_card this).trans Finset.card_le_two
        rw [card_below hM] at this
        omega
      exact (comm_E hw hki.symm hkj hij (hE i k hi hk hki.symm) (hE k j hk hj hkj)).fix hz)
  exact ⟨s, t, h1, fun i hi ↦ h2 i (mem_below.2 hi), fun i hi ↦ h3 i (mem_below.2 hi)⟩

theorem one_of_sq_one {s : K} (h : s * s = 1) : s = 1 := by
  have : (s + 1) * (s + 1) = 0 := by
    calc (s + 1) * (s + 1) = s * s + 1 + (s + s) := by ring
      _ = 0 := by rw [h, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero]
  have h2 := mul_self_eq_zero.1 this
  rw [← CharTwo.neg_eq (1 : K)]
  exact eq_neg_of_add_eq_zero_left h2

/-- `{a_i, c_i Y} = Y` when `Y` anticommutes with `a_i`. -/
theorem peel (hw : Fock w) (i : Fin N) {Y : Matrix (Fin m) (Fin m) K}
    (hY : w (.inr i) * Y + Y * w (.inr i) = 0) :
    w (.inr i) * (w (.inl i) * Y) + w (.inl i) * Y * w (.inr i) = Y := by
  have h1 := hw.rel (.inr i) (.inl i)
  rw [if_pos (by simp)] at h1
  calc _ = (w (.inr i) * w (.inl i) + w (.inl i) * w (.inr i)) * Y +
        w (.inl i) * (w (.inr i) * Y + Y * w (.inr i))
          - (w (.inl i) * w (.inr i) * Y + w (.inl i) * w (.inr i) * Y) := by noncomm_ring
    _ = Y := by rw [h1, hY, two_mat]; simp

/-- Type `B`: the centre of the derived group acts trivially on the vectors. -/
theorem center_B (hw : Fock w) (e : Fin m) (hN : 3 ≤ N)
    (hE : ∀ i j : Fin N, i ≠ j → InG ι (w (.inl i) * w (.inr j)))
    (hl : InG ι (w (.inl ⟨N - 1, by omega⟩)))
    {z : G} (hzU : Keeps2 w (ι z)) (hz : ∀ g ∈ commutator G, z * g = g * z) :
    ∀ k, cj (ι z) (w k) = w k := by
  obtain ⟨s, t, h1, h2, h3⟩ := center_scalar hw e N le_rfl hN (fun i j _ _ ↦ hE i j) hzU hz
  set o : Fin N := ⟨N - 1, by omega⟩ with ho
  let i : Fin N := ⟨0, by omega⟩
  have hio : i ≠ o := by simp [i, o, Fin.ext_iff]; omega
  have hr1 : ∀ X : Matrix (Fin m) (Fin m) K, X * 1 + 1 * X = 0 := fun X ↦ by
    rw [mul_one, one_mul, two_mat]
  have hc : InC ι (w (.inl i) + w (.inl i) * w (.inl o)) := by
    refine (hE i o hio).comm hl (prod_sq (hw.sq _) (hw.rel' (by simpa using hio.symm))) (hw.sq _) ?_
    have := comm_elt (A := K) (s := 1) (hw.sq (.inl i)) (hw.sq (.inr o))
      (hw.rel' (by simpa using hio.symm)) (p := w (.inl o)) (r := 1) (hw.rel' (by simp))
      (by rw [hw.rel]; simp) (hr1 _) (hr1 _) (hw.sq _) (hr1 _) (by simp)
    simpa using this
  have h4 := hc.fix hz
  rw [← cjL_apply, map_add, cjL_apply, cjL_apply, cj_mul_mul, h2 i i.2, h2 o o.2] at h4
  have h5 : s • (1 : Matrix (Fin m) (Fin m) K) + (s * s) • w (.inl o) = 1 + w (.inl o) := by
    have p1 := peel hw i (Y := s • (1 : Matrix (Fin m) (Fin m) K) + (s * s) • w (.inl o)) (by
      have := hw.rel' (k := .inr i) (l := .inl o) (by simpa using hio.symm)
      calc _ = (s • w (.inr i) + s • w (.inr i)) +
            (s * s) • (w (.inr i) * w (.inl o) + w (.inl o) * w (.inr i)) := by
              simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, smul_add]
              abel
        _ = 0 := by rw [two_mat, this]; simp)
    have p2 := peel hw i (Y := 1 + w (.inl o)) (by
      have := hw.rel' (k := .inr i) (l := .inl o) (by simpa using hio.symm)
      calc _ = (w (.inr i) + w (.inr i)) +
            (w (.inr i) * w (.inl o) + w (.inl o) * w (.inr i)) := by
              simp only [mul_add, add_mul, mul_one, one_mul]; abel
        _ = 0 := by rw [two_mat, this]; simp)
    rw [← p1, ← p2]
    have : w (.inl i) * (s • (1 : Matrix (Fin m) (Fin m) K) + (s * s) • w (.inl o)) =
        w (.inl i) * (1 + w (.inl o)) := by
      rw [mul_add, mul_add, mul_one, ← h4]
      simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_one]
    rw [this]
  have h6 := congrArg (co w e (.inl o)) h5
  simp [co_w hw, co_one] at h6
  have hs := one_of_sq_one h6
  subst hs
  rw [one_mul] at h1
  subst h1
  rintro (k | k)
  · rw [h2 k k.2, one_smul]
  · rw [h3 k k.2, one_smul]

/-- Type `D`: the centre of the derived group acts trivially on the vectors. -/
theorem center_D (hw : Fock w) (e : Fin m) (hN : 3 ≤ N)
    (hE : ∀ i j : Fin N, i ≠ j → InG ι (w (.inl i) * w (.inr j)))
    (hl : InG ι (w (.inl ⟨N - 2, by omega⟩) * w (.inl ⟨N - 1, by omega⟩)))
    {z : G} (hzU : Keeps2 w (ι z)) (hz : ∀ g ∈ commutator G, z * g = g * z) :
    ∀ k, cj (ι z) (w k) = w k := by
  obtain ⟨s, t, h1, h2, h3⟩ := center_scalar hw e N le_rfl hN (fun i j _ _ ↦ hE i j) hzU hz
  set o : Fin N := ⟨N - 1, by omega⟩ with ho
  set j : Fin N := ⟨N - 2, by omega⟩ with hj
  let i : Fin N := ⟨0, by omega⟩
  have hio : i ≠ o := by simp [i, o, Fin.ext_iff]; omega
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]; omega
  have hjo : j ≠ o := by simp [o, j, Fin.ext_iff]; omega
  have hc : InC ι (w (.inl i) * w (.inl o)) := by
    refine (hE i j hij).comm hl (prod_sq (hw.sq _) (hw.rel' (by simpa using hij.symm)))
      (prod_sq (hw.sq _) (hw.rel' (by simp))) ?_
    have := comm_elt (A := K) (s := 0) (hw.sq (.inl i)) (hw.sq (.inr j))
      (hw.rel' (by simpa using hij.symm)) (p := w (.inl j)) (r := w (.inl o)) (hw.rel' (by simp))
      (by rw [hw.rel]; simp) (hw.rel' (by simp)) (hw.rel' (by simpa using hjo.symm)) (hw.sq _)
      (hw.rel' (by simp)) (by rw [hw.sq, zero_smul])
    simpa using this
  have h4 := hc.fix hz
  rw [cj_mul_mul, h2 i i.2, h2 o o.2, smul_mul_assoc, mul_smul_comm, smul_smul] at h4
  have hr := hw.rel' (k := .inr i) (l := .inl o) (by simpa using hio.symm)
  have p1 := peel hw i hr
  have h5 : (s * s) • w (.inl o) = w (.inl o) := by
    calc (s * s) • w (.inl o) = (s * s) • (w (.inr i) * (w (.inl i) * w (.inl o)) +
          w (.inl i) * w (.inl o) * w (.inr i)) := by rw [p1]
      _ = w (.inr i) * ((s * s) • (w (.inl i) * w (.inl o))) +
          (s * s) • (w (.inl i) * w (.inl o)) * w (.inr i) := by
            rw [smul_add, mul_smul_comm, smul_mul_assoc]
      _ = _ := by rw [h4, p1]
  have h6 := congrArg (co w e (.inl o)) h5
  simp [co_w hw] at h6
  have hs := one_of_sq_one h6
  subst hs
  rw [one_mul] at h1
  subst h1
  rintro (k | k)
  · rw [h2 k k.2, one_smul]
  · rw [h3 k k.2, one_smul]

/-- Type `²D`: the centre of the derived group acts trivially on the vectors. -/
theorem center_twistedD (hw : Fock w) (e : Fin m) (hN : 4 ≤ N)
    (hE : ∀ i j : Fin N, (i : ℕ) < N - 1 → (j : ℕ) < N - 1 → i ≠ j → InG ι (w (.inl i) * w (.inr j)))
    {u v : K} (huv : u ≠ v)
    (hl1 : InG ι (w (.inl ⟨N - 2, by omega⟩) *
      (w (.inr ⟨N - 1, by omega⟩) + w (.inl ⟨N - 1, by omega⟩))))
    (hl2 : InG ι (w (.inl ⟨N - 2, by omega⟩) *
      (u • w (.inr ⟨N - 1, by omega⟩) + v • w (.inl ⟨N - 1, by omega⟩))))
    {z : G} (hzU : Keeps2 w (ι z)) (hz : ∀ g ∈ commutator G, z * g = g * z) :
    ∀ k, cj (ι z) (w k) = w k := by
  obtain ⟨s, t, h1, h2, h3⟩ := center_scalar hw e (N - 1) (by omega) (by omega) hE hzU hz
  set o : Fin N := ⟨N - 1, by omega⟩ with ho
  set j : Fin N := ⟨N - 2, by omega⟩ with hj
  let i : Fin N := ⟨0, by omega⟩
  have hio : i ≠ o := by simp [i, o, Fin.ext_iff]; omega
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]; omega
  have hjo : j ≠ o := by simp [o, j, Fin.ext_iff]; omega
  have hiM : (i : ℕ) < N - 1 := by simp [i]; omega
  have hjM : (j : ℕ) < N - 1 := by simp [j]; omega
  have ht0 : t ≠ 0 := by rintro rfl; simp at h1
  -- the general vector in the last plane
  let W : K → K → Matrix (Fin m) (Fin m) K := fun a b ↦ a • w (.inr o) + b • w (.inl o)
  have hW : ∀ a b k, k ≠ .inl o → k ≠ .inr o → w k * W a b + W a b * w k = 0 := by
    intro a b k hk1 hk2
    have q1 := hw.rel' (k := k) (l := .inr o) (by rintro h; apply hk1; rw [← Sum.swap_swap k, ← h]; rfl)
    have q2 := hw.rel' (k := k) (l := .inl o) (by rintro h; apply hk2; rw [← Sum.swap_swap k, ← h]; rfl)
    calc _ = a • (w k * w (.inr o) + w (.inr o) * w k) + b • (w k * w (.inl o) + w (.inl o) * w k) := by
          simp only [W, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add]; abel
      _ = 0 := by rw [q1, q2]; simp
  have hW2 : ∀ a b, W a b * W a b = (a * b) • 1 := by
    intro a b
    have q1 := hw.rel (.inr o) (.inl o)
    rw [if_pos (by simp)] at q1
    calc _ = (a * a) • (w (.inr o) * w (.inr o)) + (b * b) • (w (.inl o) * w (.inl o)) +
          (a * b) • (w (.inr o) * w (.inl o) + w (.inl o) * w (.inr o)) := by
            simp only [W, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add, smul_smul]
            rw [mul_comm b a]; abel
      _ = _ := by rw [hw.sq, hw.sq, q1]; simp
  have hWm : ∀ a b, W a b ∈ vsp w := fun a b ↦
    Submodule.add_mem _ (Submodule.smul_mem _ _ (w_mem _)) (Submodule.smul_mem _ _ (w_mem _))
  have main : ∀ a b, InG ι (w (.inl j) * W a b) →
      s • cj (ι z) (W a b) + (a * b * (s * s)) • w (.inl j) = W a b + (a * b) • w (.inl j) := by
    intro a b hab
    have hc : InC ι (w (.inl i) * W a b + (a * b) • (w (.inl i) * w (.inl j))) := by
      refine (hE i j hiM hjM hij).comm hab
        (prod_sq (hw.sq _) (hw.rel' (by simpa using hij.symm)))
        (prod_sq (hw.sq _) (hW a b _ (by simpa using hjo) (by simp))) ?_
      exact comm_elt (A := K) (s := a * b) (hw.sq (.inl i)) (hw.sq (.inr j))
        (hw.rel' (by simpa using hij.symm)) (p := w (.inl j)) (r := W a b) (hw.rel' (by simp))
        (by rw [hw.rel]; simp) (hW a b _ (by simpa using hio) (by simp))
        (hW a b _ (by simp) (by simpa using hjo)) (hw.sq _)
        (hW a b _ (by simpa using hjo) (by simp)) (hW2 a b)
    have h4 := hc.fix hz
    rw [← cjL_apply, map_add, map_smul, cjL_apply, cjL_apply, cj_mul_mul, cj_mul_mul, h2 i hiM,
      h2 j hjM] at h4
    -- `a_i` anticommutes with the image of `W`
    have hr1 : w (.inr i) * cj (ι z) (W a b) + cj (ι z) (W a b) * w (.inr i) = 0 := by
      have q := congrArg (cj (ι z)) (hW a b (.inr i) (by simp) (by simpa using hio))
      rw [← cjL_apply, map_add, cjL_apply, cjL_apply, cj_mul_mul, cj_mul_mul, h3 i hiM,
        smul_mul_assoc, mul_smul_comm, ← smul_add] at q
      have q0 : cj (ι z) (0 : Matrix (Fin m) (Fin m) K) = 0 := by simp [cj]
      rw [q0] at q
      exact (smul_eq_zero.1 q).resolve_left ht0
    have hr2 := hw.rel' (k := .inr i) (l := .inl j) (by simpa using hij.symm)
    have p1 := peel hw i (Y := s • cj (ι z) (W a b) + (a * b * (s * s)) • w (.inl j)) (by
      calc _ = s • (w (.inr i) * cj (ι z) (W a b) + cj (ι z) (W a b) * w (.inr i)) +
            (a * b * (s * s)) • (w (.inr i) * w (.inl j) + w (.inl j) * w (.inr i)) := by
              simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add]; abel
        _ = 0 := by rw [hr1, hr2]; simp)
    have p2 := peel hw i (Y := W a b + (a * b) • w (.inl j)) (by
      calc _ = (w (.inr i) * W a b + W a b * w (.inr i)) +
            (a * b) • (w (.inr i) * w (.inl j) + w (.inl j) * w (.inr i)) := by
              simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add]; abel
        _ = 0 := by rw [hW a b _ (by simp) (by simpa using hio), hr2]; simp)
    rw [← p1, ← p2]
    have : w (.inl i) * (s • cj (ι z) (W a b) + (a * b * (s * s)) • w (.inl j)) =
        w (.inl i) * (W a b + (a * b) • w (.inl j)) := by
      rw [mul_add, mul_add, mul_smul_comm (a * b), ← h4]
      simp only [mul_smul_comm, smul_mul_assoc, smul_smul]
    rw [this]
  have hl1' : InG ι (w (.inl j) * W 1 1) := by simpa [W] using hl1
  have m1 := main 1 1 hl1'
  -- the coefficient of `c_j`
  have hs : s = 1 := by
    have q : co w e (.inl j) (cj (ι z) (W 1 1)) = 0 := by
      have q := congrArg (cj (ι z)) (hW 1 1 (.inr j) (by simp) (by simpa using hjo))
      rw [← cjL_apply, map_add, cjL_apply, cjL_apply, cj_mul_mul, cj_mul_mul, h3 j hjM,
        smul_mul_assoc, mul_smul_comm, ← smul_add] at q
      have q0 : cj (ι z) (0 : Matrix (Fin m) (Fin m) K) = 0 := by simp [cj]
      rw [q0] at q
      have := (smul_eq_zero.1 q).resolve_left ht0
      rw [co_apply, Sum.swap_inl, this]; rfl
    have q2 : co w e (.inl j) (W 1 1) = 0 := by
      rw [co_apply, Sum.swap_inl, hW 1 1 (.inr j) (by simp) (by simpa using hjo)]; rfl
    have h6 := congrArg (co w e (.inl j)) m1
    rw [map_add, map_add, map_smul, map_smul, map_smul, q, q2, co_w hw] at h6
    simp at h6
    exact one_of_sq_one h6
  subst hs
  rw [one_mul] at h1
  subst h1
  simp only [one_smul, mul_one, add_left_inj] at m1
  have m2 := main u v hl2
  simp only [one_smul, mul_one, add_left_inj] at m2
  have hd : u + v ≠ 0 := by
    intro h; apply huv
    rw [← CharTwo.neg_eq v]; exact eq_neg_of_add_eq_zero_left h
  have hwo : ∀ k ∈ ({.inl o, .inr o} : Finset (Fin N ⊕ Fin N)), cj (ι z) (w k) = w k := by
    have e1 : (u + v) • w (.inr o) = W u v + v • W 1 1 := by
      calc (u + v) • w (.inr o) = u • w (.inr o) + v • w (.inr o) + (v • w (.inl o) + v • w (.inl o)) := by
            rw [two_mat, add_zero, add_smul]
        _ = _ := by simp only [W, one_smul, smul_add]; abel
    have e2 : (u + v) • w (.inl o) = W u v + u • W 1 1 := by
      calc (u + v) • w (.inl o) = u • w (.inl o) + v • w (.inl o) + (u • w (.inr o) + u • w (.inr o)) := by
            rw [two_mat, add_zero, add_smul]
        _ = _ := by simp only [W, one_smul, smul_add]; abel
    have f1 : cj (ι z) ((u + v) • w (.inr o)) = (u + v) • w (.inr o) := by
      rw [e1, ← cjL_apply, map_add, map_smul, cjL_apply, cjL_apply, m1, m2]
    have f2 : cj (ι z) ((u + v) • w (.inl o)) = (u + v) • w (.inl o) := by
      rw [e2, ← cjL_apply, map_add, map_smul, cjL_apply, cjL_apply, m1, m2]
    rw [← cjL_apply, map_smul, cjL_apply] at f1 f2
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact smul_right_injective _ hd f2
    · exact smul_right_injective _ hd f1
  rintro (k | k)
  · by_cases hk : (k : ℕ) < N - 1
    · rw [h2 k hk, one_smul]
    · have : k = o := Fin.ext (by have := k.2; simp [o]; omega)
      rw [this]; exact hwo _ (by simp)
  · by_cases hk : (k : ℕ) < N - 1
    · rw [h3 k hk, one_smul]
    · have : k = o := Fin.ext (by have := k.2; simp [o]; omega)
      rw [this]; exact hwo _ (by simp)

/-- The embedding of the derived central quotient. -/
theorem exists_embedding {G S : Type*} [Group G] [Group S] (Φ : G →* S)
    (h1 : ∀ g, Φ g = 1 → ∀ h, g * h = h * g)
    (h2 : ∀ g ∈ commutator G, (∀ h ∈ commutator G, g * h = h * g) → Φ g = 1) :
    ∃ j : TauCeti.DerivedCentralQuotient G →* S, Function.Injective j ∧ ∀ x, ∃ g, j x = Φ g := by
  let Ψ : commutator G →* S := Φ.comp (commutator G).subtype
  have hk : Subgroup.center (commutator G) = Ψ.ker := by
    ext g
    rw [Subgroup.mem_center_iff, MonoidHom.mem_ker]
    constructor
    · intro h
      exact h2 g g.2 fun k hk ↦ (congrArg Subtype.val (h ⟨k, hk⟩)).symm
    · intro h k
      exact Subtype.ext (h1 g h k).symm
  refine ⟨QuotientGroup.lift _ Ψ hk.le, ?_, fun x ↦ ?_⟩
  · rw [injective_iff_map_eq_one]
    intro x
    induction x using QuotientGroup.induction_on with
    | H g =>
      intro h
      rw [QuotientGroup.lift_mk] at h
      exact (QuotientGroup.eq_one_iff g).2 (hk ▸ h)
  · induction x using QuotientGroup.induction_on with
    | H g => exact ⟨g, QuotientGroup.lift_mk _ _ _⟩

end Kourovka.Spin
