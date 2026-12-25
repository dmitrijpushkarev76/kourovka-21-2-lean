import KourovkaLean.TrackC.CentralBound
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Isometry.Basic
import TauCeti.LinearAlgebra.Matrix.SiegelTransvection
import TauCeti.LinearAlgebra.Matrix.SesquilinearForm
import TauCeti.Algebra.Group.Hom.Defs

/-!
# Vol. II, Part VII, VII.3: the stabilizer of an isotropic point in a unitary group

Source, line 1303: "E = the unipotent radical of the stabilizer of an isotropic point". `E` consists
of the Siegel transformations `S(u, w, c)` of TauCeti along the isotropic vector `u`.
-/

namespace Kourovka.Blueprint

open TauCeti Allowed Subgroup Module Matrix

/-- The norms from the field with `q ^ 2` elements take at least `q - 1` nonzero values. -/
theorem le_ncard_norm {K : Type} [Field K] [Finite K] {q : ℕ} (hK : Nat.card K = q ^ 2) :
    q - 1 ≤ (Set.range fun t : Kˣ ↦ (t : K) * (t : K) ^ q).ncard := by
  classical
  have := Fintype.ofFinite K
  have h1 : (Finset.univ : Finset Kˣ).card ≤
      (q + 1) * (Finset.univ.image fun t : Kˣ ↦ (t : K) * (t : K) ^ q).card := by
    refine Finset.card_le_mul_card_image _ _ fun b _ ↦ ?_
    refine le_trans ?_ ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots (q + 1) b))
    refine Finset.card_le_card_of_injOn (fun t : Kˣ ↦ (t : K)) (fun t ht ↦ ?_)
      fun a _ b _ h ↦ Units.ext h
    have h2 := (Finset.mem_filter.1 ht).2
    simp only [Finset.mem_coe, Multiset.mem_toFinset]
    rw [Polynomial.mem_nthRoots (Nat.succ_pos q), pow_succ', h2]
  rw [Finset.card_univ, Fintype.card_units, ← Nat.card_eq_fintype_card, hK] at h1
  rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image, Set.ncard_coe_finset]
  have h3 : q ^ 2 - 1 = (q + 1) * (q - 1) := by
    have := Nat.sq_sub_sq q 1
    simpa using this
  rw [h3] at h1
  exact Nat.le_of_mul_le_mul_left h1 (Nat.succ_pos q)

section

variable {K n : Type} [Field K] [Fintype n] [DecidableEq n]

/-- The form with the matrix `Q`. -/
def bf (Q : Matrix n n K) (σ : K →+* K) (x y : n → K) : K := (σ ∘ x) ⬝ᵥ (Q *ᵥ y)

variable {Q : Matrix n n K} {σ : K →+* K} {ε : K} {u : n → K}

omit [DecidableEq n] in
theorem bf_add_left (x x' y : n → K) : bf Q σ (x + x') y = bf Q σ x y + bf Q σ x' y :=
  comp_add_dotProduct_mulVec _ _ _

omit [DecidableEq n] in
theorem bf_add_right (x y y' : n → K) : bf Q σ x (y + y') = bf Q σ x y + bf Q σ x y' := by
  rw [bf, mulVec_add, dotProduct_add]; rfl

omit [DecidableEq n] in
theorem bf_smul_left (a : K) (x y : n → K) : bf Q σ (a • x) y = σ a * bf Q σ x y := by
  rw [bf, TauCeti.map_comp_smul, smul_dotProduct]; rfl

omit [DecidableEq n] in
theorem bf_smul_right (a : K) (x y : n → K) : bf Q σ x (a • y) = a * bf Q σ x y := by
  rw [bf, mulVec_smul, dotProduct_smul]; rfl

omit [DecidableEq n] in
theorem bf_swap (hσ : Function.Involutive σ) (hQ : (Q.map σ)ᵀ = ε • Q) (hε : ε * ε = 1)
    (x y : n → K) : bf Q σ y x = ε * σ (bf Q σ x y) :=
  comp_dotProduct_mulVec_swap hσ hQ hε x y

/-- `S(u, w, c)` as an element of the special isometry group. -/
def sgl (hσ : Function.Involutive σ) (hQ : (Q.map σ)ᵀ = ε • Q) (hu : bf Q σ u u = 0)
    (w : n → K) (hw : bf Q σ u w = 0) (c : K) (hc : c + ε * σ c + ε * bf Q σ w w = 0) :
    Q.specialIsometryGroup σ :=
  ⟨⟨Q.siegelTransvection σ ε u w c,
    det_siegelTransvection hu hw ((comp_dotProduct_mulVec_eq_zero_comm hσ hQ).1 hw) c⟩,
    mem_specialIsometryGroup_iff.2 (transpose_map_siegelTransvection_mul_mul_self hσ hQ hu hw hc)⟩

variable (hσ : Function.Involutive σ) (hQ : (Q.map σ)ᵀ = ε • Q) (hu : bf Q σ u u = 0)

theorem sgl_mul (w w' : n → K) (hw hw') (c c' : K) (hc hc') (c'' : K) (hw'' hc'')
    (h : c'' = c + c' - ε * bf Q σ w w') :
    sgl hσ hQ hu w hw c hc * sgl hσ hQ hu w' hw' c' hc' = sgl hσ hQ hu (w + w') hw'' c'' hc'' := by
  subst h
  exact specialIsometryGroup_ext (siegelTransvection_mul_siegelTransvection hu hw'
    ((comp_dotProduct_mulVec_eq_zero_comm hσ hQ).1 hw) c c')

theorem sgl_congr {w w' : n → K} {hw hw'} {c c' : K} {hc hc'} (h1 : w = w') (h2 : c = c') :
    sgl hσ hQ hu w hw c hc = sgl hσ hQ hu w' hw' c' hc' := by
  subst h1; subst h2; rfl

theorem sgl_conj (g : Q.specialIsometryGroup σ) (t : K)
    (hg : ((g : SpecialLinearGroup n K) : Matrix n n K) *ᵥ u = t • u) (w w' : n → K) (hw hw')
    (hgw : σ t • (((g : SpecialLinearGroup n K) : Matrix n n K) *ᵥ w) = w') (c c' : K) (hc hc')
    (h : c' = c * t * σ t) :
    g * sgl hσ hQ hu w hw c hc * g⁻¹ = sgl hσ hQ hu w' hw' c' hc' := by
  subst h; subst hgw
  rw [mul_inv_eq_iff_eq_mul]
  refine specialIsometryGroup_ext ?_
  have h1 := mul_siegelTransvection (ε := ε) (u := u) (mem_specialIsometryGroup_iff.1 g.2) w c
  rw [hg, siegelTransvection_smul_left hσ] at h1
  exact h1

/-- The parameters `c` of the centre. -/
def cenC (σ : K →+* K) (ε : K) : AddSubgroup K where
  carrier := {c | c + ε * σ c = 0}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change a + b + ε * σ (a + b) = 0
    have ha : a + ε * σ a = 0 := ha
    have hb : b + ε * σ b = 0 := hb
    rw [map_add]; linear_combination ha + hb
  neg_mem' {a} ha := by
    change -a + ε * σ (-a) = 0
    have ha : a + ε * σ a = 0 := ha
    rw [map_neg]; linear_combination -ha

theorem cenC_mul (r : K) (hr : σ r = r) (c : cenC σ ε) : r * (c : K) ∈ cenC σ ε := by
  have h : (c : K) + ε * σ c = 0 := c.2
  change r * (c : K) + ε * σ (r * c) = 0
  rw [map_mul, hr]; linear_combination r * h

theorem bf_zero_right (x : n → K) : bf Q σ x 0 = 0 := by simp [bf]

end

end Kourovka.Blueprint
