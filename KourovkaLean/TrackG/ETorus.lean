import KourovkaLean.TrackG.ENum
import KourovkaLean.TrackB.IV.TorSum
import TauCeti.GroupTheory.SpecificGroups.CFSG.ReeG2.Torus

/-!
# TEXT E, 1.2: `E_torus`, `E_ree_link`, `E_ree_sum`
-/

namespace Kourovka.Blueprint.TG

open Allowed Subgroup TB4
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower fixedSubgroup)

/-- "c is prime to every other torus order in the list". -/
theorem e_table {d : LieTypeIndex} (hd : InE d) {c : ℕ} (hc : IsEC d c) {s : ℕ} (hs : s.Prime)
    (hsc : s ∣ c) : ∀ y ∈ torusTable d, s ∣ y.1 → y = (c, eAut d) := by
  haveI := Fact.mk hs
  cases d <;> simp only [InE] at hd
  case G2 q =>
    obtain ⟨a, ha, he, h2a⟩ := q_form hd
    have o2 : a ^ 2 % 2 = 0 := by rw [Nat.pow_mod, he]
    have hm := mod_three a
    intro y hy h
    simp only [torusTable, List.mem_cons, List.not_mem_nil, or_false] at hy
    rw [ha, tri_c, tri_e, sub2, Nat.add_sub_cancel, show a + 1 + 1 = a + 2 by ring] at hy
    rcases hc with ⟨h3, rfl⟩ | ⟨h3, rfl⟩
    · rw [ha, tri_c] at hsc ⊢
      rw [ha] at h3
      have t2 : s ≠ 2 := by rintro rfl; omega
      have t3 : s ≠ 3 := by rintro rfl; omega
      have h1 : ¬ s ∣ a := fun h ↦ t3 (ac h hsc)
      have h2 : ¬ s ∣ a + 2 := fun h ↦ bc h hsc
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (dvd_pow' hs h) h1
      · exact absurd (dvd_pow' hs h) h2
      · exact absurd (hs.dvd_mul.1 h) (not_or.2 ⟨h1, h2⟩)
      · exact absurd (hs.dvd_mul.1 h) (not_or.2 ⟨h1, h2⟩)
      · rfl
      · exact absurd (ce hsc h) t2
    · rw [ha, tri_e] at hsc ⊢
      rw [ha] at h3
      have t2 : s ≠ 2 := by rintro rfl; omega
      have t3 : s ≠ 3 := by rintro rfl; omega
      have h1 : ¬ s ∣ a := fun h ↦ ae h hsc
      have h2 : ¬ s ∣ a + 2 := fun h ↦ t3 (be h hsc)
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (dvd_pow' hs h) h1
      · exact absurd (dvd_pow' hs h) h2
      · exact absurd (hs.dvd_mul.1 h) (not_or.2 ⟨h1, h2⟩)
      · exact absurd (hs.dvd_mul.1 h) (not_or.2 ⟨h1, h2⟩)
      · exact absurd (ce h hsc) t2
      · rfl
  case trialityD4 q =>
    obtain ⟨a, ha, he, h2a⟩ := q_form hd
    intro y hy h
    simp only [torusTable, List.mem_cons, List.not_mem_nil, or_false] at hy
    have e3 : (a + 1) ^ 3 - 1 = a * (a ^ 2 + 3 * a + 3) := by
      have : (a + 1) ^ 3 = a * (a ^ 2 + 3 * a + 3) + 1 := by ring
      omega
    have e3' : (a + 1) ^ 3 + 1 = (a + 2) * (a ^ 2 + a + 1) := by ring
    rw [ha, tri_c, tri_e, tri_h, e3, e3', Nat.add_sub_cancel, show a + 1 + 1 = a + 2 by ring] at hy
    obtain rfl : c = q.card ^ 4 - q.card ^ 2 + 1 := hc
    rw [ha, tri_h] at hsc ⊢
    have t2 : s ≠ 2 := by rintro rfl; have := (h_mod he).1; omega
    have h1 : ¬ s ∣ a := fun h ↦ ah h hsc
    have h2 : ¬ s ∣ a + 2 := fun h ↦ bh h hsc
    have h3 : ¬ s ∣ a ^ 2 + 3 * a + 3 := fun h ↦ t2 (ch h hsc)
    have h4 : ¬ s ∣ a ^ 2 + a + 1 := fun h ↦ t2 (eh h hsc)
    have mu : ∀ {x y : ℕ}, ¬ s ∣ x → ¬ s ∣ y → ¬ s ∣ x * y := fun h h' h'' ↦
      (hs.dvd_mul.1 h'').elim h h'
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd h (mu (mu h1 h3) h1)
    · exact absurd h (mu (mu h2 h4) h2)
    · exact absurd h (mu (mu h1 h3) h2)
    · exact absurd h (mu (mu h2 h4) h1)
    · exact absurd (dvd_pow' hs h) h3
    · exact absurd (dvd_pow' hs h) h4
    · rfl
  case reeG2 m =>
    obtain ⟨u, -, he, h2u, hu3, e1, e2⟩ := s_form hd
    obtain ⟨d1, d2, -⟩ := data_R e1 e2
    have o2 : u ^ 2 % 2 = 0 := by rw [Nat.pow_mod, he]
    intro y hy h
    simp only [torusTable, List.mem_cons, List.not_mem_nil, or_false] at hy
    have e4 : 3 ^ (2 * m + 1) - 1 = 3 * u ^ 2 + 6 * u + 2 := by
      have : 3 * (u + 1) ^ 2 = 3 * u ^ 2 + 6 * u + 2 + 1 := by ring
      omega
    have e5 : 3 ^ (2 * m + 1) + 1 = 3 * u ^ 2 + 6 * u + 4 := by rw [e1]; ring
    have hc' : c = 3 * u ^ 2 + 9 * u + 7 ∨ c = 3 * u ^ 2 + 3 * u + 1 := by
      rcases hc with h | h
      · exact .inl (h.trans d1)
      · exact .inr (h.trans d2)
    have t2 : s ≠ 2 := by rintro rfl; rcases hc' with rfl | rfl <;> omega
    have t3 : s ≠ 3 := by rintro rfl; rcases hc' with rfl | rfl <;> omega
    obtain ⟨-, g2, g3⟩ := ree_cop hc' hsc
    rcases hy with rfl | rfl | rfl | rfl
    · exact absurd (e4 ▸ h) g2
    · exact absurd (g3 (e5 ▸ h)) t3
    · rw [d1] at h ⊢
      rcases hc' with rfl | rfl
      · rfl
      · exact ((ree_pm h hsc).elim t2 t3).elim
    · rw [d2] at h ⊢
      rcases hc' with rfl | rfl
      · exact ((ree_pm hsc h).elim t2 t3).elim
      · rfl

section
variable {d : ValidLieTypeIndex}

/-- Conjugation by a fixed element preserves the fixed points. -/
theorem fix_conj {g : d.AmbientGroup} (hg : g ∈ fixedSubgroup d.steinberg) :
    (fixedSubgroup d.steinberg).map (MulAut.conj g).toMonoidHom = fixedSubgroup d.steinberg := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact mul_mem (mul_mem hg hy) (inv_mem hg)
  · intro hx
    refine ⟨g⁻¹ * x * g, mul_mem (mul_mem (inv_mem hg) hx) hg, ?_⟩
    simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply]; group

theorem norm_conj {G : Type*} [Group G] (g : G) (T : Subgroup G) :
    (normalizer (T : Set G)).map (MulAut.conj g).toMonoidHom =
      normalizer ((T.map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G) := by
  have h1 : ∀ y, y ∈ T.map (MulAut.conj g).toMonoidHom ↔ g⁻¹ * y * g ∈ T := fun y ↦ by
    constructor
    · rintro ⟨z, hz, rfl⟩
      simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply]
      have : g⁻¹ * (g * z * g⁻¹) * g = z := by group
      rw [this]; exact hz
    · intro h
      refine ⟨_, h, ?_⟩
      simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply]; group
  ext x
  constructor
  · rintro ⟨n, hn, rfl⟩
    rw [mem_normalizer_iff]
    intro y
    have h2 := mem_normalizer_iff.1 hn (g⁻¹ * y * g)
    change y ∈ T.map (MulAut.conj g).toMonoidHom ↔ _ ∈ T.map (MulAut.conj g).toMonoidHom
    rw [h1, h1]
    refine h2.trans (iff_of_eq ?_)
    congr 1
    simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply]; group
  · intro hx
    refine ⟨g⁻¹ * x * g, ?_, by
      simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply]; group⟩
    rw [SetLike.mem_coe, mem_normalizer_iff]
    intro y
    have h2 := mem_normalizer_iff.1 hx (g * y * g⁻¹)
    change _ ∈ T.map (MulAut.conj g).toMonoidHom ↔ _ ∈ T.map (MulAut.conj g).toMonoidHom at h2
    rw [h1, h1] at h2
    have e1 : g⁻¹ * (g * y * g⁻¹) * g = y := by group
    rw [e1] at h2
    refine h2.trans (iff_of_eq ?_)
    congr 1; group
end

theorem e_torus : E_torus := by
  intro hTT d hd c hc T hT s hs hsc hsd
  obtain ⟨Ti, h1, h2⟩ := hTT d (by
    obtain ⟨dv, hv⟩ := d
    cases dv <;> simp only [InE] at hd <;> simp [torusTable])
  obtain ⟨i, ⟨g, hg, rfl⟩, -⟩ := h2 T hT.1 hT.2
  obtain ⟨-, -, a3, a4⟩ := h1 i
  have hinj : Function.Injective (MulAut.conj g).toMonoidHom := (MulAut.conj g).injective
  have e1 : ambientFixed d ((Ti i).map (MulAut.conj g).toMonoidHom) =
      (ambientFixed d (Ti i)).map (MulAut.conj g).toMonoidHom := by
    rw [ambientFixed, ambientFixed, Subgroup.map_inf _ _ _ hinj, fix_conj hg]
  have e2 : fixedSubgroup d.steinberg ⊓
      normalizer (((Ti i).map (MulAut.conj g).toMonoidHom : Subgroup d.AmbientGroup) : Set d.AmbientGroup) =
      (fixedSubgroup d.steinberg ⊓ normalizer (Ti i : Set d.AmbientGroup)).map
        (MulAut.conj g).toMonoidHom := by
    rw [Subgroup.map_inf _ _ _ hinj, fix_conj hg, norm_conj]
  have e3 : Nat.card (ambientFixed d ((Ti i).map (MulAut.conj g).toMonoidHom)) =
      ((torusTable d.val).get i).1 := by
    rw [e1, Subgroup.card_map_of_injective hinj, a3]
  rw [e3] at hsd ⊢
  have h5 := e_table hd hc hs hsc _ (List.get_mem _ i) hsd
  refine ⟨by rw [h5], ?_⟩
  rw [e2, e1, Subgroup.relIndex_map_map_of_injective _ _ hinj, a4, h5]

/-! ### `2G2`: the rank -/

theorem rank_reeG2 (hO : Ext_Orders) (hQ : Ext_Quasisimple) (hL : Ext_LangSteinberg)
    (hU : Ext_UnipotentCount) (hTC : Ext_TorusCount) (hTP : Ext_TorusParametrization)
    (hTO : Ext_TorusOrder) (m : ℕ) (hm : (LieTypeIndex.reeG2 m).Valid) {N : ℕ}
    {ι : ValidLieTypeIndex.AmbientGroup ⟨_, hm⟩ →*
      GL (Fin N) (ValidLieTypeIndex.Closure ⟨_, hm⟩)} (h : Real ⟨_, hm⟩ N ι) :
    ∀ T, IsMaxTorus T ι.range → ∃ r, IsRank T r ∧ r ≤ 2 := by
  intro T hT
  have hm1 : 1 ≤ m := (LieTypeIndex.inStandardRange_iff _).1 hm.1
  obtain ⟨F, hF, hFι⟩ := h.stein
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcard : Nat.card (fixedPts F) = inndiagOrder (.reeG2 m) := by
    rw [← card_XF hO hQ ⟨_, hm⟩ (by simp), card_fixed_iota h (f := ValidLieTypeIndex.steinberg ⟨_, hm⟩) hFι]
    rfl
  -- `F²` is the Frobenius map of `3^{2m+1}`
  have hF2 : ∀ x : ι.range, ((⇑F)^[2] x : GL (Fin N) (ValidLieTypeIndex.Closure ⟨_, hm⟩)) =
      frobGL (2 * m + 1) (x : GL (Fin N) (ValidLieTypeIndex.Closure ⟨_, hm⟩)) := by
    rintro ⟨_, g, rfl⟩
    have h0 : F ⟨ι g, g, rfl⟩ = ⟨ι (ValidLieTypeIndex.steinberg ⟨_, hm⟩ g), _, rfl⟩ :=
      Subtype.ext (hFι g)
    rw [Function.iterate_succ_apply, Function.iterate_one, h0, prime_iter h, hFι]
    congr 1
    have h2 := ValidLieTypeIndex.steinberg_steinberg_of_usesHalfFrobenius ⟨_, hm⟩
      (by rw [LieTypeIndex.usesHalfFrobenius_iff]; trivial) g
    rw [ValidLieTypeIndex.frobenius_eq_primeFrobenius_pow] at h2
    exact h2.trans (congrFun (Monoid.End.coe_pow _ _ _) _)
  obtain ⟨x, hx⟩ : ∃ x, x = 3 ^ (2 * m + 1) := ⟨_, rfl⟩
  have hx27 : 3 ^ 3 ≤ x := hx ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
  have hform : inndiagOrder (.reeG2 m) = 3 ^ ((2 * m + 1) * 3) * ((x ^ 3 + 1) * (x - 1)) := by
    rw [inndiagOrder, ← hx, pow_mul, ← hx]
  have hx3 : x % 3 = 0 := by rw [hx, pow_succ]; omega
  have hnd : ¬ 3 ∣ (x ^ 3 + 1) * (x - 1) := by
    have o3 : x ^ 3 % 3 = 0 := by rw [Nat.pow_mod, hx3]
    rw [Nat.prime_three.dvd_mul]
    omega
  have h3part : 3 ^ (inndiagOrder (.reeG2 m)).factorization 3 = x ^ 3 := by
    have := TD.rPart_of_form Nat.prime_three hform hnd
    rw [rPart] at this
    rw [this, hx, ← pow_mul]
  -- `ρ = √q`
  have hxr : (27 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx27
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt (by linarith)
  have hs : (5 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith)
  refine rank_le_gen hL hU hTC hTP hTO h.cen h.fr h.red hF (n := 2) (m := 2 * m + 1) (by norm_num)
    (by omega) hF2 (ρ := Real.sqrt x) (by linarith) (by rw [hsq, hx]; push_cast; rfl) ?_ hT
  have h3' : ((LieTypeIndex.reeG2 m).characteristic ^ (Nat.card (fixedPts F)).factorization
      ((LieTypeIndex.reeG2 m).characteristic)) = x ^ 3 := by
    rw [hcard]; exact h3part
  rw [h3', hcard, hform, pow_mul, ← hx]
  set ρ := Real.sqrt x
  have e1 : (((x ^ 3 * ((x ^ 3 + 1) * (x - 1)) : ℕ)) : ℝ) =
      (x : ℝ) ^ 3 * (((x : ℝ) ^ 3 + 1) * ((ρ - 1) * (ρ + 1))) := by
    push_cast [Nat.cast_sub (show 1 ≤ x by omega)]
    rw [← hsq]; ring
  rw [e1]
  have hx3' : (0 : ℝ) < (x : ℝ) ^ 3 := by positivity
  have hx1 : (1 : ℝ) ≤ (x : ℝ) ^ 3 := one_le_pow₀ (by linarith)
  have k1 : ((x : ℝ) ^ 3 + 1) * (ρ + 1) < (x : ℝ) ^ 3 * (ρ - 1) ^ 2 := by
    calc ((x : ℝ) ^ 3 + 1) * (ρ + 1) ≤ (2 * (x : ℝ) ^ 3) * (ρ + 1) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = (x : ℝ) ^ 3 * (2 * (ρ + 1)) := by ring
      _ < _ := mul_lt_mul_of_pos_left (by nlinarith) hx3'
  have k2 : 0 < (x : ℝ) ^ 3 * (ρ - 1) := mul_pos hx3' (by linarith)
  calc (x : ℝ) ^ 3 * (((x : ℝ) ^ 3 + 1) * ((ρ - 1) * (ρ + 1)))
      = (x : ℝ) ^ 3 * (ρ - 1) * (((x : ℝ) ^ 3 + 1) * (ρ + 1)) := by ring
    _ < (x : ℝ) ^ 3 * (ρ - 1) * ((x : ℝ) ^ 3 * (ρ - 1) ^ 2) := mul_lt_mul_of_pos_left k1 k2
    _ = _ := by push_cast; ring

theorem e_ree_link : E_ree_link := by
  intro hO hQ hL hU hTC hTP hTO d m hdm N ι hι T
  have h := Real.of hι
  refine link_of h hTP ?_ T
  obtain ⟨dv, hv⟩ := d
  obtain rfl : dv = .reeG2 m := hdm
  have hS : (ValidLieTypeIndex.weightTorus ⟨_, hv⟩).range.map ι ≤ ι.range := by
    rintro _ ⟨x, -, rfl⟩; exact ⟨x, rfl⟩
  obtain ⟨T, hT, hST⟩ := le_maxTorus h.cen h.fr hU hTC hTP hS h.split_diag h.split_facts.2.2
  obtain ⟨r, hr1, hr2⟩ := rank_reeG2 hO hQ hL hU hTC hTP hTO m hv h T hT
  have hinj : Function.Injective (ValidLieTypeIndex.weightTorus ⟨_, hv⟩) := by
    rw [ValidLieTypeIndex.weightTorus_reeG2]
    exact TauCeti.ReeG2LieIndex.weightTorus_injective _
  have h1 := eq_of_torsion hT.1.2 hST hr1 hr2 (ι.comp (ValidLieTypeIndex.weightTorus ⟨_, hv⟩))
    (h.inj.comp hinj) (MonoidHom.range_comp ι (ValidLieTypeIndex.weightTorus ⟨_, hv⟩))
  rwa [h1]

theorem e_ree_sum : E_ree_sum := by
  intro hO hQ hL hU hTC hTP hTO hCC d m hdm x hx hxp
  obtain ⟨N, ι, hι⟩ := hCC d
  exact torus_sum_core hL hU hTC hTP (Real.of hι)
    (e_ree_link hO hQ hL hU hTC hTP hTO d m hdm N ι hι) x hx hxp

/-- The count for all groups of TEXT E. -/
theorem e_sum (hO : Ext_Orders) (hQ : Ext_Quasisimple) (hL : Ext_LangSteinberg)
    (hU : Ext_UnipotentCount) (hTC : Ext_TorusCount) (hTP : Ext_TorusParametrization)
    (hTO : Ext_TorusOrder) (hCC : Ext_ConnectedCentralizers) {d : ValidLieTypeIndex}
    (hd : InE d.val) {x : d.AmbientGroup} (hx : d.steinberg x = x)
    (hxp : (orderOf x).Coprime d.val.characteristic) :
    ∃ s : Finset (Subgroup d.AmbientGroup), (∀ T, T ∈ s ↔ StableTorus d T ∧ x ∈ T) ∧
      s.card = rPart d.val.characteristic
        (Nat.card ↥(fixedSubgroup d.steinberg ⊓ centralizer {x})) ^ 2 ∧
      ∑ T ∈ s, Nat.card (ambientFixed d T) =
        Nat.card ↥(fixedSubgroup d.steinberg ⊓ centralizer {x}) := by
  by_cases h : ∃ m, d.val = .reeG2 m
  · obtain ⟨m, hm⟩ := h
    exact e_ree_sum hO hQ hL hU hTC hTP hTO hCC d m hm x hx hxp
  · refine iv_torus_sum hO hQ hL hU hTC hTP hTO hCC d ?_ x hx hxp
    obtain ⟨dv, hv⟩ := d
    cases dv <;> simp only [InE] at hd <;> first | trivial | exact (h ⟨_, rfl⟩).elim

end Kourovka.Blueprint.TG
