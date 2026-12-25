import KourovkaLean.Blueprint.TextI
import KourovkaLean.TrackB.General
import KourovkaLean.TrackD.Val
import KourovkaLean.TrackE.DSoc
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.Nilpotent

/-!
# TEXT I, (3.6): the centralizer lemma
-/

namespace Kourovka.Blueprint

open Allowed Subgroup

namespace TF

/-- A finite abelian group of prime exponent `r` is a power of `ZMod r`. -/
theorem exists_pi_zmod {V : Type} [Group V] [Finite V] {r : ℕ} [hr : Fact r.Prime]
    (hc : ∀ x y : V, x * y = y * x) (h : ∀ x : V, x ^ r = 1) :
    ∃ k, Nonempty (V ≃* (Fin k → Multiplicative (ZMod r))) := by
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 (fun g ↦ ⟨1, by rw [pow_one]; exact h g⟩ : IsPGroup r V)
  exact ⟨k, TrackE.elem_equiv hc h hk⟩

/-- `R/Φ(R)` is elementary abelian. -/
theorem frattini_quot {R : Type*} [Group R] [Finite R] {r : ℕ} [hr : Fact r.Prime]
    (hR : IsPGroup r R) :
    (∀ x y : R, x * y * x⁻¹ * y⁻¹ ∈ frattini R) ∧ ∀ x : R, x ^ r ∈ frattini R := by
  haveI := hR.isNilpotent
  have key : ∀ M : Subgroup R, IsCoatom M →
      (∀ x y : R, x * y * x⁻¹ * y⁻¹ ∈ M) ∧ ∀ x : R, x ^ r ∈ M := by
    intro M hM
    have hi := (hR.isCoatom_iff_index_eq_prime).1 hM
    haveI : M.Normal := Group.normalizerCondition_of_isNilpotent.normal_of_coatom M hM
    have hc : Nat.card (R ⧸ M) = r := hi
    haveI := isCyclic_of_prime_card hc
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
        QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_inv,
        IsCyclic.commGroup.mul_comm (x : R ⧸ M) (y : R ⧸ M)]
      group
    · rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hc]
      exact pow_card_eq_one'
  have h2 : ∀ x : R, (∀ M : Subgroup R, IsCoatom M → x ∈ M) → x ∈ frattini R := by
    intro x hx
    rw [frattini, Order.radical]
    exact Subgroup.mem_iInf.2 fun M ↦ Subgroup.mem_iInf.2 fun hM ↦ hx M hM
  exact ⟨fun x y ↦ h2 _ fun M hM ↦ (key M hM).1 x y, fun x ↦ h2 _ fun M hM ↦ (key M hM).2 x⟩

/-- For a normal `r`-subgroup `V` of `M`: `|M : C_M(V)| ∣ |GL_c(r)| r^k`, `r^c ∣ |V|`. -/
theorem index_ker_dvd (hB : Ext_BurnsideFrattini) {M : Type} [Group M] [Finite M] (V : Subgroup M)
    [V.Normal] {r : ℕ} [hr : Fact r.Prime] (hV : IsPGroup r V) :
    ∃ c k : ℕ, r ^ c ∣ Nat.card V ∧
      (MulAut.conjNormal (H := V)).ker.index ∣ Nat.card (GL (Fin c) (ZMod r)) * r ^ k := by
  obtain ⟨f1, f2⟩ := frattini_quot hV
  set W : Subgroup M := (frattini V).map V.subtype with hW
  haveI : W.Normal := inferInstance
  have memW : ∀ x : V, x ∈ frattini V → (x : M) ∈ W := fun x hx ↦ ⟨x, hx, rfl⟩
  have memW' : ∀ x : V, (x : M) ∈ W → x ∈ frattini V := by
    rintro x ⟨y, hy, hxy⟩
    rwa [← Subtype.ext hxy]
  set V' : Subgroup (M ⧸ W) := V.map (QuotientGroup.mk' W) with hV'
  haveI : V'.Normal := (inferInstance : V.Normal).map _ (QuotientGroup.mk'_surjective W)
  obtain ⟨c, ⟨e⟩⟩ : ∃ k, Nonempty (V' ≃* (Fin k → Multiplicative (ZMod r))) := by
    refine exists_pi_zmod ?_ ?_
    · rintro ⟨_, x, hx, rfl⟩ ⟨_, y, hy, rfl⟩
      refine Subtype.ext ?_
      have h := (QuotientGroup.eq_one_iff _).2 (memW _ (f1 ⟨x, hx⟩ ⟨y, hy⟩))
      change QuotientGroup.mk' W (x * y * x⁻¹ * y⁻¹) = 1 at h
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h
      exact h
    · rintro ⟨_, x, hx, rfl⟩
      refine Subtype.ext ?_
      have h := (QuotientGroup.eq_one_iff _).2 (memW _ (f2 ⟨x, hx⟩))
      exact h
  obtain ⟨ρ, hρ⟩ := exists_hom_GL V' e
  set D : Subgroup M := (ρ.comp (QuotientGroup.mk' W)).ker with hD
  set α : M →* MulAut V := MulAut.conjNormal with hα
  have hcV : Nat.card V' = r ^ c := by
    rw [Nat.card_congr e.toEquiv, Nat.card_pi]
    simp
  have hDi : ∀ g ∈ D, ∀ x ∈ V, g⁻¹ * x * g * x⁻¹ ∈ W ∧ x⁻¹ * (g * x * g⁻¹) ∈ W := by
    intro g hg x hx
    have h1 : QuotientGroup.mk' W g ∈ centralizer (V' : Set (M ⧸ W)) := by
      rw [← hρ]; exact hg
    have h2 := mem_centralizer_iff.1 h1 _ (mem_map_of_mem _ hx)
    refine ⟨(QuotientGroup.eq_one_iff _).1 ?_, (QuotientGroup.eq_one_iff _).1 ?_⟩
    · change QuotientGroup.mk' W (g⁻¹ * x * g * x⁻¹) = 1
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_assoc _ _ (QuotientGroup.mk' W g), h2]
      group
    · change QuotientGroup.mk' W (x⁻¹ * (g * x * g⁻¹)) = 1
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, ← h2]
      group
  have hkD : α.ker ≤ D := by
    intro g hg
    change ρ (QuotientGroup.mk' W g) = 1
    rw [← MonoidHom.mem_ker, hρ, mem_centralizer_iff]
    rintro _ ⟨x, hx, rfl⟩
    have h1 : g * x * g⁻¹ = x := by
      have h2 := congrArg (fun σ : MulAut V ↦ ((σ ⟨x, hx⟩ : V) : M)) (MonoidHom.mem_ker.1 hg)
      simpa [hα] using h2
    rw [← map_mul, ← map_mul, ← mul_inv_eq_iff_eq_mul.1 h1]
  obtain ⟨k, hk⟩ : ∃ k, Nat.card (D.map α) = r ^ k := by
    refine IsPGroup.iff_card.1 ?_
    rintro ⟨_, g, hg, rfl⟩
    obtain ⟨m, hm⟩ := hB V r hr.out hV (α g) fun x ↦ memW' _ (by
      have := (hDi g hg x x.2).2
      simpa [hα] using this)
    refine ⟨m, Subtype.ext ?_⟩
    rw [← hm]; exact pow_orderOf_eq_one _
  refine ⟨c, k, hcV ▸ Subgroup.card_map_dvd _ _, ?_⟩
  rw [← Subgroup.relIndex_mul_index hkD, Subgroup.relIndex_ker, hk, mul_comm]
  refine Nat.mul_dvd_mul_right ?_ _
  rw [hD, Subgroup.index_ker]
  exact Subgroup.card_subgroup_dvd_card _

end TF

open TF

theorem i_36 : I_36 := by
  intro hB G _ _ hT p r hp hr hp2 hrp hrK
  haveI := Fact.mk hr
  set K := solvableRadical G with hK
  let R0 : Sylow r K := default
  set R : Subgroup G := (R0 : Subgroup K).map K.subtype with hR
  set M : Subgroup G := normalizer (R : Set G) with hM
  have hMK : M ⊔ K = ⊤ := Sylow.normalizer_sup_eq_top R0
  have hRK : R ≤ K := Subgroup.map_subtype_le _
  have hRM : R ≤ M := le_normalizer
  have hRc : Nat.card R = r ^ (Nat.card K).factorization r := by
    rw [hR, Nat.card_congr ((R0 : Subgroup K).equivMapOfInjective _ K.subtype_injective).symm.toEquiv]
    exact R0.card_eq_multiplicity
  have hRp : IsPGroup r R := IsPGroup.of_card hRc
  set V : Subgroup M := R.subgroupOf M with hV
  haveI : V.Normal := normal_in_normalizer
  have hVc : Nat.card V = Nat.card R := Nat.card_congr (subgroupOfEquivOfLe hRM).toEquiv
  have hVp : IsPGroup r V := IsPGroup.of_card (hVc.trans hRc)
  obtain ⟨c, k, hc, hk⟩ := index_ker_dvd hB V hVp
  let π : M →* Rbar G := (QuotientGroup.mk' K).comp M.subtype
  have hπ : Function.Surjective π := by
    intro z
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K z
    have hg : g ∈ M ⊔ K := hMK ▸ Subgroup.mem_top g
    obtain ⟨m, hm, a, ha, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hg
    refine ⟨⟨m, hm⟩, ?_⟩
    change QuotientGroup.mk' K m = _
    rw [map_mul, (QuotientGroup.eq_one_iff a).2 ha |> fun h ↦ (h : QuotientGroup.mk' K a = 1),
      mul_one]
  set C : Subgroup M := (MulAut.conjNormal (H := V)).ker with hC
  by_cases hCK : C ≤ π.ker
  · right
    have h1 : Nat.card (Rbar G) ∣ Nat.card (GL (Fin c) (ZMod r)) * r ^ k := by
      have h2 : Nat.card (Rbar G) = π.ker.index := by
        rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 hπ, Subgroup.card_top]
      rw [h2]
      exact (Subgroup.index_dvd_of_le hCK).trans hk
    have h2 : rPart p (Nat.card (Rbar G)) ∣ Nat.card (GL (Fin c) (ZMod r)) := by
      refine Nat.Coprime.dvd_of_dvd_mul_right ?_ ((rPart_dvd _ _).trans h1)
      exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hp hr).2 hrp.symm)
    have h3 : rPart p (Nat.card (Rbar G)) ≤ rPart p (Nat.card (GL (Fin c) (ZMod r))) :=
      Nat.le_of_dvd (pow_pos hp.pos _) (pow_dvd_rPart hp Nat.card_pos.ne' h2)
    have hKr : r ^ c ≤ rPart r (Nat.card K) := by
      refine Nat.le_of_dvd (pow_pos hr.pos _) ?_
      rw [rPart, ← hRc, ← hVc]; exact hc
    have h4 : (rPart p (Nat.card (GL (Fin c) (ZMod r))) : ℝ) < (rPart r (Nat.card K) : ℝ) ^ (1.4 : ℝ) := by
      rcases Nat.eq_zero_or_pos c with rfl | hc0
      · have h5 : rPart p (Nat.card (GL (Fin 0) (ZMod r))) = 1 := by
          rw [Nat.card_eq_one_iff_unique.2 ⟨inferInstance, inferInstance⟩]; simp [rPart]
        rw [h5, Nat.cast_one]
        refine Real.one_lt_rpow ?_ (by norm_num)
        have h6 : 1 ≤ (Nat.card K).factorization r :=
          (hr.dvd_iff_one_le_factorization Nat.card_pos.ne').1 hrK
        exact_mod_cast Nat.one_lt_pow (by omega) hr.one_lt
      · refine (TD.gl_rPart_14 p r c hp hr hp2 hrp.symm hc0).trans_le ?_
        rw [mul_comm, Real.rpow_mul (by positivity), Real.rpow_natCast]
        exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hKr) (by norm_num)
    exact lt_of_le_of_lt (by exact_mod_cast h3) h4
  · left
    intro y hy hyT hyK hyr
    have h1 : (C.map π).Normal := (inferInstance : C.Normal).map _ hπ
    have h2 : C.map π ≠ ⊥ := by rw [Ne, Subgroup.map_eq_bot_iff]; exact hCK
    have h3 : y ∣ Nat.card C := (hyT.trans (Subgroup.card_dvd_of_le
      (hT.socle_le_of_normal h1 h2))).trans (Subgroup.card_map_dvd _ _)
    haveI := Fact.mk hy
    obtain ⟨⟨z, hzC⟩, hz⟩ := exists_prime_orderOf_dvd_card' y h3
    rw [Subgroup.orderOf_mk] at hz
    have hz' : orderOf (z : G) = y := by rw [← hz]; exact Subgroup.orderOf_coe z
    have hR1 : R ≠ ⊥ := by
      intro h
      rw [h, Subgroup.card_bot] at hRc
      have h6 : 1 ≤ (Nat.card K).factorization r :=
        (hr.dvd_iff_one_le_factorization Nat.card_pos.ne').1 hrK
      have := Nat.one_lt_pow (n := (Nat.card K).factorization r) (by omega) hr.one_lt
      omega
    obtain ⟨⟨v, hv⟩, hv0⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hR1
    have hv1 : v ≠ 1 := fun h ↦ hv0 (Subtype.ext h)
    refine adj_of_commute hr hy hyr.symm hRc hz' hv hv1 ?_
    have h7 := congrArg (fun σ : MulAut V ↦ (((σ ⟨⟨v, hRM hv⟩, hv⟩ : V) : M) : G)) (MonoidHom.mem_ker.1 hzC)
    simp only [MulAut.conjNormal_apply, MulAut.one_apply, Subgroup.coe_mul, Subgroup.coe_inv] at h7
    exact mul_inv_eq_iff_eq_mul.1 h7

end Kourovka.Blueprint
