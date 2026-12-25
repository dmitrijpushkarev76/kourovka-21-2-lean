import KourovkaLean.TrackB.IV.TorusN
import KourovkaLean.TrackB.IV.HallTorus
import KourovkaLean.TrackB.IV.Numbers
import KourovkaLean.TrackB.LinkB
import KourovkaLean.TrackB.Aut
import TauCeti.LinearAlgebra.SymplecticGroup.Card

/-!
# `Sp(4,q)`: the centralizer of an element of prime order dividing `q² + 1`
-/

namespace Kourovka.Blueprint.TB4

open Allowed Matrix Polynomial Module TorusN
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

section
variable {F l : Type} [Field F] [Finite F] [Fintype l] [DecidableEq l]

/-- The adjoint of a matrix for the form `J`. -/
def adj (A : Matrix (l ⊕ l) (l ⊕ l) F) : Matrix (l ⊕ l) (l ⊕ l) F := -(J l F) * Aᵀ * J l F

theorem adj_mul (A B : Matrix (l ⊕ l) (l ⊕ l) F) : adj (A * B) = adj B * adj A := by
  have h : ∀ X Y : Matrix (l ⊕ l) (l ⊕ l) F, X * J l F * (J l F * Y) = -(X * Y) := by
    intro X Y
    rw [← Matrix.mul_assoc, Matrix.mul_assoc X, J_squared, Matrix.mul_neg, Matrix.mul_one,
      Matrix.neg_mul]
  rw [adj, adj, adj, transpose_mul, Matrix.neg_mul (J l F) Aᵀ, Matrix.neg_mul (J l F * Aᵀ),
    Matrix.mul_neg, Matrix.mul_assoc (J l F) Aᵀ, h]
  simp [Matrix.mul_assoc]

theorem mem_sp_iff (A : Matrix (l ⊕ l) (l ⊕ l) F) :
    A ∈ symplecticGroup l F ↔ adj A * A = 1 := by
  rw [SymplecticGroup.mem_iff', adj]
  constructor
  · intro h
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ, h, Matrix.neg_mul, J_squared, neg_neg]
  · intro h
    have h1 : J l F * (-(J l F) * Aᵀ * J l F * A) = Aᵀ * J l F * A := by
      simp only [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, J_squared, Matrix.one_mul, neg_neg]
    rw [← h1, h, Matrix.mul_one]

variable (M : Matrix (l ⊕ l) (l ⊕ l) F) [hirr : Fact (Irreducible M.charpoly)]

/-- The adjoint on the field `F[M]` is `e ↦ e^{q²}`, if `M^{q²+1} = 1`. -/
theorem adj_Phi (hM : M ∈ symplecticGroup l F) (hM1 : M ^ (Nat.card F ^ 2 + 1) = 1) (e : EE M) :
    adj (TorusN.Phi M e) = TorusN.Phi M (e ^ Nat.card F ^ 2) := by
  haveI := Fintype.ofFinite F
  let ψ : EE M →ₐ[F] EE M := (FiniteField.frobeniusAlgHom F (EE M)).comp
    (FiniteField.frobeniusAlgHom F (EE M))
  have hψ : ∀ x, ψ x = x ^ Nat.card F ^ 2 := by
    intro x
    change (x ^ Fintype.card F) ^ Fintype.card F = _
    rw [Nat.card_eq_fintype_card, ← pow_mul, sq]
  rw [← hψ]
  have h1 : adj M = M ^ Nat.card F ^ 2 := by
    have h2 : adj M * M = 1 := (mem_sp_iff M).1 hM
    have h3 : M * M ^ Nat.card F ^ 2 = 1 := by rw [← pow_succ', hM1]
    calc adj M = adj M * (M * M ^ Nat.card F ^ 2) := by rw [h3, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  have h3 : ∀ n, adj (M ^ n) = (M ^ Nat.card F ^ 2) ^ n := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero]; exact (Matrix.mul_one _).symm.trans ((mem_sp_iff 1).1 (one_mem _))
    | succ n ih => rw [pow_succ, adj_mul, ih, h1]; exact (pow_succ' _ _).symm
  induction e using AdjoinRoot.induction_on with
  | ih p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, map_add, map_add, map_add, ← hp, ← hq, adj, transpose_add, Matrix.mul_add,
        Matrix.add_mul]; rfl
    | monomial n a =>
      have h2 : AdjoinRoot.mk M.charpoly (monomial n a) =
          algebraMap F (EE M) a * AdjoinRoot.root M.charpoly ^ n := by
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C]; rfl
      have hL : TorusN.Phi M (AdjoinRoot.mk M.charpoly (monomial n a)) = algebraMap F _ a * M ^ n := by
        rw [h2, map_mul, map_pow, TorusN.Phi_root, AlgHom.commutes]
      have hR : TorusN.Phi M (ψ (AdjoinRoot.mk M.charpoly (monomial n a))) =
          algebraMap F _ a * (M ^ Nat.card F ^ 2) ^ n := by
        rw [h2, map_mul, map_pow, AlgHom.commutes, map_mul, map_pow, AlgHom.commutes, hψ, map_pow,
          TorusN.Phi_root]
      rw [hL, hR, adj_mul]
      have h4 : adj (algebraMap F (Matrix (l ⊕ l) (l ⊕ l) F) a) = algebraMap F _ a := by
        rw [adj, Algebra.algebraMap_eq_smul_one, transpose_smul, transpose_one, Matrix.mul_smul,
          Matrix.mul_one, Matrix.smul_mul, Matrix.neg_mul, J_squared, neg_neg]
      rw [h3, h4]
      exact (Algebra.commutes a _).symm

/-- `C(M)` in `Sp` is the group of `e ∈ E^*` with `e^{q²+1} = 1`. -/
theorem cent_sp (hM : M ∈ symplecticGroup l F) (hM1 : M ^ (Nat.card F ^ 2 + 1) = 1) :
    Nonempty (Subgroup.centralizer {(⟨M, hM⟩ : symplecticGroup l F)} ≃*
      (powMonoidHom (Nat.card F ^ 2 + 1) : (EE M)ˣ →* (EE M)ˣ).ker) := by
  have hinj := TorusN.Phi_injective M
  have key : ∀ e : EE M, TorusN.Phi M e ∈ symplecticGroup l F ↔ e ^ (Nat.card F ^ 2 + 1) = 1 := by
    intro e
    rw [mem_sp_iff, adj_Phi M hM hM1, ← map_mul, ← pow_succ, ← map_one (TorusN.Phi M), hinj.eq_iff]
  let f : (powMonoidHom (Nat.card F ^ 2 + 1) : (EE M)ˣ →* (EE M)ˣ).ker →*
      Subgroup.centralizer {(⟨M, hM⟩ : symplecticGroup l F)} :=
    { toFun := fun e ↦ ⟨⟨TorusN.Phi M (e : (EE M)ˣ), (key _).2 (by
          have := e.2
          rw [MonoidHom.mem_ker, powMonoidHom_apply] at this
          rw [← Units.val_pow_eq_pow_val, this, Units.val_one])⟩, by
        rw [Subgroup.mem_centralizer_singleton_iff]
        refine Subtype.ext ?_
        exact ((TorusN.Phi_commute M (Commute.refl M) ((e : (EE M)ˣ) : EE M)).eq).symm⟩
      map_one' := Subtype.ext (Subtype.ext (by simp))
      map_mul' := fun a b ↦ Subtype.ext (Subtype.ext (by simp)) }
  refine ⟨(MulEquiv.ofBijective f ⟨fun a b h ↦ ?_, fun g ↦ ?_⟩).symm⟩
  · have h1 : TorusN.Phi M ((a : (EE M)ˣ) : EE M) = TorusN.Phi M ((b : (EE M)ˣ) : EE M) :=
      congrArg (fun z : Subgroup.centralizer {(⟨M, hM⟩ : symplecticGroup l F)} ↦
        ((z : symplecticGroup l F) : Matrix (l ⊕ l) (l ⊕ l) F)) h
    exact Subtype.ext (Units.ext (hinj h1))
  · have h1 : Commute ((g : symplecticGroup l F) : Matrix (l ⊕ l) (l ⊕ l) F) M :=
      congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.1 g.2)
    obtain ⟨e, he⟩ := TorusN.Phi_surj M h1
    have h2 : e ^ (Nat.card F ^ 2 + 1) = 1 := (key e).1 (he ▸ (g : symplecticGroup l F).2)
    have h3 : e ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at h2; exact zero_ne_one h2
    exact ⟨⟨Units.mk0 e h3, by
      rw [MonoidHom.mem_ker, powMonoidHom_apply]; exact Units.ext (by simpa using h2)⟩,
      Subtype.ext (Subtype.ext he)⟩

theorem cent_sp_card (hl : Fintype.card l = 2) (hM : M ∈ symplecticGroup l F)
    (hM1 : M ^ (Nat.card F ^ 2 + 1) = 1) :
    IsCyclic (Subgroup.centralizer {(⟨M, hM⟩ : symplecticGroup l F)}) ∧
      Nat.card (Subgroup.centralizer {(⟨M, hM⟩ : symplecticGroup l F)}) = Nat.card F ^ 2 + 1 := by
  obtain ⟨e⟩ := cent_sp M hM hM1
  have h1 : Nat.card (EE M)ˣ = Nat.card F ^ 4 - 1 := by
    rw [Nat.card_units, card_EE, Fintype.card_sum, hl]
  have h2 : Nat.card F ^ 4 - 1 = (Nat.card F ^ 2 + 1) * (Nat.card F ^ 2 - 1) := by
    have := Nat.sq_sub_sq (Nat.card F ^ 2) 1
    rwa [← pow_mul, one_pow] at this
  refine ⟨isCyclic_of_surjective e.symm e.symm.surjective, ?_⟩
  rw [Nat.card_congr e.toEquiv, IsCyclic.card_powMonoidHom_ker, h1, h2, Nat.gcd_mul_right_left]

/-- `|N(C) : C| ≤ deg χ`: conjugates of `M` in `C(M)` are roots of `χ_M` in the field. -/
theorem norm_sp_le (hM : M ∈ symplecticGroup l F) :
    Nat.card (Subgroup.normalizer (Subgroup.centralizer {(⟨M, hM⟩ : symplecticGroup l F)} :
      Set (symplecticGroup l F))) ≤ Fintype.card (l ⊕ l) *
        Nat.card (Subgroup.centralizer {(⟨M, hM⟩ : symplecticGroup l F)}) := by
  classical
  haveI : Finite (symplecticGroup l F) := inferInstance
  set x : symplecticGroup l F := ⟨M, hM⟩ with hx
  set C := Subgroup.centralizer {x} with hC
  set N := Subgroup.normalizer (C : Set (symplecticGroup l F)) with hN
  have hxC : x ∈ C := Subgroup.mem_centralizer_singleton_iff.2 rfl
  -- the element of the field for `g x g⁻¹`
  have h1 : ∀ g : N, ∃ e : EE M, TorusN.Phi M e = ((g * x * (g : symplecticGroup l F)⁻¹ :
      symplecticGroup l F) : Matrix (l ⊕ l) (l ⊕ l) F) := by
    intro g
    have h2 : g * x * (g : symplecticGroup l F)⁻¹ ∈ C := (Subgroup.mem_normalizer_iff.1 g.2 x).1 hxC
    exact TorusN.Phi_surj M (congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.1 h2))
  choose r hr using h1
  have hroot : ∀ g, r g ∈ (M.charpoly.map (algebraMap F (EE M))).roots.toFinset := by
    intro g
    rw [Multiset.mem_toFinset, mem_roots ((M.charpoly_monic.map _).ne_zero), IsRoot, eval_map]
    apply TorusN.Phi_injective M
    rw [map_zero]
    change TorusN.Phi M (aeval (r g) M.charpoly) = 0
    rw [← aeval_algHom_apply, hr]
    let u : (Matrix (l ⊕ l) (l ⊕ l) F)ˣ := Units.map (symplecticGroup l F).subtype
      (toUnits (g : symplecticGroup l F))
    have h3 : ((g * x * (g : symplecticGroup l F)⁻¹ : symplecticGroup l F) :
        Matrix (l ⊕ l) (l ⊕ l) F) = (u : Matrix (l ⊕ l) (l ⊕ l) F) * M *
          ((u⁻¹ : (Matrix (l ⊕ l) (l ⊕ l) F)ˣ) : Matrix (l ⊕ l) (l ⊕ l) F) := rfl
    have h4 : ((u : Matrix (l ⊕ l) (l ⊕ l) F) * M *
        ((u⁻¹ : (Matrix (l ⊕ l) (l ⊕ l) F)ˣ) : Matrix (l ⊕ l) (l ⊕ l) F)).charpoly = M.charpoly := by
      rw [Matrix.coe_units_inv]; exact Matrix.charpoly_units_conj u M
    rw [h3, ← h4]
    exact Matrix.aeval_self_charpoly _
  -- the fibres are cosets of `C`
  let f : N → (M.charpoly.map (algebraMap F (EE M))).roots.toFinset := fun g ↦ ⟨r g, hroot g⟩
  have hf : ∀ g g' : N, f g = f g' → (g' : symplecticGroup l F)⁻¹ * g ∈ C := by
    intro g g' h
    have h2 : r g = r g' := congrArg Subtype.val h
    have h3 : (g * x * (g : symplecticGroup l F)⁻¹ : symplecticGroup l F) = g' * x * (g' : symplecticGroup l F)⁻¹ :=
      Subtype.ext ((hr g).symm.trans ((congrArg (TorusN.Phi M) h2).trans (hr g')))
    rw [Subgroup.mem_centralizer_singleton_iff]
    calc (g' : symplecticGroup l F)⁻¹ * g * x = (g' : symplecticGroup l F)⁻¹ * (g * x * (g : symplecticGroup l F)⁻¹) * g := by group
      _ = _ := by rw [h3]; group
  have h5 : Function.Injective (fun q : ↥N ⧸ C.subgroupOf N ↦ f q.out) := by
    intro a b h
    have h6 := hf _ _ h
    rw [← a.out_eq', ← b.out_eq']
    exact (QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (by simpa using h6))).symm
  have h6 : Nat.card (↥N ⧸ C.subgroupOf N) ≤ Fintype.card (l ⊕ l) := by
    refine (Nat.card_le_card_of_injective _ h5).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_)
    rw [(M.charpoly_monic).natDegree_map]; simp
  have h7 : C ≤ N := Subgroup.le_normalizer
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (C.subgroupOf N),
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe h7).toEquiv]
  exact Nat.mul_le_mul_right _ h6

end

/-- `d.Group = Sp(4,q)`, `q` even. -/
theorem sp4_equiv (hO : Ext_Orders) (d : ValidLieTypeIndex) (q : PrimePower) (hd : d.val = .B 2 q)
    (hq : q.p = 2) : ∃ (F : Type) (_ : Field F) (_ : Finite F), Nat.card F = q.card ∧
      Nonempty (d.Group ≃* symplecticGroup (Fin 2) F) := by
  obtain ⟨F, iF, iFin, hF, j, hj⟩ := iii_Link_B d 2 q hd hq
  refine ⟨F, iF, iFin, hF, ⟨MulEquiv.ofBijective j ?_⟩⟩
  haveI := finite_lie hO d
  haveI := Fintype.ofFinite F
  refine (Nat.bijective_iff_injective_and_card j).2 ⟨hj, ?_⟩
  have h1 : Nat.gcd 2 (q.card - 1) = 1 := by
    have h2 := Nat.mod_eq_zero_of_dvd (two_dvd_card hq)
    have h3 := TD.two_le_card q
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)
  rw [hO d, hd, order_eq (show diagNumber (.B 2 q) = 1 from h1), Matrix.card_symplecticGroup_field, hF, inndiagOrder, Fintype.card_fin,
    Finset.range_eq_Ico, Finset.prod_Ico_add' (fun i ↦ q.card ^ (2 * i) - 1) 0 2 1]
  rfl

theorem cent_equiv {S H : Type} [Group S] [Group H] (e : S ≃* H) (x : S) :
    Nonempty (Subgroup.centralizer {x} ≃* Subgroup.centralizer {e x}) ∧
      Nat.card (Subgroup.normalizer (Subgroup.centralizer {x} : Set S)) =
        Nat.card (Subgroup.normalizer (Subgroup.centralizer {e x} : Set H)) := by
  have h1 : ∀ y, y ∈ Subgroup.centralizer {x} ↔ e y ∈ Subgroup.centralizer {e x} := by
    intro y
    rw [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff]
    refine ⟨fun h ↦ (show Commute y x from h).map e, fun h ↦ ?_⟩
    have := (show Commute (e y) (e x) from h).map e.symm
    rwa [e.symm_apply_apply, e.symm_apply_apply] at this
  have h2 : ∀ y, y ∈ Subgroup.normalizer (Subgroup.centralizer {x} : Set S) ↔
      e y ∈ Subgroup.normalizer (Subgroup.centralizer {e x} : Set H) := by
    intro y
    rw [Subgroup.mem_normalizer_iff, Subgroup.mem_normalizer_iff, e.surjective.forall]
    refine forall_congr' fun z ↦ ?_
    rw [← h1, ← map_inv, ← map_mul, ← map_mul, ← h1]
  exact ⟨⟨{ e.toEquiv.subtypeEquiv h1 with map_mul' := fun a b ↦ Subtype.ext (map_mul e _ _) }⟩,
    Nat.card_congr (e.toEquiv.subtypeEquiv h2)⟩

/-- Section 5, "Isolation": `C_S(x)` is cyclic of order `q² + 1`, `|N(C)| ≤ 4 |C|`. -/
theorem sp4_cent (hO : Ext_Orders) (d : ValidLieTypeIndex) (q : PrimePower) (hd : d.val = .B 2 q)
    (hq : q.p = 2) {u : ℕ} {x : d.Group} (hu : u.Prime) (hum : u ∣ q.card ^ 2 + 1)
    (hx : orderOf x = u) :
    IsCyclic (Subgroup.centralizer {x}) ∧ Nat.card (Subgroup.centralizer {x}) = q.card ^ 2 + 1 ∧
      Nat.card (Subgroup.normalizer (Subgroup.centralizer {x} : Set d.Group)) ≤
        4 * (q.card ^ 2 + 1) := by
  obtain ⟨F, iF, iFin, hF, ⟨e⟩⟩ := sp4_equiv hO d q hd hq
  have hu2 : u ≠ 2 := by
    rintro rfl
    have := Nat.mod_eq_zero_of_dvd (two_dvd_card hq)
    have := Nat.mod_eq_zero_of_dvd hum
    rw [Nat.add_mod, Nat.pow_mod, ‹q.card % 2 = 0›] at this
    norm_num at this
  haveI := Fact.mk hu
  have hord : orderOf ((Nat.card F : ℕ) : ZMod u) = Fintype.card (Fin 2 ⊕ Fin 2) := by
    have h1 : ((q.card : ℕ) : ZMod u) ^ 2 = -1 := by
      have := (ZMod.natCast_eq_zero_iff _ _).2 hum
      push_cast at this; exact eq_neg_of_add_eq_zero_left this
    have h2 : (2 : ZMod u) ≠ 0 := fun h ↦ hu2 (two_of h)
    rw [hF, show Fintype.card (Fin 2 ⊕ Fin 2) = 2 ^ (1 + 1) by simp]
    refine orderOf_eq_prime_pow (p := 2) (n := 1) ?_ ?_
    · rw [pow_one, h1]
      intro h; apply h2; linear_combination -h
    · rw [show 2 ^ (1 + 1) = 2 * 2 by norm_num, pow_mul, h1]; ring
  set g := e x with hg
  have hgu : g ^ u = 1 := by rw [hg, ← map_pow, ← hx, pow_orderOf_eq_one, map_one]
  have hg1 : g ≠ 1 := by
    intro h
    have : x = 1 := e.injective (by rw [map_one]; exact h)
    rw [this, orderOf_one] at hx; exact hu.ne_one hx.symm
  obtain ⟨M, hM⟩ : ∃ M, M = (g : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F) := ⟨_, rfl⟩
  have hMs : M ∈ symplecticGroup (Fin 2) F := hM ▸ g.2
  have hgM : g = ⟨M, hMs⟩ := Subtype.ext hM.symm
  have hMu : M ^ u = 1 := by rw [hM]; exact congrArg Subtype.val hgu
  haveI : Fact (Irreducible M.charpoly) := ⟨irr_of_prime hu hord hMu (fun h ↦ hg1 (Subtype.ext (hM ▸ h)))⟩
  have hMq : M ^ (Nat.card F ^ 2 + 1) = 1 := by
    obtain ⟨c, hc⟩ := hum
    rw [hF, hc, pow_mul, hMu, one_pow]
  obtain ⟨c1, c2⟩ := cent_sp_card M (by simp) hMs hMq
  have c3 := norm_sp_le M hMs
  obtain ⟨⟨e1⟩, e2⟩ := cent_equiv e x
  rw [← hg, hgM] at e1 e2
  rw [c2, hF] at c3
  refine ⟨isCyclic_of_surjective e1.symm e1.symm.surjective, ?_, ?_⟩
  · rw [Nat.card_congr e1.toEquiv, c2, hF]
  · rw [e2]; simpa using c3

end Kourovka.Blueprint.TB4
