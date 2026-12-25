import KourovkaLean.Blueprint.PartIIIA
import KourovkaLean.Item1.Bridge
import KourovkaLean.Item1.Lemma2
import KourovkaLean.TrackA.PSL2Radical

/-!
# Vol. II, Part III, section III.1: L1, L2, L5, L8, L9 and the step on `C_G(V)`
-/

namespace Kourovka.Blueprint

open Allowed Subgroup

theorem III_L1_a {S G : Type} [Group S] [Finite S] [Group G] (hG : Item4.InCl G S) (x : G) :
    ∃ y : S, orderOf y = orderOf x := by
  haveI := InCl.finite hG
  obtain ⟨-, f, hf⟩ := hG
  exact ⟨f x ^ (orderOf (f x) / orderOf x), orderOf_pow_orderOf_div (orderOf_pos _).ne' (hf x)⟩

/-- Nonadjacency passes from `S` to `G`. -/
theorem InCl.nonadjacent {S G : Type} [Group S] [Finite S] [Group G] (hG : Item4.InCl G S) {a b : ℕ}
    (h : Nonadjacent S a b) : Nonadjacent G a b := h.of_orders (III_L1_a hG)

theorem iii_L1 : III_L1 := by
  intro S G _ _ _ hG
  haveI := InCl.finite hG
  refine ⟨III_L1_a hG, fun X Y _ a b _ _ _ hz hn ↦ ?_, fun s ↦ ?_⟩
  · exact ((InCl.nonadjacent hG hn).subgroup X).quotient Y hz
  · obtain ⟨-, f, hf⟩ := hG
    refine Nat.card_le_card_of_injective
      (fun y ↦ ⟨f.symm y.1, fun r hr hd ↦ y.2 r hr (hd.trans (by simpa using hf (f.symm y.1)))⟩) ?_
    intro y y' h
    exact Subtype.ext (f.symm.injective (congrArg Subtype.val h))

theorem iii_L2 : III_L2 := volII_partIII_L2

theorem iii_L9 : III_L9 := by
  intro S G _ _ _ hG a b c ha hb hc hab hac hbc da db dc nab nac nbc
  haveI := InCl.finite hG
  exact volI_textI_lemma2 G a b c ha hb hc hab hac hbc da db dc (InCl.nonadjacent hG nab)
    (InCl.nonadjacent hG nac) (InCl.nonadjacent hG nbc)

/-- Commuting elements `y` of prime order `u` and `v ≠ 1` in an `r`-subgroup give `r ~ u`. -/
theorem adj_of_commute {X : Type*} [Group X] [Finite X] {r u m : ℕ} (hr : r.Prime) (hu : u.Prime)
    (hru : r ≠ u) {V : Subgroup X} (hV : Nat.card V = r ^ m) {y v : X} (hy : orderOf y = u)
    (hv : v ∈ V) (hv1 : v ≠ 1) (hc : y * v = v * y) : ¬ Nonadjacent X r u := by
  intro hn
  have h1 : orderOf v ∣ r ^ m := by
    rw [← hV, ← Subgroup.orderOf_mk v hv]; exact orderOf_dvd_natCard _
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hr).1 h1
  have hk0 : k ≠ 0 := by
    rintro rfl; exact hv1 (orderOf_eq_one_iff.1 (by simpa using hk))
  have h2 : orderOf (v * y) = orderOf v * orderOf y := by
    refine Commute.orderOf_mul_eq_mul_orderOf_of_coprime hc.symm ?_
    rw [hk, hy]
    exact Nat.Coprime.pow_left _ ((Nat.coprime_primes hr hu).2 hru)
  refine hn.not_dvd_orderOf (v * y) ?_
  rw [h2, hk, hy]
  exact Nat.mul_dvd_mul_right (dvd_pow_self r hk0) u

theorem orderOf_mk_eq {G : Type*} [Group G] {u : ℕ} [Finite G] (hu : u.Prime) (B : Subgroup G)
    [B.Normal] (hB : ¬ u ∣ Nat.card B) {y : G} (hy : orderOf y = u) :
    orderOf (QuotientGroup.mk' B y) = u := by
  have h : orderOf (QuotientGroup.mk' B y) ∣ u := hy ▸ orderOf_map_dvd _ y
  refine ((Nat.dvd_prime hu).1 h).resolve_left fun h1 ↦ hB ?_
  have h2 : y ∈ B := (QuotientGroup.eq_one_iff y).1 (orderOf_eq_one_iff.1 h1)
  rw [← hy, ← Subgroup.orderOf_mk y h2]
  exact orderOf_dvd_natCard _

theorem card_map_mk_eq_relIndex {G : Type*} [Group G] [Finite G] {A B : Subgroup G} [B.Normal]
    (h : B ≤ A) : Nat.card (A.map (QuotientGroup.mk' B)) = B.relIndex A := by
  have h1 := card_map_mk h
  have h2 := B.relIndex_mul_card A |>.symm
  rw [inf_eq_left.2 h] at h2
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (h1.symm.trans h2)

theorem iii_L5 : III_L5 := by
  intro G _ _ r u hr hu hru huG hn A B hA hB hBA huB m hm
  haveI := Fact.mk hu
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' u huG
  have hy' := orderOf_mk_eq hu B huB hy
  have hV := (card_map_mk_eq_relIndex hBA).trans hm
  haveI : (A.map (QuotientGroup.mk' B)).Normal := hA.map _ (QuotientGroup.mk'_surjective B)
  have h1 := card_modEq_one (A.map (QuotientGroup.mk' B)) hu _ hy' fun v hv hc ↦ by
    by_contra hv1
    exact adj_of_commute hr hu hru hV hy' hv hv1 hc (hn.quotient B)
  rw [hV] at h1
  refine orderOf_dvd_of_pow_eq_one ?_
  have := (ZMod.natCast_eq_natCast_iff _ _ _).2 h1
  simpa using this

/-- The centralizer of the section `A/B`. -/
def secCentralizer {G : Type*} [Group G] (A B : Subgroup G) [A.Normal] [B.Normal] : Subgroup G :=
  (centralizer ((A.map (QuotientGroup.mk' B) : Subgroup (G ⧸ B)) : Set (G ⧸ B))).comap
    (QuotientGroup.mk' B)

theorem mem_secCentralizer {G : Type*} [Group G] {A B : Subgroup G} [A.Normal] [B.Normal] {g : G} :
    g ∈ secCentralizer A B ↔ ∀ a ∈ A, g * a * g⁻¹ * a⁻¹ ∈ B := by
  rw [secCentralizer, mem_comap, mem_centralizer_iff]
  constructor
  · intro h a ha
    rw [← QuotientGroup.eq_one_iff]
    have := h (QuotientGroup.mk' B a) (mem_map_of_mem _ ha)
    simp only [QuotientGroup.mk'_apply] at this
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul, ← this,
      QuotientGroup.mk_inv, QuotientGroup.mk_inv]
    group
  · rintro h _ ⟨a, ha, rfl⟩
    have := (QuotientGroup.eq_one_iff _).2 (h a ha)
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
      QuotientGroup.mk_inv, QuotientGroup.mk_inv, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at this
    exact this.symm

instance secCentralizer_normal {G : Type*} [Group G] (A B : Subgroup G) [hA : A.Normal] [B.Normal] :
    (secCentralizer A B).Normal := by
  haveI : (A.map (QuotientGroup.mk' B)).Normal := hA.map _ (QuotientGroup.mk'_surjective B)
  unfold secCentralizer
  infer_instance

/-- A normal subgroup of `G` outside the radical has order divisible by `|soc(G/K)|`. -/
theorem card_soc_dvd {G : Type} [Group G] [Finite G] (h : TauCeti.IsAlmostSimple (Rbar G))
    (C : Subgroup G) (hC : C.Normal) (hCK : ¬ C ≤ solvableRadical G) :
    Nat.card (Soc G) ∣ Nat.card C := by
  have h1 : (C.map (QuotientGroup.mk' (solvableRadical G))).Normal :=
    hC.map _ (QuotientGroup.mk'_surjective _)
  have h2 : C.map (QuotientGroup.mk' (solvableRadical G)) ≠ ⊥ := by
    rw [Ne, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']; exact hCK
  exact (Subgroup.card_dvd_of_le (h.socle_le_of_normal h1 h2)).trans (Subgroup.card_map_dvd _ _)

theorem iii_centralizer : III_centralizer := by
  intro G _ _ hT r u hr hu huT huK hn A B hA hB hBA hAK m hm
  haveI := hA
  haveI := hB
  have key : secCentralizer A B ≤ solvableRadical G := by
    by_contra hC
    have huC := huT.trans (card_soc_dvd hT _ inferInstance hC)
    haveI := Fact.mk hu
    obtain ⟨⟨y, hyC⟩, hy⟩ := exists_prime_orderOf_dvd_card' u huC
    rw [Subgroup.orderOf_mk] at hy
    have hle := hBA.le
    have hV := (card_map_mk_eq_relIndex hle).trans hm
    have hB' : ¬ u ∣ Nat.card B := fun h ↦ huK (h.trans (Subgroup.card_dvd_of_le (hle.trans hAK)))
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact hBA.not_ge (relIndex_eq_one.1 (by simpa using hm))
    have hru : r ≠ u := by
      rintro rfl
      refine huK (((dvd_pow_self r hm0).trans ?_).trans (Subgroup.card_dvd_of_le hAK))
      rw [← hm]; exact B.relIndex_dvd_card A
    obtain ⟨a, haA, haB⟩ := SetLike.exists_of_lt hBA
    refine adj_of_commute hr hu hru hV (orderOf_mk_eq hu B hB' hy) (mem_map_of_mem _ haA)
      (fun h ↦ haB ((QuotientGroup.eq_one_iff a).1 h)) ?_ (hn.quotient B)
    exact ((mem_centralizer_iff.1 (mem_comap.1 hyC)) _ (mem_map_of_mem _ haA)).symm
  exact fun g hg ↦ key (mem_secCentralizer.2 hg)

/-- The action of `G` on a normal elementary abelian subgroup, as a map to `GL_k(r)`. -/
theorem exists_hom_GL {G : Type*} [Group G] (V : Subgroup G) [V.Normal] {r k : ℕ} [Fact r.Prime]
    (e : V ≃* (Fin k → Multiplicative (ZMod r))) :
    ∃ ρ : G →* GL (Fin k) (ZMod r), ρ.ker = centralizer (V : Set G) := by
  let e1 : Additive V ≃+ (Fin k → ZMod r) :=
    { toFun := fun v i ↦ (e v.toMul i).toAdd
      invFun := fun w ↦ .ofMul (e.symm fun i ↦ .ofAdd (w i))
      left_inv := fun v ↦ by simp
      right_inv := fun w ↦ by simp
      map_add' := fun v w ↦ by ext i; simp }
  let φ : G →* Module.End (ZMod r) (Fin k → ZMod r) :=
    { toFun := fun g ↦ (AddMonoidHom.toZModLinearMap r
        ((e1.symm.trans (MulEquiv.toAdditive (MulAut.conjNormal (H := V) g))).trans e1).toAddMonoidHom)
      map_one' := by ext; simp
      map_mul' := fun g h ↦ by ext; simp }
  let ψ : Module.End (ZMod r) (Fin k → ZMod r) ≃* Matrix (Fin k) (Fin k) (ZMod r) :=
    (LinearMap.toMatrixAlgEquiv' (R := ZMod r) (n := Fin k)).toMulEquiv
  refine ⟨(ψ.toMonoidHom.comp φ).toHomUnits, ?_⟩
  ext g
  rw [MonoidHom.mem_ker, Units.ext_iff]
  have h1 : (((ψ.toMonoidHom.comp φ).toHomUnits g : GL (Fin k) (ZMod r)) :
      Matrix (Fin k) (Fin k) (ZMod r)) = ψ (φ g) := rfl
  rw [h1, Units.val_one, EmbeddingLike.map_eq_one_iff, mem_centralizer_iff]
  constructor
  · intro h v hv
    have h2 := congrArg (fun f ↦ e1.symm (f (e1 (.ofMul ⟨v, hv⟩)))) h
    have h3 : e1.symm (φ g (e1 (.ofMul ⟨v, hv⟩))) = .ofMul (MulAut.conjNormal (H := V) g ⟨v, hv⟩) := by
      change e1.symm (e1 (MulEquiv.toAdditive (MulAut.conjNormal (H := V) g) (e1.symm (e1 _)))) = _
      simp
    simp only [h3, Module.End.one_apply, AddEquiv.symm_apply_apply] at h2
    have h4 := congrArg (Subtype.val : V → G) (Additive.ofMul.injective h2)
    simp only [MulAut.conjNormal_apply] at h4
    exact (mul_inv_eq_iff_eq_mul.1 h4).symm
  · intro h
    refine LinearMap.ext fun w ↦ ?_
    change e1 (MulEquiv.toAdditive (MulAut.conjNormal (H := V) g) (e1.symm w)) = w
    have : MulAut.conjNormal (H := V) g (e1.symm w).toMul = (e1.symm w).toMul := by
      refine Subtype.ext ?_
      rw [MulAut.conjNormal_apply, mul_inv_eq_iff_eq_mul]
      exact (h _ (e1.symm w).toMul.2).symm
    have h5 : MulEquiv.toAdditive (MulAut.conjNormal (H := V) g) (e1.symm w) = e1.symm w :=
      Additive.toMul.injective this
    rw [h5, AddEquiv.apply_symm_apply]

theorem rPart_dvd (r n : ℕ) : rPart r n ∣ n := Nat.ordProj_dvd n r

theorem pow_dvd_rPart {r k n : ℕ} (hr : r.Prime) (hn : n ≠ 0) (h : r ^ k ∣ n) : r ^ k ∣ rPart r n :=
  pow_dvd_pow r ((hr.pow_dvd_iff_le_factorization hn).1 h)

theorem iii_L8 : III_L8 := by
  intro S G _ _ _ hG hK2 hT u₁ u₂ hu1 hu2 h1T h2T h1K h2K hno hGL
  haveI := InCl.finite hG
  by_contra hK
  obtain ⟨-, hKs, -⟩ := solvableRadicalSpec G
  obtain ⟨V, hV, hVK⟩ := Subgroup.exists_isMinimalNormal_le hK
  haveI := hV.normal
  haveI := hKs
  haveI : Group.IsSolvable V := Group.isSolvable_of_isSolvable_injective (inclusion_injective hVK)
  obtain ⟨r, hr, k, ⟨e⟩⟩ := hV.exists_prime_mulEquiv_pi_zmod
  haveI := Fact.mk hr
  have hc : Nat.card V = r ^ k := by
    rw [Nat.card_congr e.toEquiv, Nat.card_fun]
    simp [Nat.card_congr Multiplicative.toAdd]
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · exact absurd (Subgroup.card_eq_one.1 (by simpa using hc)) hV.ne_bot
    · exact h
  have hrK : r ∣ Nat.card (solvableRadical G) :=
    ((dvd_pow_self r (by omega)).trans hc.symm.dvd).trans (Subgroup.card_dvd_of_le hVK)
  have hr2 : r ≠ 2 := by rintro rfl; exact hK2 hrK
  -- `C_G(V) ≤ K`
  have hC : centralizer (V : Set G) ≤ solvableRadical G := by
    have key : ∀ u : ℕ, u.Prime → u ∣ Nat.card (Soc G) → ¬ u ∣ Nat.card (solvableRadical G) →
        Nonadjacent S r u → centralizer (V : Set G) ≤ solvableRadical G := by
      intro u hu huT huK hn g hg
      refine iii_centralizer G hT r u hr hu huT huK (InCl.nonadjacent hG hn) V ⊥ hV.normal
        inferInstance hV.ne_bot.bot_lt hVK k (by rw [relIndex_bot_left, hc]) g fun a ha ↦ ?_
      rw [Subgroup.mem_bot, mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
      exact (mem_centralizer_iff.1 hg a ha).symm
    rcases hno r hr (by rintro rfl; exact h1K hrK) (by rintro rfl; exact h2K hrK) with h | h
    · exact key u₁ hu1 h1T h1K h
    · exact key u₂ hu2 h2T h2K h
  obtain ⟨ρ, hρ⟩ := exists_hom_GL V e
  haveI := Fact.mk Nat.prime_two
  obtain ⟨P⟩ : Nonempty (Sylow 2 G) := inferInstance
  have hinj : Function.Injective (ρ.comp (P : Subgroup G).subtype) := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro x hx
    have hx1 : (x : G) ∈ solvableRadical G := hC (hρ ▸ hx)
    obtain ⟨j, hj⟩ := P.isPGroup' x
    have h3 : orderOf x ∣ 2 ^ j := orderOf_dvd_of_pow_eq_one hj
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h3
    rw [Subgroup.mem_bot, ← orderOf_eq_one_iff, hi]
    rcases Nat.eq_zero_or_pos i with rfl | h4
    · rfl
    · refine absurd ((dvd_pow_self 2 h4.ne').trans ?_) hK2
      rw [← hi, ← Subgroup.orderOf_coe, ← Subgroup.orderOf_mk _ hx1]
      exact orderOf_dvd_natCard _
  have h5 : Nat.card P ∣ Nat.card (GL (Fin k) (ZMod r)) := Subgroup.card_dvd_of_injective _ hinj
  rw [Sylow.card_eq_multiplicity, hG.1] at h5
  have h6 := Nat.le_of_dvd (Nat.pos_of_ne_zero (pow_ne_zero _ two_ne_zero))
    (pow_dvd_rPart Nat.prime_two Nat.card_pos.ne' h5)
  refine absurd (hGL r k hr hr2 hk ?_) (not_lt.2 h6)
  refine Nat.le_of_dvd (Nat.pos_of_ne_zero (pow_ne_zero _ hr.ne_zero))
    (pow_dvd_rPart hr Nat.card_pos.ne' ?_)
  rw [← hc, ← hG.1]
  exact V.card_subgroup_dvd_card

end Kourovka.Blueprint
