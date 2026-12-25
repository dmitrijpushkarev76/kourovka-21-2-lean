import KourovkaLean.TrackB.General
import KourovkaLean.TrackA.PSL2Main

/-!
# Vol. II, Part III, L4: the socle of `G/K` is simple
-/

namespace Kourovka.Blueprint

open Allowed Subgroup

theorem solvableRadical_Rbar (G : Type) [Group G] [Finite G] : solvableRadical (Rbar G) = ⊥ := by
  obtain ⟨-, hs, h3⟩ := solvableRadicalSpec G
  obtain ⟨h4, h5, -⟩ := solvableRadicalSpec (Rbar G)
  have h6 := h3 _ (h4.comap (QuotientGroup.mk' _)) (isSolvable_comap_mk _ hs _ h5)
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective _ x
  exact (QuotientGroup.eq_one_iff y).2 (h6 hx)

theorem Rbar_not_solvable {G : Type} [Group G] [Finite G] (h : ¬ Group.IsSolvable G) :
    ¬ Group.IsSolvable (Rbar G) := fun h1 ↦ h <|
  haveI := (solvableRadicalSpec G).2.1
  haveI := h1
  Group.isSolvable_of_ker_le_range (solvableRadical G).subtype (QuotientGroup.mk' _)
    (by rw [QuotientGroup.ker_mk', Subgroup.range_subtype])

/-- An element `y` of prime order `u !~ 2` commutes with no nontrivial square root of 1. -/
theorem no_commuting_involution {X : Type*} [Group X] [Finite X] {u : ℕ} (hu : u.Prime) (hu2 : u ≠ 2)
    (hn : Nonadjacent X 2 u) {y t : X} (hy : orderOf y = u) (ht : t ^ 2 = 1) (h : y * t = t * y) :
    t = 1 := by
  by_contra h1
  haveI := Fact.mk Nat.prime_two
  exact hn ⟨t * y, orderOf_mul_primes Nat.prime_two hu hu2.symm (orderOf_eq_prime ht h1) hy h.symm⟩

/-- L4 for a group with trivial solvable radical. -/
theorem L4_aux (hFT : Ext_FeitThompson) (hCA : Ext_CA) (X : Type) [Group X] [Finite X]
    (hrad : solvableRadical X = ⊥) (u : ℕ) (hu : u.Prime) (h5 : 5 ≤ u) (huX : u ∣ Nat.card X)
    (hn : Nonadjacent X 2 u) :
    TauCeti.IsAlmostSimple X ∧ u ∣ Nat.card (Subgroup.socle X) := by
  classical
  have hu2 : u ≠ 2 := by omega
  haveI := Fact.mk hu
  haveI := Fact.mk Nat.prime_two
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' u huX
  have hbt : (⊤ : Subgroup X) ≠ ⊥ := by
    intro h
    have h1 : x ∈ (⊥ : Subgroup X) := h ▸ mem_top x
    rw [mem_bot] at h1
    rw [h1, orderOf_one] at hx
    omega
  obtain ⟨M, hM, -⟩ := Subgroup.exists_isMinimalNormal_le hbt
  haveI := hM.normal
  have hMs := not_solvable_of_radical hrad hM.normal hM.ne_bot
  -- a nonsolvable subgroup has an involution
  have inv : ∀ Y : Subgroup X, ¬ Group.IsSolvable Y → ∃ t ∈ Y, t ≠ 1 ∧ t ^ 2 = 1 := by
    intro Y hY
    obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' 2 (two_dvd_card_of_not_solvable hFT Y hY)
    refine ⟨t, t.2, fun h ↦ ?_, ?_⟩
    · rw [← Subgroup.orderOf_coe, h, orderOf_one] at ht; omega
    · rw [← ht, ← Subgroup.orderOf_coe, pow_orderOf_eq_one]
  by_cases huM : u ∣ Nat.card M
  · obtain ⟨⟨y, hyM⟩, hy⟩ := exists_prime_orderOf_dvd_card' u huM
    rw [Subgroup.orderOf_mk] at hy
    have hC : centralizer (M : Set X) = ⊥ := by
      by_contra hne
      obtain ⟨t, htC, ht1, ht2⟩ := inv _ (not_solvable_of_radical hrad inferInstance hne)
      exact ht1 (no_commuting_involution hu hu2 hn hy ht2 (mem_centralizer_iff.1 htC y hyM))
    obtain ⟨S₀, -, hS, k, ⟨e⟩⟩ := hM.exists_mulEquiv_pi
    have hcM : Nat.card M = Nat.card S₀ ^ k := by rw [Nat.card_congr e.toEquiv, Nat.card_fun]; simp
    have hS2 : ¬ Group.IsSolvable S₀ := fun h ↦ hMs <| by
      have hcm : ∀ a b : S₀, a * b = b * a := (IsSimpleGroup.comm_iff_isSolvable (G := S₀)).2 h
      letI : CommGroup M := { (inferInstance : Group M) with
        mul_comm := fun a b ↦ e.injective (by rw [map_mul, map_mul]; exact funext fun _ ↦ hcm _ _) }
      infer_instance
    have huS : u ∣ Nat.card S₀ := hu.dvd_of_dvd_pow (hcM ▸ huM)
    obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' u huS
    obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' 2 (two_dvd_card_of_not_solvable hFT S₀ hS2)
    have hk : k = 1 := by
      by_contra hk
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [pow_zero] at hcM; rw [hcM] at huM
        exact hu.one_lt.ne' (Nat.dvd_one.1 huM)
      let i : Fin k := ⟨0, hk0⟩
      let j : Fin k := ⟨1, by omega⟩
      have hij : i ≠ j := by simp [i, j]
      have o1 : orderOf (e.symm (Pi.mulSingle i a)) = u := by
        rw [MulEquiv.orderOf_eq, orderOf_piMulSingle, ha]
      have o2 : orderOf (e.symm (Pi.mulSingle j t)) = 2 := by
        rw [MulEquiv.orderOf_eq, orderOf_piMulSingle, ht]
      have hcomm : e.symm (Pi.mulSingle i a) * e.symm (Pi.mulSingle j t) =
          e.symm (Pi.mulSingle j t) * e.symm (Pi.mulSingle i a) := by
        rw [← map_mul, ← map_mul, (Pi.mulSingle_commute (f := fun _ ↦ S₀) hij a t).eq]
      have := no_commuting_involution hu hu2 (hn.subgroup M) o1 (by rw [← o2, pow_orderOf_eq_one]) hcomm
      rw [this, orderOf_one] at o2
      omega
    subst hk
    have hMsimp : IsSimpleGroup M :=
      isSimpleGroup_congr (e.trans (MulEquiv.funUnique (Fin 1) S₀)) hS
    refine ⟨TauCeti.isAlmostSimple_def.2 ⟨M, hM.normal, hMsimp, fun h ↦ hMs ?_, hC⟩, ?_⟩
    · letI : CommGroup M := { (inferInstance : Group M) with mul_comm := h.is_comm.comm }
      infer_instance
    · rwa [Subgroup.socle_eq_of_centralizer_eq_bot hC]
  · exfalso
    -- the automorphism of `M` induced by `x`
    let φ : MulAut M := MulAut.conjNormal x
    have hφu : φ ^ u = 1 := by rw [← map_pow, ← hx, pow_orderOf_eq_one, map_one]
    have free : ∀ t : M, t ^ 2 = 1 → φ t = t → t = 1 := by
      intro t ht h
      refine Subtype.ext (no_commuting_involution hu hu2 hn hx (by simpa using congrArg Subtype.val ht) ?_)
      have := congrArg Subtype.val h
      simp only [φ, MulAut.conjNormal_apply] at this
      exact mul_inv_eq_iff_eq_mul.1 this
    obtain ⟨S₀, hSm, hS, k, ⟨e⟩⟩ := hM.exists_mulEquiv_pi
    have hS2 : ¬ Group.IsSolvable S₀ := fun h ↦ hMs <| by
      have hcm : ∀ a b : S₀, a * b = b * a := (IsSimpleGroup.comm_iff_isSolvable (G := S₀)).2 h
      letI : CommGroup M := { (inferInstance : Group M) with
        mul_comm := fun a b ↦ e.injective (by rw [map_mul, map_mul]; exact funext fun _ ↦ hcm _ _) }
      infer_instance
    obtain ⟨t₀, ht⟩ := exists_prime_orderOf_dvd_card' 2 (two_dvd_card_of_not_solvable hFT S₀ hS2)
    have ht1 : (t₀ : M) ≠ 1 := fun h ↦ by
      rw [← Subgroup.orderOf_coe, h, orderOf_one] at ht; omega
    have ht2 : (t₀ : M) ^ 2 = 1 := by rw [← ht, ← Subgroup.orderOf_coe, pow_orderOf_eq_one]
    have hφsymm : ∀ i : ℕ, ∀ m : M, (φ ^ i) m = m → ∀ j : ℕ, (φ ^ (i * j)) m = m := by
      intro i m h j
      induction j with
      | zero => simp
      | succ j ih => rw [Nat.mul_succ, pow_add, MulAut.mul_apply, h, ih]
    by_cases hinv : S₀.map (φ : M →* M) = S₀
    · -- `x` normalizes the component
      let ψ : MulAut S₀ := (φ.subgroupMap S₀).trans (MulEquiv.subgroupCongr hinv)
      have hψ : ∀ s : S₀, ((ψ s : S₀) : M) = φ s := fun s ↦ rfl
      have hψi : ∀ (i : ℕ) (s : S₀), (((ψ ^ i) s : S₀) : M) = (φ ^ i) s := by
        intro i
        induction i with
        | zero => intro s; simp
        | succ i ih => intro s; rw [pow_succ', pow_succ', MulAut.mul_apply, MulAut.mul_apply, hψ, ih]
      have hψu : ψ ^ u = 1 := by
        refine MulEquiv.ext fun s ↦ Subtype.ext ?_
        rw [hψi, hφu]; rfl
      rcases (Nat.dvd_prime hu).1 (orderOf_dvd_of_pow_eq_one hψu) with h1 | h1
      · refine ht1 (free _ ht2 ?_)
        rw [← hψ, orderOf_eq_one_iff.1 h1]; rfl
      · have hnc : ∃ a b : S₀, a * b ≠ b * a := by
          by_contra hc
          push_neg at hc
          refine hS2 ?_
          letI : CommGroup S₀ := { (inferInstance : Group S₀) with mul_comm := hc }
          infer_instance
        have huS : ¬ orderOf ψ ∣ Nat.card S₀ := by
          rw [h1]; exact fun h ↦ huM (h.trans S₀.card_subgroup_dvd_card)
        obtain ⟨-, hev⟩ := hCA S₀ hnc ψ (h1 ▸ hu) (h1 ▸ h5) huS
        let F : Subgroup S₀ := (ψ.toMonoidHom).eqLocus (MonoidHom.id S₀)
        have hF : 2 ∣ Nat.card F := hev.two_dvd
        obtain ⟨s, hs⟩ := exists_prime_orderOf_dvd_card' 2 hF
        have hs1 : ((s : S₀) : M) = 1 := by
          refine free _ ?_ ?_
          · rw [← hs, ← Subgroup.orderOf_coe, ← Subgroup.orderOf_coe, pow_orderOf_eq_one]
          · rw [← hψ]; exact congrArg Subtype.val (show ψ (s : S₀) = s from s.2)
        rw [← Subgroup.orderOf_coe, ← Subgroup.orderOf_coe, hs1, orderOf_one] at hs
        omega
    · -- `x` moves the component
      let T : ℕ → Subgroup M := fun i ↦ S₀.map ((φ ^ i : MulAut M) : M →* M)
      have hTm : ∀ i, (T i).IsMinimalNormal := fun i ↦ hSm.map_mulEquiv _
      have hT0 : T 0 = S₀ := by
        ext m; simp [T]
      have hTa : ∀ i j, T (i + j) = (T j).map ((φ ^ i : MulAut M) : M →* M) := by
        intro i j
        simp only [T, Subgroup.map_map]
        congr 1
        ext m
        simp [pow_add]
      have hTne : ∀ i, 0 < i → i < u → T i ≠ S₀ := by
        intro i h0 hiu h
        -- `i j ≡ 1 mod u`
        have hmul : ∀ j, T (i * j) = S₀ := by
          intro j
          induction j with
          | zero => simpa using hT0
          | succ j ih => rw [Nat.mul_succ, hTa, h]; exact ih
        have hco : Nat.Coprime i u := (Nat.coprime_of_lt_prime h0.ne' hiu hu).symm
        obtain ⟨j, -, hj⟩ := Nat.exists_mul_mod_eq_one_of_coprime hco hu.one_lt
        have h3 : φ ^ (i * j) = φ := by
          conv_lhs => rw [← Nat.div_add_mod (i * j) u, hj, pow_add, pow_mul, hφu, one_pow, one_mul, pow_one]
        have h4 := hmul j
        simp only [T, h3] at h4
        exact hinv h4
      have hmem : ∀ i, (φ ^ i) (t₀ : M) ∈ T i := fun i ↦ mem_map_of_mem _ t₀.2
      have hTinj : ∀ i j, i < j → j < u → T i ≠ T j := by
        intro i j hij hju h
        have h1 : T (i + (j - i)) = T (i + 0) := by rw [add_zero, h]; congr 1; omega
        rw [hTa, hTa] at h1
        exact hTne (j - i) (by omega) (by omega)
          ((Subgroup.map_injective (φ ^ i : MulAut M).injective h1).trans hT0)
      have hcom : ∀ i j, i < u → j < u → i ≠ j → ∀ a ∈ T i, ∀ b ∈ T j, Commute a b := by
        intro i j hi hj hij a ha b hb
        refine (hTm i).commute_of_ne (hTm j) ?_ ha hb
        rcases Nat.lt_or_gt_of_ne hij with h | h
        · exact hTinj i j h hj
        · exact (hTinj j i h hi).symm
      set c : ℕ → M := fun i ↦ (φ ^ i) (t₀ : M) with hc
      have hcc : ∀ i j, i < u → j < u → Commute (c i) (c j) := by
        intro i j hi hj
        rcases eq_or_ne i j with rfl | h
        · exact Commute.refl _
        · exact hcom i j hi hj h _ (hmem i) _ (hmem j)
      let P : ℕ → M := fun n ↦ ((List.range n).map c).prod
      have hP : ∀ n, P (n + 1) = P n * c n := fun n ↦ by
        simp only [P, List.prod_range_succ]
      have hPc : ∀ n ≤ u, ∀ i < u, Commute (P n) (c i) := by
        intro n
        induction n with
        | zero => intro _ i _; simp [P]
        | succ n ih =>
          intro hn i hi
          rw [hP]
          exact (ih (by omega) i hi).mul_left (hcc n i (by omega) hi)
      have hP2 : ∀ n ≤ u, P n ^ 2 = 1 := by
        intro n
        induction n with
        | zero => intro _; simp [P]
        | succ n ih =>
          intro hn
          rw [hP, (hPc n (by omega) n (by omega)).mul_pow, ih (by omega), one_mul, hc]
          simp only [← map_pow, ht2, map_one]
      have hcu : c u = c 0 := by simp only [hc, hφu, pow_zero]
      have hφP : ∀ n, c 0 * φ (P n) = P (n + 1) := by
        intro n
        induction n with
        | zero => simp [P]
        | succ n ih =>
          rw [hP n, map_mul, ← mul_assoc, ih, hP (n + 1)]
          congr 1
          simp only [hc, pow_succ', MulAut.mul_apply]
      have hfix : φ (P u) = P u := by
        have h1 := hφP u
        rw [hP, hcu, (hPc u le_rfl 0 hu.pos).eq] at h1
        exact mul_left_cancel h1
      have hP1 := free _ (hP2 u le_rfl) hfix
      -- so `t₀` is central in the component
      have hcent : ∀ n, 1 ≤ n → n ≤ u → ∀ s ∈ S₀, Commute ((c 0)⁻¹ * P n) s := by
        intro n h1
        induction n, h1 using Nat.le_induction with
        | base => intro _ s _; simp [P]
        | succ n h1 ih =>
          intro hn s hs
          rw [hP, ← mul_assoc]
          refine (ih (by omega) s hs).mul_left ?_
          exact hcom n 0 (by omega) hu.pos (by omega) _ (hmem n) _ (hT0.symm ▸ hs)
      have ht₀ : t₀ ∈ center S₀ := by
        rw [mem_center_iff]
        intro s
        have h1 := hcent u hu.one_le le_rfl s s.2
        rw [hP1, mul_one] at h1
        have h2 := h1.inv_left
        rw [inv_inv] at h2
        have h3 : c 0 = t₀ := by simp [hc]
        rw [h3] at h2
        exact Subtype.ext h2.eq.symm
      rcases (inferInstance : (center S₀).Normal).eq_bot_or_eq_top with h | h
      · rw [h, mem_bot] at ht₀
        exact ht1 (by rw [ht₀]; rfl)
      · refine hS2 ?_
        letI : CommGroup S₀ := { (inferInstance : Group S₀) with
          mul_comm := fun a b ↦ (mem_center_iff.1 (h ▸ mem_top b) a) }
        infer_instance

theorem iii_L4 : III_L4 := by
  intro hFT hCA S G _ _ _ hG u hu h5 huS hn huK hs
  haveI := InCl.finite hG
  have h1 : u ∣ Nat.card (Rbar G) := by
    have := (solvableRadical G).card_eq_card_quotient_mul_card_subgroup
    rw [← hG.1, this] at huS
    exact (hu.dvd_mul.1 huS).resolve_right huK
  exact L4_aux hFT hCA (Rbar G) (solvableRadical_Rbar G) u hu h5 h1
    ((InCl.nonadjacent hG hn).quotient _)

end Kourovka.Blueprint
