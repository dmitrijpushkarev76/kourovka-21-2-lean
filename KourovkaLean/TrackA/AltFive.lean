import KourovkaLean.TrackA.AltEigen

/-!
# Vol. II, Part II, Proposition 5.1
-/

namespace Kourovka.Blueprint

open Allowed Subgroup TauCeti

/-- The largest prime `≤ n` is in `P`. -/
theorem mem_PSet_of_max {n p : ℕ} (hn : 2 ≤ n) (hp : p.Prime) (hpn : p ≤ n)
    (hmax : ∀ r : ℕ, r.Prime → r ≤ n → r ≤ p) : p ∈ PSet n := by
  obtain ⟨r, hr, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) (by omega)
  have := hmax r hr (by omega)
  exact mem_PSet.2 ⟨hp, hpn, by omega⟩

/-- The case of one chief factor `V ≤ G/M` below `H/M`. -/
theorem five_one_factor (hC : Ext_CFSG) (hO : Ext_Orders) (hOu : Ext_Out) (hNa : Ext_Nagura)
    {n m p : ℕ} (hn : 13 ≤ n) (hp : p.Prime) (hpn : p ≤ n)
    (hmax : ∀ r : ℕ, r.Prime → r ≤ n → r ≤ p) (hpm : p ≤ m) (hmn : m ≤ n)
    {G : Type} [Group G] [Finite G] (hG : Nat.card G = n.factorial / 2)
    (φ : G →* Equiv.Perm (Fin m)) (hφ : alternatingGroup (Fin m) ≤ φ.range) {x : G}
    (hx : orderOf x = p) (M N : Subgroup G) [M.Normal] (hMN : M ≤ N) (hNH : N ≤ φ.ker)
    (hV : (N.map (QuotientGroup.mk' M)).IsMinimalNormal) :
    (x : G ⧸ M) ∈ centralizer ((N.map (QuotientGroup.mk' M) : Subgroup (G ⧸ M)) : Set (G ⧸ M)) := by
  have hpP := mem_PSet_of_max (by omega) hp hpn hmax
  obtain ⟨-, -, p3⟩ := mem_PSet.1 hpP
  obtain ⟨δ, hδ, hδ', hK, hpK⟩ := alt_5_H n m p hn hpP hpm hmn G hG φ hφ
  haveI : Fact p.Prime := ⟨hp⟩
  set V := N.map (QuotientGroup.mk' M) with hVd
  haveI := hV.normal
  have hVN : Nat.card V ∣ Nat.card φ.ker :=
    (Dvd.intro _ (card_map_mk hMN).symm).trans (card_dvd_of_le hNH)
  have hpV : ¬ p ∣ Nat.card V := fun h ↦ hpK (h.trans hVN)
  have hxp : (x : G ⧸ M) ^ p = 1 := by
    rw [← QuotientGroup.mk_pow, ← hx, pow_orderOf_eq_one, QuotientGroup.mk_one]
  obtain ⟨S, -, hS, k, ⟨e⟩⟩ := hV.exists_mulEquiv_pi
  by_cases hab : ∃ a b : S, a * b ≠ b * a
  · -- nonabelian factor
    have hW : IsProdNonabSimple V :=
      ⟨Fin k, inferInstance, fun _ ↦ S, fun _ ↦ inferInstance, fun _ ↦ ⟨inferInstance, hS, hab⟩,
        ⟨e⟩⟩
    have hd : Nat.card V ∣ n.factorial / 2 := hG ▸ hVN.trans (card_subgroup_dvd_card _)
    have h1 := alt_2_2 hC hO hOu n p (by omega) hpP V hW hd hpV (MulAut.conjNormal (x : G ⧸ M))
    rw [← ker_conjNormal V, MonoidHom.mem_ker]
    by_contra h2
    exact h1 (orderOf_eq_prime (by rw [← map_pow, hxp, map_one]) h2)
  · -- elementary abelian factor
    push_neg at hab
    haveI : Group.IsSolvable V := Group.isSolvable_of_comm fun a b ↦
      e.injective (by rw [map_mul, map_mul]; exact funext fun i ↦ hab _ _)
    obtain ⟨s, hs, k, ⟨e⟩⟩ := hV.exists_prime_mulEquiv_pi_zmod
    haveI : Fact s.Prime := ⟨hs⟩
    have hVc : Nat.card V = s ^ k := by
      rw [Nat.card_congr e.toEquiv, Nat.card_fun, Nat.card_fin]
      congr 1
      exact (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod s)
    obtain ⟨ρ, hρ⟩ := exists_hom_GL V e
    rw [← hρ, MonoidHom.mem_ker]
    by_contra hA1
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact hA1 (Units.ext (Matrix.ext fun i ↦ i.elim0))
    have hsp : s ≠ p := by
      rintro rfl
      exact hpV (hVc ▸ dvd_pow_self s hk0)
    have hφx : orderOf (φ x) = p := by
      refine orderOf_eq_prime (by rw [← map_pow, ← hx, pow_orderOf_eq_one, map_one]) fun h ↦ hpK ?_
      rw [← hx, ← Subgroup.orderOf_mk x (MonoidHom.mem_ker.2 h)]
      exact orderOf_dvd_natCard _
    have hsq : ¬ p ^ 2 ∣ Nat.card G := fun h ↦ PSet.sq_not_dvd (by omega) hpP
      ((hG ▸ h).trans (Nat.div_dvd_of_dvd (Nat.dvd_factorial two_pos (by omega))))
    have h1 := half_le_of_conj hp hsp (ρ (x : G ⧸ M)) (by rw [← map_pow, hxp, map_one]) hA1 (by
      intro i hi
      obtain ⟨τ, hτ, h2⟩ := exists_even_conj hp (by omega) (φ x) hφx hi
      obtain ⟨g, rfl⟩ := hφ hτ
      obtain ⟨g', hg'⟩ := lift_conj φ hsq hx hφx (j := i * i) (g := g) (by
        rw [map_mul, map_mul, map_inv, h2])
      refine ⟨ρ (g' : G ⧸ M), ?_⟩
      rw [← map_mul, ← map_inv, ← map_mul, ← map_pow, ← QuotientGroup.mk_pow, ← hg']
      rfl)
    have h2 := five_one_num hNa hn hp hpn hmax hs (k := k) (by
      rw [← hK, ← hVc]
      exact mul_dvd_mul hVN ((Nat.factorial_dvd_factorial hpm).mul_left _))
    omega

theorem alt_5_1 : Alt_5_1 := by
  intro hC hO hOu hNa n m p hn hp hpn hmax hpm hmn G _ _ hG φ hφ x hx
  have hpP := mem_PSet_of_max (by omega) hp hpn hmax
  obtain ⟨-, -, -, -, hpK⟩ := alt_5_H n m p hn hpP hpm hmn G hG φ hφ
  have key : ∀ N : NormalSubgroup G, (N : Subgroup G) ≤ φ.ker → ∀ h ∈ (N : Subgroup G),
      h * x = x * h := by
    intro N
    induction N using WellFoundedLT.induction with
    | _ N ih =>
    intro hNH h hh
    rcases eq_or_ne N ⊥ with h0 | h0
    · rw [h0, CompleteSublattice.coe_bot, mem_bot] at hh
      rw [hh, one_mul, mul_one]
    · obtain ⟨M, -, hM⟩ := exists_le_covBy_of_lt (bot_lt_iff_ne_bot.2 h0)
      have hMN : (M : Subgroup G) ≤ N := hM.le
      haveI : (M : Subgroup G).Normal := M.property
      have h1 := five_one_factor hC hO hOu hNa hn hp hpn hmax hpm hmn hG φ hφ hx M N hMN hNH
        (NormalSubgroup.isMinimalNormal_map_mk'_of_covBy hM)
      have h2 := mem_centralizer_iff.1 h1 _ (mem_map_of_mem (QuotientGroup.mk' (M : Subgroup G)) hh)
      -- `h⁻¹ x h = c x` with `c ∈ M`
      set c := h⁻¹ * x * h * x⁻¹ with hc
      have hcM : c ∈ (M : Subgroup G) := by
        rw [← QuotientGroup.eq_one_iff]
        have h3 : (h : G ⧸ (M : Subgroup G)) * x = x * h := h2
        rw [hc, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
          QuotientGroup.mk_inv, QuotientGroup.mk_inv, mul_assoc _ (x : G ⧸ (M : Subgroup G)), ← h3]
        group
      have hcx : Commute c x := ih M hM.lt (hMN.trans hNH) c hcM
      have h4 : c ^ p = 1 := by
        have h5 := hcx.mul_pow p
        have h6 : c * x = h⁻¹ * x * h⁻¹⁻¹ := by rw [hc]; group
        rw [h6, conj_pow, ← hx, pow_orderOf_eq_one, mul_one, mul_one, mul_inv_cancel] at h5
        rw [← hx]; exact h5.symm
      have h5 : c = 1 := by
        by_contra hne
        haveI : Fact p.Prime := ⟨hp⟩
        apply hpK
        rw [← orderOf_eq_prime h4 hne, ← Subgroup.orderOf_mk c (hNH (hMN hcM))]
        exact orderOf_dvd_natCard _
      rw [hc] at h5
      calc h * x = h * 1 * x := by rw [mul_one]
        _ = x * h := by rw [← h5]; group
  exact key ⟨φ.ker, mem_normalSubgroups.2 inferInstance⟩ le_rfl

end Kourovka.Blueprint
