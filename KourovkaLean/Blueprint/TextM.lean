import KourovkaLean.Blueprint.R1

/-!
# Blueprint: Vol. I, TEXT M, Lemma LS (cross-characteristic degree bounds)

Source: `kourovka-21-2/text/volume_1_odd_characteristic.md`, lines 2874-3341. Statements only.

`T` is of Lie type over `F_w`, `w = r^a`; representations are over `F̄_l`, `l ≠ r` an odd prime (`p`
in the source). The names `Item4.Fbar`, `Item4.HasIrredProjRep` are those of TEXT L.

Common differences:
* `T` is `d.Group` for a valid index `d`; `w = d.fieldOrder` (the parameter `q` of the constructor),
  `r = d.characteristic`. The duplicate names that the list omits (`L₂(4)`, `L₂(5)`, `L₂(9)`,
  `L₃(2)`, `L₄(2)`, `PSp₄(3)`), and `G₂(2)′`, which it carries as `U₃(3)`, are covered by
  `LS_small`.
* "Projective representation": the source works with a perfect group `X̂ ≤ GL_d` with `X̂/Ẑ ≅ T`.
  Here it is an embedding of `T` in `PGL_d` (`EmbedsPGLp`), as in Lemma VII.3; `LS_1` compares it
  with `HasIrredProjRep`. All lower bounds are proved for embeddings, irreducible or not.
* **The lower bounds for the degree are not those of the source in every case.** Table `degLow`. The
  source uses the radical of a singular line for the orthogonal groups, and for the exceptional
  groups subgroups `Spin`. Here the types `B` (`w` odd), `D`, `²D`, `E₆`, `E₇`, `E₈`, `F₄`
  use the Heisenberg group of the highest root, as in Vol. II, Lemma VII.3 and `TrackC/`. The
  source's number is larger for `B` with `w ≥ 5`, for `D`, `²D` and `²E₆` (which gets `w⁶` through
  `²D₅`) with `w ≥ 4`, and for `F₄(w)` with `w ≥ 4` even. All bounds here suffice for (i) and (ii),
  which are stated as in the source.
* The definitions `charOrbitL`, `OrbitBoundL` are `charOrbit`, `OrbitBound` of
  `Blueprint/GapDegree.lean` with `F̄_l` instead of `F̄_2`; for `l = 2` they are the same.
  `OrbitBoundL` says nothing if `s = l`; every statement here has `s ≠ l`.
-/

namespace Kourovka.Blueprint

open Allowed Subgroup Item4
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

/-! ## 1. Setting -/

/-- "an embedding of T in PGL_d" over `F̄_l` (line 2888). -/
def EmbedsPGLp (l : ℕ) [Fact l.Prime] (T : Type) [Group T] (d : ℕ) : Prop :=
  ∃ ψ : T →* Matrix.ProjGenLinGroup (Fin d) (Fbar l), Function.Injective ψ

/-- The two conclusions for `N = |T|` and `Y`: "(i) every prime divisor of |T| is <= Y, and (ii) |T|
<= Y^{2 log_2 Y + 1}" (lines 2892-2893). -/
def LSGood (N Y : ℕ) : Prop :=
  (∀ x : ℕ, x.Prime → x ∣ N → x ≤ Y) ∧ (N : ℝ) ≤ (Y : ℝ) ^ (2 * Real.logb 2 Y + 1)

/-- **Monotonicity** (line 2899). "Conditions (i) and (ii) get weaker as d grows." -/
def LS_mono : Prop := ∀ N Y Y' : ℕ, 1 ≤ Y → Y ≤ Y' → LSGood N Y → LSGood N Y'

/-- Line 2888. "Conversely, an embedding of T in PGL_d gives an X̂ …, possibly reducible; any
nontrivial composition factor of it has degree <= d." -/
def LS_1 : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (T : Type) [Group T] (d : ℕ), NonabSimple T →
    (HasIrredProjRep l T d → EmbedsPGLp l T d) ∧
      (EmbedsPGLp l T d → ∃ d' ≤ d, HasIrredProjRep l T d')

/-! ## 2. General tools -/

/-- **Lemma 2.1** (line 2920). "delta(T) >= 2." -/
def LS_21 : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (T : Type) [Group T] (d : ℕ), NonabSimple T → EmbedsPGLp l T d → 2 ≤ d

/-- The conjugates of the character `lam` of `Z` under `N_T(E) ∩ N_T(Z)`. -/
def charOrbitL (l : ℕ) [Fact l.Prime] {X : Type} [Group X] (Z E : Subgroup X)
    (lam : Z →* (Fbar l)ˣ) : Set (Z →* (Fbar l)ˣ) :=
  {mu | ∃ t ∈ normalizer (E : Set X) ⊓ normalizer (Z : Set X),
    ∀ z z' : Z, (z' : X) = t⁻¹ * z * t → mu z = lam z'}

/-- There are `s`-subgroups `Z ≤ E`, `Z ≤ Z(E)`, `Z ≠ 1`, such that every representation of `E` on
which `Z` acts by a nontrivial character has degree `≥ g`, and every nontrivial character of `Z` has
at least `c/g` conjugates. -/
def OrbitBoundL (l : ℕ) [Fact l.Prime] (X : Type) [Group X] (s c : ℕ) : Prop :=
  ∃ (Z E : Subgroup X) (g : ℕ), IsPGroup s E ∧ Z ≤ E ∧ Z ≠ ⊥ ∧
    (∀ z ∈ Z, ∀ x ∈ E, z * x = x * z) ∧
    (∀ (e : ℕ) (ρ : E →* GL (Fin e) (Fbar l)) (lam : Z →* (Fbar l)ˣ), 1 ≤ e → lam ≠ 1 →
      (∀ (z : Z) (x : E), (x : X) = z →
        (ρ x : Matrix (Fin e) (Fin e) (Fbar l)) = Matrix.scalar (Fin e) (lam z : Fbar l)) →
          g ≤ e) ∧
    ∀ lam : Z →* (Fbar l)ˣ, lam ≠ 1 → c ≤ g * (charOrbitL l Z E lam).ncard

/-- **Lemma 2.2 (Clifford orbit bound)** and the last step of **Lemma 2.4** (lines 2923-2931,
2947-2957). "As in 2.2, the preimage of Q has the form Ẑ × Q̂_r with Q̂_r ≅ Q. … d >= Σ_{μ' ∈ μ^H}
dim W_{μ'}."

One statement for both, (O) of Vol. II, VII.3 (`Lemma_VII3_O`) over `F̄_l`; 2.2 is the case `E = Z =
A`, `g = 1`. "r ∤ |Ẑ|" is the hypothesis on perfect central extensions, in the form of
`Ext_Multiplier`. -/
def LS_O : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (T : Type) [Group T] [Finite T] (s c d : ℕ), s.Prime → s ≠ l →
    commutator T = ⊤ →
    (∀ (X : Type) [Group X] [Finite X] (π : X →* T), commutator X = ⊤ → Function.Surjective π →
      π.ker ≤ center X → ¬ s ∣ Nat.card π.ker) →
    OrbitBoundL l T s c → EmbedsPGLp l T d → c ≤ d

/-- `OrbitBoundL` passes to overgroups. Not a sentence of the source; `OrbitBound_mono` over `F̄_l`.
-/
def LS_O_mono : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (X Y : Type) [Group X] [Group Y] [Finite Y] (j : X →* Y) (s c : ℕ),
    Function.Injective j → OrbitBoundL l X s c → OrbitBoundL l Y s c

/-- **Lemma 2.4 (Heisenberg bound)**, the degree of `W_μ` (lines 2947-2957). "Let Q <= T be an
r-group with Z(Q) = R …, Q/R … of order r^{2s}, and for every nontrivial μ ∈ Irr(R) the form (x,y) ↦
μ([x,y]) on Q/R nondegenerate. Let H <= N_T(Q) have all its orbits on Irr(R)∖{1} of length >= m. …
Then d >= m·r^s."

Differences: `R` is only central in `Q` and contains `[Q,Q]`, not equal to `Z(Q)`, and `R`, `Q/R`
need not be elementary abelian; `|Q/R| ≥ g²` replaces `|Q/R| = r^{2s}`. `H` is `N_T(Q) ∩ N_T(R)`.
With `Q = R`, `g = 1` this gives the input of Lemma 2.2. The bound follows with `LS_O`. -/
def LS_24 : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (T : Type) [Group T] [Finite T] (r m g : ℕ) (R Q : Subgroup T),
    r.Prime → r ≠ l → IsPGroup r Q → R ≤ Q → R ≠ ⊥ → (∀ z ∈ R, ∀ x ∈ Q, z * x = x * z) →
    (∀ x ∈ Q, ∀ y ∈ Q, x * y * x⁻¹ * y⁻¹ ∈ R) →
    (∀ x ∈ Q, x ∉ R → ∀ lam : R →* (Fbar l)ˣ, lam ≠ 1 →
      ∃ y ∈ Q, ∃ h : x * y * x⁻¹ * y⁻¹ ∈ R, lam ⟨_, h⟩ ≠ 1) →
    g ^ 2 ≤ R.relIndex Q →
    (∀ lam : R →* (Fbar l)ˣ, lam ≠ 1 → m ≤ (charOrbitL l R Q lam).ncard) →
      OrbitBoundL l T r (m * g)

/-- **Lemma 2.3 (subgroups)** (line 2933). "Let H <= T be a subgroup with H perfect and H/Z(H) = H̄
nonabelian simple. Then delta(T) >= delta(H̄)." `T` is any finite group that embeds in `PGL_d`. -/
def LS_23 : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (T S : Type) [Group T] [Finite T] [Group S] (H : Subgroup T) (d : ℕ),
    NonabSimple S → commutator H = ⊤ → Nonempty (H ⧸ center H ≃* S) → EmbedsPGLp l T d →
      ∃ d' ≤ d, HasIrredProjRep l S d'

/-- **Lemma 2.5 (rank lemma)** (line 2959). "Let E <= PGL_d(F̄_p) be elementary abelian of order
ℓ^k, with ℓ ≠ p prime. Then there is an integer s with 0 <= 2s <= k and ℓ^s(k - 2s + 1) <= d."

The further consequences for `k` are arithmetic. `d ≥ 1` is explicit. -/
def LS_25 : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (m k d : ℕ) (E : Subgroup (Matrix.ProjGenLinGroup (Fin d) (Fbar l))),
    m.Prime → m ≠ l → 1 ≤ d → (∀ x ∈ E, x ^ m = 1) → (∀ x ∈ E, ∀ y ∈ E, x * y = y * x) →
      Nat.card E = m ^ k → ∃ s, 2 * s ≤ k ∧ m ^ s * (k - 2 * s + 1) ≤ d

/-- **Lemma 2.6 (numerical criterion for (ii))** (line 2973). "If |T| < w^{D'} and Y >= w^k with
2k^2 + k >= D' (k > 0 real), then (ii) holds." -/
def LS_26 : Prop :=
  ∀ (t w D k Y : ℝ), 2 ≤ w → 0 < k → t < w ^ D → w ^ k ≤ Y → D ≤ 2 * k ^ 2 + k →
    t ≤ Y ^ (2 * Real.logb 2 Y + 1)

/-- The exponents of **2.8** (lines 2982-2987). For the Tits group 27, as for `²F₄(2)`. -/
def orderExp : LieTypeIndex → ℕ
  | .A n _ => (n + 1) ^ 2 - 1
  | .twistedA n _ => (n + 1) ^ 2
  | .B n _ | .C n _ => n * (2 * n + 1)
  | .D n _ => n * (2 * n - 1)
  | .twistedD n _ => n * (2 * n - 1) + 1
  | .E6 _ => 78
  | .twistedE6 _ => 79
  | .E7 _ => 133
  | .E8 _ => 248
  | .F4 _ => 52
  | .G2 _ => 14
  | .trialityD4 _ => 29
  | .suzuki _ => 5
  | .reeG2 _ => 7
  | .reeF4 _ | .tits => 27

/-- **Order bounds 2.8** (lines 2982-2987), for the numbers `lieOrder d`. The inequalities are
proved in `Item3/` (`textM_28`). -/
def LS_28 : Prop :=
  ∀ d : LieTypeIndex, d.InStandardRange → lieOrder d < d.fieldOrder ^ orderExp d

/-- **Prime bound 2.9** (lines 3005-3010), without the two trivial entries. -/
def LS_29 : Prop :=
  ∀ w i x : ℕ, 2 ≤ w → 2 ≤ i → x.Prime →
    (x ∣ w ^ i - 1 → x ≤ (w ^ i - 1) / (w - 1)) ∧
    (Even i → x ∣ w ^ i - 1 → x ≤ w ^ (i / 2) + 1) ∧
    (Odd i → x ∣ w ^ i + 1 → x ≤ max (w + 1) ((w ^ i + 1) / (w + 1)))

/-! ## 3. Classical groups -/

/-- **3.1, 3.2** `PSL_n(w)` (lines 3017-3030). "the H-orbits of β ≠ 0 are the cosets of the squares,
of length (w-1)/gcd(2,w-1)"; "H acts … transitively on nonzero vectors … d >= w^{n-1}-1".

For the matrix group `PSL_{n+1}(F)`, every finite field `F`. The link is `III_Link_A`. -/
def LS_A : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Field F] [Finite F] (r n : ℕ) [CharP F r], r.Prime → r ≠ l →
    1 ≤ n → OrbitBoundL l (Matrix.ProjectiveSpecialLinearGroup (Fin (n + 1)) F) r
      (if n = 1 then (Nat.card F - 1) / Nat.gcd 2 (Nat.card F - 1) else Nat.card F ^ n - 1)

/-- **3.3** `PSU_n(w)` (lines 3033-3056). "Lemma 2.4 gives d >= (w-1)w^{n-2}." Every `w`. -/
def LS_twistedA : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (d : ValidLieTypeIndex) (n : ℕ) (q : PrimePower),
    d.val = .twistedA n q → q.p ≠ l → OrbitBoundL l d.Group q.p ((q.card - 1) * q.card ^ (n - 1))

/-- **3.4** `PSp_{2n}(w)` (lines 3058-3061). "This gives SL_2(w^n) = Sp_2(w^n) <= Sp_{2n}(w), meeting the
centre in {±1}, so its image in T is PSL_2(w^n)."

`n ≥ 2`; for `w` even the name is `B n q`. The link is `Link_C`, `A_Link` (every `q`), and for `B n
q`, `q` even, `III_Link_B`, where `Ext_Orders` makes the embedding an isomorphism. -/
def LS_field : Prop :=
  Ext_Orders → ∀ (d : ValidLieTypeIndex) (n : ℕ) (q : PrimePower),
    (d.val = .C n q ∨ (d.val = .B n q ∧ (n = 2 ∨ q.p = 2))) →
      ∃ (E : Type) (_ : Field E) (_ : Finite E), Nat.card E = q.card ^ n ∧
        ∃ j : Matrix.ProjectiveSpecialLinearGroup (Fin 2) E →* d.Group, Function.Injective j

/-- **3.5** (lines 3067-3076), the group `A`: "A is abelian, A ≅ (U,+)", `dim U = m-2`, for
`Ω_{2n+1}(w)`, `w` odd, and `PΩ⁺_{2n}(w)`. In section 5 it is used with Lemma 2.5 for `O_7(3)` and
`O_8^+(2)`. -/
def LS_radical : Prop :=
  Ext_Quasisimple → ∀ (d : ValidLieTypeIndex) (n m : ℕ) (q : PrimePower),
    (d.val = .B n q ∧ q.p ≠ 2 ∧ 3 ≤ n ∧ m = 2 * n - 1 ∨ d.val = .D n q ∧ m = 2 * n - 2) →
      ∃ A : Subgroup d.Group, (∀ x ∈ A, x ^ q.p = 1) ∧ (∀ x ∈ A, ∀ y ∈ A, x * y = y * x) ∧
        Nat.card A = q.card ^ m

/-- **3.5**, the bounds for `B_n` (`w` odd), `D_n`, `²D_n` (lines 3082-3085).

Difference: the source's bounds are `(w^{2n-2} - w^{n-1})/4`, `(w^{2n-3} - w^{n-2})/c_w`,
`(w^{2n-3} - w^{n-1})/c_w`, from Witt's theorem and the vector counts. Here `w^{2n-3}`, `w^{2n-4}`,
`w^{2n-4}`, from the highest root: there are `2n-3`, resp. `2n-4` pairs of roots with sum `θ`. For
`w` even all roots of `D_n` have the same length, so the structure constants are `±1`. -/
def LS_BD : Prop :=
  Ext_Quasisimple → ∀ (l : ℕ) [Fact l.Prime] (d : ValidLieTypeIndex) (n : ℕ) (q : PrimePower),
    q.p ≠ l →
    (d.val = .B n q → q.p ≠ 2 → 3 ≤ n → OrbitBoundL l d.Group q.p (q.card ^ (2 * n - 3))) ∧
    (d.val = .D n q ∨ d.val = .twistedD n q → OrbitBoundL l d.Group q.p (q.card ^ (2 * n - 4)))

/-! ## 4. Exceptional groups -/

/-- **4.2, 4.3, 4.5, 4.6** (lines 3126-3167): `F₄`, `E₆`, `E₇`, `E₈`, every `w`.

Difference: the source uses the subgroups `Spin_9`, `Spin_10^+`, `Spin_12^+`, `Spin_16^+` and gets
`(w^6-w^3)/4`, `(w^7-w^3)/c_w`, `(w^9-w^4)/c_w`, `(w^13-w^6)/c_w`. The bounds here, from the highest
root, are larger for `w` odd. For `F₄(w)`, `w` even, the source has `(w^5-w^2)/2` from `Spin_8^+`;
here `w^4`, because of the 7 pairs of roots with sum `θ` the 3 pairs of short roots commute, and the
4 pairs of long roots are left. -/
def LS_exc : Prop :=
  Ext_Quasisimple → ∀ (l : ℕ) [Fact l.Prime] (d : ValidLieTypeIndex) (q : PrimePower), q.p ≠ l →
    (d.val = .F4 q → OrbitBoundL l d.Group q.p (q.card ^ (if q.p = 2 then 4 else 7))) ∧
    (d.val = .E6 q → OrbitBoundL l d.Group q.p (q.card ^ 10)) ∧
    (d.val = .E7 q → OrbitBoundL l d.Group q.p (q.card ^ 16)) ∧
    (d.val = .E8 q → OrbitBoundL l d.Group q.p (q.card ^ 28))

/-- **4.7** `²B₂(w)` (lines 3169-3177). "the action is transitive on Z(U)∖0, hence on its nontrivial
characters … d >= w-1." The group `Z(U)` and the torus are `Ext_SuzukiCentre`. `w = 8` is included;
there only the multiplier fails. -/
def LS_suzuki : Prop :=
  Ext_SuzukiCentre → ∀ (l : ℕ) [Fact l.Prime] (d : ValidLieTypeIndex) (m : ℕ), l ≠ 2 →
    d.val = .suzuki m → OrbitBoundL l d.Group 2 (2 ^ (2 * m + 1) - 1)

/-! ## 5. Small groups -/

/-- **Section 5**, the groups with "Lemma 2.1 gives d >= 2, so Y >= 7" (lines 3203-3209): "A_5, A_6,
L_2(7), L_3(4), A_8, U_4(2), G_2(2)' ≅ U_3(3)". "P(T) <= 7 in every case", `|T| ≤ 25920`.

Stated for every simple group with these two properties. -/
def LS_small : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (T : Type) [Group T] (e : ℕ), NonabSimple T →
    (∀ x : ℕ, x.Prime → x ∣ Nat.card T → x ≤ 7) → Nat.card T ≤ 25920 → EmbedsPGLp l T e →
      LSGood (Nat.card T) (2 * e + 3)

/-- **Section 5, U_4(3)** (line 3210). "The radical of P_2 is Herm_2(F_9) = 3^4, elementary abelian,
inside U_4(3)." Stated for `PSU_4(w)`, every `w`. -/
def LS_U4 : Prop :=
  ∀ (d : ValidLieTypeIndex) (q : PrimePower), d.val = .twistedA 3 q →
    ∃ A : Subgroup d.Group, (∀ x ∈ A, x ^ q.p = 1) ∧ (∀ x ∈ A, ∀ y ∈ A, x * y = y * x) ∧
      Nat.card A = q.card ^ 4

/-- **Section 5, U_6(2)** (line 3213). "It contains SU_5(2) = PSU_5(2), which … meets Z(SU_6(2))
trivially." -/
def LS_U6 : Prop :=
  ∀ (d d' : ValidLieTypeIndex) (q : PrimePower), q.card = 2 → d.val = .twistedA 5 q →
    d'.val = .twistedA 4 q → ∃ j : d'.Group →* d.Group, Function.Injective j

/-- **Section 5, Sz(8)** (lines 3232-3242). "So one orbit of length 7 occurs and d >= 7." The
multiplier has order 4, so Lemma 2.2 does not apply. -/
def LS_Sz8 : Prop :=
  Ext_SuzukiCentre → ∀ (l : ℕ) [Fact l.Prime] (d : ValidLieTypeIndex) (e : ℕ), l ≠ 2 →
    d.val = .suzuki 1 → EmbedsPGLp l d.Group e → 7 ≤ e

/-! ## The table of lower bounds, and Lemma LS -/

/-- A lower bound for `delta(T)`, type by type: sections 3, 4, 5, with the changes named in the head
of this file. The exceptions, in the order of the table: `L_3(4)`: 2; `U_4(2)`: 2, `U_4(3)`: 5,
`U_6(2)`: 8; `O_7(3)`: 6, by Lemma 2.5 for a group `3^5` (the source gets 26 from `Ω_6^+(3)`);
`O_8^+(2)`: 7; `G_2(4)`: 12; `F_4(2)`: 15; `Sz(8)`: 7. For `²E₆` the subgroup `Spin_10^-` is used,
as in the source, for `F₄(2)` the subgroup `Sp_8(2)`, for the Tits group `L_3(3)` or `L_2(25)`. -/
def degLow : LieTypeIndex → ℕ
  | .A n q => if n = 1 then (q.card - 1) / Nat.gcd 2 (q.card - 1)
      else if n = 2 ∧ q.card = 4 then 2 else q.card ^ n - 1
  | .twistedA n q => if n = 3 ∧ q.card = 2 then 2 else if n = 3 ∧ q.card = 3 then 5
      else if n = 5 ∧ q.card = 2 then 8 else (q.card - 1) * q.card ^ (n - 1)
  | .B n q => if n = 2 ∨ q.p = 2 then (q.card ^ n - 1) / Nat.gcd 2 (q.card - 1)
      else if n = 3 ∧ q.card = 3 then 6 else q.card ^ (2 * n - 3)
  | .C n q => (q.card ^ n - 1) / 2
  | .D n q => if n = 4 ∧ q.card = 2 then 7 else q.card ^ (2 * n - 4)
  | .twistedD n q => q.card ^ (2 * n - 4)
  | .G2 q => if q.card = 4 then 12 else q.card ^ 2 - 1
  | .F4 q => if q.p ≠ 2 then q.card ^ 7 else if q.card = 2 then 15 else q.card ^ 4
  | .E6 q => q.card ^ 10
  | .twistedE6 q => q.card ^ 6
  | .E7 q => q.card ^ 16
  | .E8 q => q.card ^ 28
  | .trialityD4 q => q.card ^ 3 * (q.card ^ 2 - 1)
  | .suzuki m => if m = 1 then 7 else 2 ^ (2 * m + 1) - 1
  | .reeG2 m => 3 ^ (2 * m + 1) * (3 ^ (2 * m + 1) - 1)
  | .reeF4 m => (2 ^ (2 * m + 1)) ^ 2 - 1
  | .tits => 8

/-- **Sections 3 to 5, the bounds**: `delta(T) ≥ degLow`. From `LS_O` with `Ext_Multiplier`, or,
when the multiplier is exceptional or a subgroup is used, from `LS_23` (with `Ext_Containments` for
`G₂`, `F₄(2)`, `²E₆`, `²F₄`, Tits), `LS_25`, `LS_Sz8`; `³D₄`, `²G₂` from `Ext_LandazuriSeitz`. -/
def LS_degree : Prop :=
  Ext_Orders → Ext_Simple → Ext_Quasisimple → Ext_Multiplier → Ext_Containments →
    Ext_LandazuriSeitz → Ext_SuzukiCentre →
      ∀ (l : ℕ) [Fact l.Prime] (d : ValidLieTypeIndex) (e : ℕ), l ≠ 2 →
        l ≠ d.val.characteristic → EmbedsPGLp l d.Group e → degLow d.val ≤ e

/-- **Sections 3 to 5, the verifications of (i) and (ii)**, for the numbers. "Each section verifies
(i) and (ii)" (line 3265). With `LS_26`, `LS_28`, `LS_29`; the values of Table 2.7 for the small
groups. -/
def LS_num : Prop := ∀ d : LieTypeIndex, d.Valid → LSGood (lieOrder d) (2 * degLow d + 3)

/-- **Lemma LS (i), (ii)** (lines 2891-2893), Theorem 6.1 (line 3255). "Let p ≠ r be an odd prime,
suppose that T has a nontrivial irreducible projective representation of degree d over F̄_p, and put
Y = 2d+3. Then (i) every prime divisor of |T| is <= Y, and (ii) |T| <= Y^{2 log_2 Y + 1}." It
contains (LS*) of TEXT L (line 2839). -/
def Lemma_LS : Prop :=
  Ext_Orders → Ext_Simple → Ext_Quasisimple → Ext_Multiplier → Ext_Containments →
    Ext_LandazuriSeitz → Ext_SuzukiCentre →
      ∀ (l : ℕ) [Fact l.Prime] (d : ValidLieTypeIndex) (e : ℕ), l ≠ 2 →
        l ≠ d.val.characteristic → HasIrredProjRep l d.Group e →
          LSGood (Nat.card d.Group) (2 * e + 3)

/-- **Lemma LS (iii)** (line 2894) with its proof in section 7 (line 3289), and (O) of TEXT L (line
2832), for the numbers. "|Out T| <= 12 log_2|T|"; "Every prime divisor of |Out T| is <= log_2|T|.
This is stronger than (iii) asks." -/
def LS_iii : Prop :=
  ∀ d : LieTypeIndex, d.InStandardRange →
    (lieOut d : ℝ) ≤ 12 * Real.logb 2 (lieOrder d) ∧
      ∀ x : ℕ, x.Prime → x ∣ lieOut d → (x : ℝ) ≤ Real.logb 2 (lieOrder d)

end Kourovka.Blueprint
