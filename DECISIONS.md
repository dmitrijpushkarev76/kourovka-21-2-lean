# Where the Lean proofs differ from the paper

The statements in `KourovkaLean/Blueprint/` and in the files `Statements.lean` of `KourovkaLean/Item1/` to
`Item4/` follow the paper; each file names the lines. The proofs often take a shorter or a different way. This
file lists the differences, part by part. "The source" is the paper.

**"Not checked in Lean"** marks an argument of the paper that was replaced: Lean proves the same conclusion
in another way, so it says nothing about the argument itself.

## Item 1: TEXT I, Lemmas 1 and 2; Vol. II, Part III, L2
1. **TEXT I, Lemma 1.** An induction on |H| replaces the Hall subgroup for the three primes. The sum over the
   partition of the Frobenius group is the source's. It is taken on any nontrivial abelian normal r-subgroup
   instead of Omega_1(Z(F(H))).
2. **Part III, L2** is the same statement and is taken from Lemma 1. The source's own argument, through (FC), is
   **not** checked in Lean.
3. **TEXT I, Lemma 2.** Lemma 1 is applied to the solvable group `K<y>`, y of order c, instead of a Hall subgroup
   of K and an element of its normalizer.

## Item 2: Lemma VII.2
1. **Step 2.** The source goes through composition factors. The Lean proof takes one invariant
   subspace W: G is trivial on W and on V/W by minimality of d, so the image of G is abelian, so
   G is trivial because it is perfect. Same idea, fewer steps.
2. **Step 3.** The source uses transitivity on the homogeneous components and c >= 5 to see that
   S_c acts faithfully on the sum-zero vectors. The Lean proof uses that the sum-zero module has
   degree < d, so G is trivial on it; in characteristic 2 this makes every g act on the components
   with square 1, and G is perfect. No bound on c is needed.
3. **Step 4.** E is a normal subgroup of G inside N_0, of least order among the non-central ones.
   So Sylow subgroups, the prime r, and "E/Z elementary abelian" are not needed: only that [E,E] is
   central and |E| is odd. The bound is |E/Z| <= d^2, because representatives of E/Z are
   eigenvectors of conjugation with distinct characters, so they are independent.
4. **Steps 6 and 7.** Another argument, without coordinates. Take an irreducible module X for operators W(u) with
   W(u)W(v) = gamma(u,v) W(uv), u in E/Z. By Burnside's theorem and independence (dim X)^2 = |E/Z|,
   so dim X <= d. The operator J with J W(u) J^-1 = W(u^-1) can be scaled to J^2 = 1, and J != 1, so
   0 != X_0 = ker(J-1) != X. A finite cover of G acts on X, X_0 and X/X_0, the last two of degree
   < d. By minimality of d, a subgroup still mapping onto T is trivial on X_0 and X/X_0, so its
   commutator subgroup is trivial on X and still maps onto T. Hence G acts trivially on E/Z, which
   step 5 excludes. This needs neither a symplectic basis, nor the function model, nor
   quasisimplicity of Sp, nor dim X_0 = (r^a+1)/2, nor the exclusion of (a,r) = (1,3).
   So the explicit formulas of step 6 are **not** checked in Lean.

## Item 3: the numerical inequalities of TEXT C 5.1 to 5.3, of Supplement H' and of TEXT M 2.8
1. Each numerical claim is its own `Prop`; `Item3/Main.lean` collects the proofs.
2. The rows of the table are proved for all w (any integer, not only prime powers) and all ranks.
   The source argues by monotonicity in ln w; the Lean proof uses the tangent bound
   ln log_2 w <= ln log_2 3 + (ln w - ln 3)/ln 3 instead, which gives a linear inequality in ln w.
   The rows with exponent 2.25 follow from those with 2.4, except A_4(2), which is proved directly.
3. (iii), type A: for e = ord_p(W) >= 2 one bound (W^e-1)_p <= (w+1)^(e-1) replaces the case
   distinctions ec <= l, ec = l+1, e = 2, e >= 3 of the source.
4. Finite tables (cyclotomic exponents, extra p-powers) are checked by kernel evaluation
   (`decide +kernel`). This adds no axiom.

## Item 4, TEXT I (3.1) and (3.2)
1. S is any finite group with the facts of section 1 (`SFacts`). For the groups of the source they are proved
   in `TrackE/ISFacts.lean`.
2. Zsigmondy (E2), "fixed-point-free p-groups, p odd, are cyclic" (E3) and existence of Hall
   subgroups are proved in `Lib/`, not assumed.
3. Conjugacy of Hall subgroups is avoided: the Hall {p,s,x}-subgroup is taken in the solvable group
   `K<y>`, y of order x, and intersected with K. Only existence is used.
4. The case split is by a normal abelian subgroup inside K (p-group or s-group) instead of F(H).
5. Part (a): the Brauer-character formula is replaced by a count of weights. Z(U) acts on
   V (x) F_p-bar; its weights are permuted by g with periods divisible by x, and by Frobenius with
   periods divisible by ord_s(p). So x ord_s(p) divides their number, which is at most dim V. The
   resulting bound dim V >= x ord_s(p) is the one the source needs.
6. Part (b): the Hall-Higman step is proved only for a Sylow p-subgroup of order p, which is the
   case used.

## Item 4, TEXT L, Prop. 2.4
1. Q is minimal by order among the non-central normal subgroups inside N; it is then an r-group.
2. Case Q abelian: the T-set is the set of cosets of the image of the stabilizer of one weight.
   Transitivity on all components is not needed.
3. Case Q nonabelian: r^m' <= dim W comes from |Q/Z(Q)| <= (dim W)^2 (independence of coset
   representatives), as in Lemma VII.2, instead of the count of eigencharacters of A'.
4. Symplectic bases and |Sp(2m,r)| are proved by one counting induction (`Lib/Symplectic.lean`).

## Main Theorem
1. `Blueprint/Families.lean` splits the groups of Lie type by the part of the text that treats them.
   `coverage` in `Top/Assembly.lean` proves that every valid index is in the range of its part.
2. Lemma I.4, case r != p, f >= 2: any subgroup of order p^2 of a Sylow p-subgroup is used (it has
   exponent p), instead of one generated by a central and another element.
3. Lemma I.6: the source applies Thompson to N = T or T x T'. The Lean proof applies it to T alone:
   if C_G(T) != 1, every element of T commutes with an involution of C_G(T).
4. Lemma I.5: conjugates are counted by the map (u,n) -> S, not through the partition.
5. Burnside's p^a q^b theorem is proved in TauCeti. It gives solvability of the graph part of Out(T).
6. Part III: the source's table is for characteristic 2 and has no row for 2G2. `topM (.reeG2 _)` is 3, because
   |2G2(Q)|_3 = Q^3. Part III uses the table only in characteristic 2; proofs of Volume I use `topM` in odd
   characteristic too (`Lie_charPart`).
7. Part III, 8b: the inequality |T| > |T|_2^2 (`III_order_gt_sq`) replaces Steinberg's count of
   unipotent elements, so `Ext_UnipotentCount` is not used there.
8. Lemma I.7 (Tits group). The written proof uses the root subgroups of the connected centralizer C of
    an element s of order 13. They are not on the list. Replacement (`TrackA/TitsI7.lean`), with F the
    Steinberg map of TauCeti's model, F^2 = Frob_2:
    - C is connected reductive, s lies in every maximal torus T of C, and T is maximal in the whole
      group H (`Ext_ConnectedCentralizers`).
    - The Weyl group W is finite: C_H(T0) = T0 by `Ext_UnipotentCount`, and N(T0) permutes the weights.
    - The rank is at most 4: the count of F^5-stable tori and |2F4(32)| (`Ext_Orders`,
      `Ext_Quasisimple`); (sqrt 32 - 1)^5 > 992.03.
    - |T^F| = |det(A-1)| <= (1+sqrt 2)^4 < 34 (`Ext_TorusOrder`), odd and divisible by 13, so 13.
    - The torus count of C gives (|C^F|_2)^2 = |C^F|/13, so |C^F| = 13.
    So `Ext_StableBorel` is not needed.

## Vol. II, Parts VI and VII
1. **Theorem A3.** The second prime comes from Zsigmondy with base q = 2^f and the odd exponent n (Sp) or
   n-1 (Omega^+), so the special case u' = 7 for Sp_6(4) and Omega^+_8(4) is not needed.
2. **Socle.** That G/K embeds in Aut T is proved for any finite group with nonabelian simple socle.
3. **Lemma VII.1, (K-).** No chief factor is used: B is normal in G, inside K, maximal with r not
   dividing |B|, and V/B is a nontrivial normal r-subgroup of G/B inside K/B.
4. **Lemma VII.4, lower bound.** Phi_m(q)/q^phi(m) is a Moebius product, compared with the
   product of the factors 1 - 2^-i, which is greater than 0.288 (`half_prod_gt` in `TrackC/Cyclo.lean`). **Upper bound.** |Inndiag T| < Q^(h max(9,2h+1)) and |Out T| <= 6bh for all types.
   **Range.** With M < 2^T, T = 2k+j+4, k = [log2 n], j = [log2 f], (**) is an integer inequality,
   refuted by induction; no derivatives.
5. **Proposition 5.** The source's inequality on 3-parts is replaced by 2^u <= u!/2 <= |S|, which leaves
   12 pairs (n,f); in 11 of them some prime z <= k does not divide |S|, the last is Sp_12(2), as in the
   source.
6. **Propositions 6 and 7.** The case lists are checked by kernel evaluation (`decide +kernel`): 27
   orders, resp. all odd Q <= 289 and h <= 5. In the table r^k is compared with 1 modulo one prime of P.

## Vol. II, Part II and the Tits group
1. **1.4.** `exists_normal_coprime` and the Frattini step replace the Hall {r,t}-subgroup.
2. **K = 1, n = 5 to 9, 11, 12.** One lemma for all n: a normal subgroup of order r^k inside K needs
   r^k = 1 mod p for every p not adjacent to r. Left are 3^5 (n = 12) and 2^3, 2^6 (n = 9). For 3^5 and
   2^3 an element of order 7, resp. 5, centralizes V by counting fixed points; GL(5,3) and GL(3,2) are
   not used.
3. **n = 9.** Counts by cycle type (Mathlib). Index 3: Burnside's fusion theorem is not used; SL(2,3) is
   replaced by an explicit word.
4. **2.2.** If p factors are permuted, an odd prime divisor s of |U| contradicts the bound for v_s(n!).
   **2.3.** 2.2 is applied to one minimal normal subgroup at a time.
5. **n = 10.** 5 does not divide |K| is proved first; the Hall subgroup of order 175 is not used. |C(T)| is
   a power of 3, so C(T) = 1.
6. **I.10 and the identification for n = 10** come from one kernel check over the Lie types.
7. **5.1.** Chief factors of G (not of G_0), by induction on normal subgroups of H. Only the powers x^(i^2)
   are used: they give (p-1)/2 distinct eigenvalues. The bound for v_s(n!/p!) comes from Legendre's
   digit formula, with a kernel check for n <= 29.
8. **5.2.** A count replaces the Frattini step: x -> phi(x) is injective on elements of order p, so
   n!/(n-p)! <= m!/(m-p)! and m = n.
9. **4.2** computes multiplicities of cyclotomic factors in Z[X]. **4.4, n >= 300:** a tangent line bound
   for the logarithm, no derivatives. **4.5 to 4.8:** kernel checks over all types replace the case
   lists; Bertrand's postulate for n >= 142 in 4.8.
10. **I.7.** The route is described above. Additions: the count is used in the form "the sum of
   |T^F| over the F-stable maximal tori is |H^F|"; C(T_0) = T_0 needs a generic element of T_0 and the
   Jordan decomposition of elements of finite order. The source's own argument, through the positive
   roots of C, is **not** checked in Lean.

## Vol. II, Part III
1. **L3.** A normal r-subgroup of the Hall {2,u}-subgroup H replaces F(H). **L4.** One component of a
   minimal normal subgroup is compared with its image under x. **L5** uses |A/B| = 1 mod u.
2. **Links B and D.** TauCeti's ambient group is the group of points of the largest Hopf ideal over Z
   killed by the root subgroups. The stabilizer of the span of the creation and annihilation
   operators is such a Hopf ideal, so only root elements have to be checked. v^2 is the quadratic
   form. For 2D the F_q-space is the set of vectors fixed by the twisted Frobenius map, and "no
   totally singular subspace of dimension n" is linear algebra, without Witt's theorem.
3. **Centralizers.** PSL, PSU: joint eigenvalues and an injective character, no torus. B, D, 2D: the factor
   2 is removed by a Dickson-invariant formula and a free action on flags; the type of a form is the sign
   of its Gauss sum. Witt's theorem is not used.
4. **L6, L7, Lemma N, 5.1 to 5.3, 4a to 4c, III.6.** The estimates are proved with other, uniform bounds,
   and the finite case lists are kernel checks over the Lie types. 5.2: the two largest exponents h1 > h2 of S
   and H1 > H2 of T, over the fields of orders 2^f and 2^a, satisfy f h1 = a H1 and f h2 = a H2, so
   h1 H2 = h2 H1. 4a uses (N+1)!^2 >= 2^(5N) instead of Stirling.
5. **Proposition 1.** |K| is odd because ord_u(2) divides v_2|K|. **III.6.** One auxiliary prime and L5
   replace L2 and F(G/M).
6. **8b.** The bounds on T come from h1 H2 = h2 H1, as in 5.2, and from a comparison of 2-parts: with
   `|S|_2 = 2^(fM)`, `|T|_2 = 2^(aM')` and `|K|_2 >= 2^(f h1)` one gets `aM' + f h1 <= fM`. For Omega^+ and
   `T = PSL_{n-1}(q^2)`: `|T|_2 <= |GL_m(z)|_2` for an odd prime z dividing |K|. Sp_8(2) and the Tits group are separate.
   `III_i` needs neither `Ext_CFSG` nor `Ext_Out`.

## Vol. II, Lemma VII.3
1. **(O).** The preimage of T is the fibre product SL_d x_{PGL_d} T; T^ is a smallest subgroup mapping onto
   T. The section of E comes from Schur-Zassenhaus.
2. **Highest root.** One lemma about a Chevalley datum covers E8, E7, E6, F4, D and B. The torus factor
   (Q-1)/2 is not used: Q^(number of root pairs) is enough (28, 16, 10, 7, 2l-4, 2l-3 pairs). So the
   source's argument for the orthogonal groups (unipotent radical W, Witt's theorem, spinor norms) is
   **not** checked in Lean.
3. **2D, 2E6.** Root pairs fixed by the graph map give Q, exchanged pairs give Q^2. Nondegeneracy comes
   from the structure constants +-1, +-2.
4. **Type B.** TauCeti has no Chevalley datum for its spin carrier. It is built in `KourovkaLean/TrackC/DatumB.lean`.
5. **3D4, 2G2.** The source proves the bounds itself (Vol. II, lines 1295 and 1305). Lean uses
   `Ext_LandazuriSeitz` instead, which the source quotes only in Vol. I. Its part for 2G2 is proved in
   `Proved/ReeDegree.lean`, its part for 3D4 is assumed. So the source's argument is **not** checked in Lean, and
   for 3D4 Lean assumes more than the source does here.
6. **PSp.** The class of a symmetric form is counted by first rows.
7. **PSU.** Direct matrices in SU_{l+1}(Q). Only the lower bound Q^(l-1) for the degree of representations
   of E is proved, by counting eigenvectors. In the basis used the torus elements are
   diag(t, t^-1, 1, ..., 1, t^Q, t^-Q) for l >= 3; the source's elements belong to another basis.

## Vol. I, Part T1 and TEXTS A, B, C (statements)
1. **TEXT B, 3b** is replaced by the argument of TEXT C for n = 4 (`PSL_32`), which holds for every odd q.
   Gorenstein-Walter and Brauer-Suzuki are not used, and 3b is **not** checked in Lean.
2. **Counting lemmas.** The counts `T1_3`, `A_33`, `A_unipotent` are proved. `Theorem_A` does not use the last
   two: no group on the list has order |S|/2, |S|/3 or |S|/4 (`noSimple` in `KourovkaLean/TrackD/ASame.lean`).

## Vol. I, TEXTS D, F, H and SFacts (statements)
1. **Two statements have another form than in the source.**
   - `Socle_dvd` assumes that every name of T on the list has characteristic p, not only one name d of T. To
     derive this from one name, one would need that no group has two names in different characteristics.
   - Section 3 of TEXT D is split into `D_32` (3.2, 3.3) and `D_35` (3.4, 3.5), because `D_41` to `D_43`
     need only the first part.
2. Exact centralizer orders are replaced by "divides" and by nonadjacency. Lang-Steinberg and the
   coinvariants of the kernel of Spin -> SO are replaced by the spinor norm.

## Vol. II, Part VIII; Vol. I, Part T1 and TEXT B (proofs)
1. **T1, Lemma 3** is proved by another count: one class of elements of order 4 with |C_S(w)| <= (q+1)^2/d.
   The source's counts of regular unipotent and semisimple elements are **not** checked in Lean.
2. **T1, Lemma 2.** The field is F[X]/(chi); y^dagger = y^(q^3) is checked on generators. N = C is excluded
   by transfer. **Proposition 9.** (C): kernel check for q = 3, 5, 7. (D): the bound (10) is replaced by
   |Inndiag T|^3 u^6 <= u^(8N).
3. **Part VIII, G not solvable.** A minimal normal V and C(V) replace F(G).
4. **TEXT B, 4 (r = 2).** Small groups by one kernel check over the Lie types with |T|_2 <= 2^10.
   **5.** The case lists A to D are replaced by the equation 2N = cJ, with J the largest exponent of T
   (max D in the source) and c = 4, 3 or 2.
5. **TEXT B, section 2, and TEXT C, (3.1)** (`PSL_31`). No single chief factor is chosen; ord divides v_p|K|.

## Vol. II, Parts IV and V (statements)
1. **Springer's theorem and the roots of C(s)** are not on the list. They are replaced by a count: the
   F-stable maximal tori of C = C_X(x) are those of X that contain x; there are (|C^F|_p)^2 of them, and the sum of |T^F| over them is |C^F|. If all these |T^F| are one odd number M,
   then |C^F| = M. So the source's arguments through regular elements and roots are **not** checked in
   Lean.
2. **|T^F|.** For G2, 3D4, F4, E8, and for E6 (e = 9), 2E6 (e = 18) it follows from phi(e) = rank; for 2F4
   from the integral polynomial. For E6 and 2E6 with e = 12 and for E7 one needs that F acts as q w, w in
   the Weyl group. This is **not** on the list; it is proved (`V_torus_order`, `weyl_step_...`):
   - n = g^-1 F(g) normalizes T_0 and permutes the weights of TauCeti's representation (27, 54 = 27+27*
     with both summands preserved, 56).
   - T_0 is (k^*)^n through `weightTorus`, and |T^F| = |det(M-1)| for an explicit integer matrix M. This
     avoids comparing two character groups.
   - In W(E6), Phi12 occurs only with Phi3; in W(E7), Phi18 only with Phi2 and Phi7 only with Phi1. (A computer
     enumeration of both groups agrees; the Lean proof does not use it.)
   - E7 without enumeration: with Phi18 Phi1, -w^9 would be a reflection in a weight, which does not
     permute the 56 weights.
3. **6.1** is stated for every k dividing |Out T|, not only k <= 6.

## Vol. I, symplectic and orthogonal groups (links and centralizers, proofs)
1. **Link for q odd.** det and spinor norm have abelian targets, so both are trivial on the derived group of
   the fixed points. 2D: the space is {X : tau X = -X}; no totally singular subspace of dimension n, by
   linear algebra. `Quad_count`, `Quad_type`: induction by splitting off a hyperbolic plane.
2. **Centralizers.** Eigenvalues over the algebraic closure replace irreducible modules and the field
   F_{q^e}. The type of [V,x] comes from the number of singular vectors modulo u. The factor q -+ 1 comes
   from a free action on the vectors with Q(v) = 1.
3. **Nonadjacency to 2.** The spinor norm of -1 on a subspace is computed in an orthogonal basis. Lang's
   theorem is not used, so the source's argument through (E5) of TEXT F is **not** checked in Lean.
4. **TEXT I, (1.3), no element of order p^2 x.** (w-1)^3 = 0 on V.

## Vol. I, TEXTS H, F, D (proofs)
1. **H 3 to 5, F (4.1) to (4.3)** have one proof for all four families. The integrality of 2N/E is replaced
   by the equation 2aN + 2b = c aE. **H 6 (d), F (5.3):** one more exponent e with E/2 < e < E decides every
   type except T = PSL(n,q^2) in F, which is excluded by its order, as in the source. The source's exponents and
   its tests with the primes of index 2n-2 and n are **not** checked in Lean.
2. **D 3.2.** A Sylow subgroup and Lemma F replace the bound for GL(k,r). **D 3.3.** The congruence is used
   for the whole w-part of |K|.
3. **D 5.** Read off from 2N = cE, c in {1,2,3,4}. **D 6.4, D 8.** Kernel checks over the types with
   |T|_2 <= 2^12 and over the 26 sporadic groups. **D 7.** 2^n <= (n+1) (n!)_2.
4. **H, Step 5** uses the bounds of TEXT C with the exponent 2.4 instead of 2.25. The inequalities of Supplement H'
   are proved (`suppH`), but no other proof uses them. The bound for |S| is proved again in `h_order`
   (`TrackE/HNum.lean`).

## Vol. I, TEXTS A and C (proofs)
1. **C (4.0).** One unipotent element fixed by the Steinberg map and the p-power map is exhibited, instead of
   the group of the same type over the smaller field.
2. **C 5.3 (i), (ii), rank 1 and 2.** The torus of order Q^2+Q+1 through `III_centralizers_A`; elements of
   PSL_3 from SL_2 by Dickson; explicit elements of PSU_3. **C 5.2:** kernel check. **C 6:** one extra
   exponent per type decides, and 2N/E is treated as in TEXT H.
3. **A 1.5.** |N(C):C| = 4 by Sylow counting, not by the explicit semilinear element. **A 4.1 to 4.4** are
   proved for index 2, 3 and 4 and every odd q, so `Theorem_A` does not use 3.2 and 3.3.
4. **A 3.2, 3.3.** Proved by other counts: one class of regular unipotent elements, and a larger family of
   semisimple elements with a weaker bound. `A_unipotent` is proved, nothing depends on it.

## Vol. II, Part IV (proofs)
1. **The torus link and the count** are proved in Lean. The image of TauCeti's split torus lies in a maximal
   torus (generic element) and equals it by counting n-torsion. The rank bound comes from the average of
   |T^F| over the field of q^10 (F^15 for 2F4); for 3D4 and 2E6 from the self-centralizing weight torus.
   |T^F| comes from the integer matrix of `Ext_TorusOrder`. For 2F4 an integral quartic is used.
   **Springer's theorem and the roots of C(s) are not used, and the source's arguments with them are not
   checked in Lean.**
2. **Sections 3 to 5.** `IV_345_count` is not used. The count of pi-elements gives |G:T| <= 3 (4 for Sp_4);
   k = 3 for PSL_3, PSU_3 is excluded with the 2-elements; the rest by one identification lemma. So the
   source's proportions of regular semisimple elements are **not** checked in Lean.
3. **1.3 (b)** goes through Z(A) and an averaging identity. **(3')** is proved from CFSG and the orders.
4. **6.1** is proved for every k dividing |Out T|. Zsigmondy for base 2 is proved where it is needed.
5. **PSL_3(4).** No element of order 6, by linear algebra. **IV.9.** GL(3,3) is not used.

## Vol. I, TEXTS E and G (statements)
1. **Roots of C(s), q odd.** As for q even, with "p does not divide |T^F|" instead of "|T^F| is odd": from
   |C^F| = P (|C^F|_p)^2 one gets |C^F|_p = 1, so C has one stable maximal torus and |C^F| = P. The
   source's argument in TEXT G, Lemma A (roots of C and the action of F on them, `Ext_ReflectionStabilizer`)
   is **not** checked in Lean.
2. **Which P.** In W(F4), W(E6), W(E7), W(E8) each class e occurs with one characteristic polynomial only, the
   one in `gTorus`. For E7 with e = 14, 9 one needs the lemma on the 56
   weights from the proof of `V_torus_order`, applied to -w.
3. **TEXT E, 1.2.** C^F = T^F for the only stable maximal torus T containing x, and uniqueness gives the
   normalizer; the source uses that C is a torus.
4. PSL^+-(5,q) and PSL^+-(7,q) of TEXT E are left out; they are in `fam_C`. The source's separate argument
   for them is **not** checked in Lean.

## Vol. I, Statement M (statements)
1. **TEXT M.** Other intermediate degree bounds than the source: the Heisenberg group of the highest root for
   B, D, 2D, E6, E7, E8, F4, and 2E6 through 2D5. They suffice for (i), (ii), which are stated as in the
   source. For F4 (w even) and 2E6 the plain Lemma 2.6 is not enough; the factor
   2 in Y is needed. O7(3): 3^5 and the rank lemma instead of Omega_6^+(3).
2. **C_G(V) <= K** is `I_35`; the open hypothesis of `textL_24` disappears in `L_24`.
3. **3.2 (g).** The source reads off from the output of `surv2.py` that 61, resp. 73, exceeds |Out T|.
   `Computation_survivors` does not contain this. It is proved separately (`M_g_num`, `M_g`): |T| divides |S|
   gives an exponent a < 61, and then `J_43` applies.

## Vol. II, Part V (proofs)
1. **|T^F|** for E6, 2E6, E7 is |det(qM - 1)|, counted in (k^*)^r, with M integral and permuting the weights
   (-M for 2E6). No external hypothesis is used for this.
2. **Weyl step.** E6, e = 12: orbits on the 27 weights; `Ext_ReflectionStabilizer` and step (4) of the source
   are not used. E7: orbits on the 56 weights and the invariant form. The source's argument
   through root reflections is not used, and W(E7) is not enumerated.
3. **V.4.** The bound comes from the core of Lemma N of Part III. The source's table a(e) phi(e) and the
   numbers |W|_r are **not** checked in Lean. **V.5.** L10 of Part III gives A1 = X, A2 = Y; the separate
   argument for w2 in E7 is not needed. **Step C.** One argument for all five types.

## Vol. I, TEXTS E and G (proofs)
1. **E 1.2.** One stable torus T contains x and C_S(x) = T^F. **2G2:** the rank bound comes from the order of
   the group itself. **E 5.1:** n! >= 24 x^k. **E 5.2:** kernel check. **E 5.3:** Lemma 9 is replaced by
   |Aut T| < X^3 log_2 X, X = |T|_r. **E 5.4:** 2N = cE, c = 2 or 1, then d_T|S| < 2 d_T|T|.
2. **G, Lemma A** (parabolic subgroups, roots of C) is **not** checked in Lean; it is replaced by the count of
   tori and the Weyl step.
3. **G, section 5.** The source's estimates 5.1 to 5.3 are **not** checked; `C_51`, `C_52`, `C_53`, `C_53_low`
   of TEXT C are applied with the exponent 2.4. **G 6.2, 6.3:** one further exponent of T decides every type
   except D4 for S = F4(q), which is excluded by its order, and D4, F4 for S = 2E6(q), which need a second one.

## Vol. I, Statement M (proofs)
1. **TEXT I, 3.6.** The index of C_M(V) is bounded by |GL_c(r)| r^k, without a Sylow subgroup of N.
   **TEXT J, 4.3, 4.4** go through the divisibility of |Out T|.
2. **TEXT L.** 4.1: phi(k)^2 >= k/2 (Lemma 3.3) for every k; the bound 0.2077 k is not used. 6.3, and section 4.3
   of Volume I: k <= phi(k)(log_2 k + 1) instead of the bounds of Lemma 3.3. 5.1: kernel check for the sporadic
   groups.
3. **TEXT M.** Tools of `TrackC` redone over the algebraic closure of F_l. 2.3: Schur's lemma on the
   composition factors. 2.4: no Lagrangian subgroup. 2.5: induction on the dimension. PSU: an element t
   with t + t^q = 1 instead of 1/2. B, D, 2D, E6, E7, E8, F4: highest root, structure constants +-1 (long
   roots only for F4, w even). U6(2): SU_5(2) in SU_6(2) on an explicit basis. Sz(8): a true lift of Z(U).
   Sp_6(2): through PSL_2(8) and the multiplier. The source's own subgroups for the orthogonal and
   exceptional types are **not** checked in Lean.
4. **Quoted theorems that are not needed:** Gorenstein-Walter, Brauer-Suzuki (TEXT B 3b is replaced),
   Burnside p^a q^b (proved in TauCeti), Hall-Higman, Brauer characters, Witt, reflection stabilizers,
   F-stable Borel subgroups.

## The quoted theorems that are proved here (`KourovkaLean/Proved/`)
1. **Feit-Thompson** is read off from the classification and the orders: every nonabelian group on the list
   has even order. So it is not an independent assumption.
2. **The finite computations** (three statements in Lean). The programs of the paper are not used. Lean's kernel evaluates its own tests
   (`decide +kernel`), whose soundness is proved. region2.py: filter (F1) alone leaves the three survivors and
   one more point, (BC) with n = 24, p = 3, f = 1, which (F2) excludes. C1: the logarithmic inequality is
   replaced by a weaker integer test, for n >= 2701 by monotone bounds.
3. **2G2(q)**: the degree bound w(w-1). A representation of a Sylow 3-subgroup in which its centre acts by a
   nontrivial character has degree at least w, and this character has w-1 conjugates under the torus. **Sz(q)**: the
   centre of a Sylow 2-subgroup comes from TauCeti's matrices.
4. **Entries 12, 14, 16 and 21 of `ALLOWED.md`** are general theorems; the proofs are named there.

## Statements of the source that Lean does not prove
1. G = A_8 for n = 8 (Vol. II, line 15 and the remark at line 391). Lean proves that G is simple;
   `Theorem_Alt` gives G = A_n for n = 10 and n >= 13.
2. The separate argument for PSL_4(2) = A_8 (Vol. II, line 690); stated as `III_TheoremA'_PSL42`, not proved.
3. The exact centralizer orders of Part III (`III_centralizers_exact`); divisibility is proved.
4. The element counts `IV_345_count` and `IV_71_count` of Part IV.
5. TEXT I, (3.3): the clause "u | a", which no proof needs. The rest is (4.0) of TEXT C, proved as `C_40`.
6. G isomorphic to S for Sp_2n(2^f), n >= 3, and Omega^+_2n(2^f), n >= 4 even, without Sp_6(2) and Omega^+_8(2)
   (Vol. II, lines 56 and 1914). `fam_Gap` says only that G is simple. For the two groups left out,
   `III_TheoremA'` proves the isomorphism.
