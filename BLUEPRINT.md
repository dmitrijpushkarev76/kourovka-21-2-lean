# Where each part of the paper is in Lean

- `KourovkaLean/Main.lean`: the final theorem `kourovka_21_2`.
- `KourovkaLean/Top/`: the Main Theorem from the families of simple groups. `coverage` in
  `Top/Assembly.lean` proves that every group of Lie type on the list belongs to one of the families below. The
  other cases are in the same file (`good_type`): if S is cyclic of prime order, then so is G; if S is sporadic,
  then G is isomorphic to S by the theorem of Wang, Lv, Yan and Chen, a part of entry 1 of `ALLOWED.md`.
- `KourovkaLean/Blueprint/`: the statements of the lemmas, each with the lines of the paper. A statement is a
  definition `Name : Prop`; its proof is a theorem with nearly the same name, usually with a small first letter.
- `KourovkaLean/TrackA` to `TrackG`: the proofs. The letters have no mathematical meaning.
- `KourovkaLean/Item1` to `Item4`: lemmas of the paper that hold for arbitrary finite groups, and numerical
  tables.
- `KourovkaLean/Lib/`: general lemmas (existence of Hall subgroups, Zsigmondy, symplectic groups).
- `KourovkaLean/External/`: the statements of the quoted theorems. `KourovkaLean/Proved/`: the proofs of nine of
  them, see `ALLOWED.md`.

"I" and "II" are the two volumes of the paper. The comments in the Lean files cite them as
`kourovka-21-2/text/...`: this is the folder `text/` of the
[repository of the paper](https://github.com/dmitrijpushkarev76/kourovka-21-2), version v1.0.

## The families

For a finite group S, cl(S) is the class of all groups G with a bijection f : G → S such that |x| divides
|f(x)| for all x in G. For every S in the first column, every G in cl(S) is simple. The last column gives the
quoted results that the proof uses. Those in brackets are proved here: 13 from 1 and 2, 35 from 2, the others
without assumptions. Entry 1 is the classification.

The theorems `fam_...` stand in `Top/FamiliesDone.lean`, except `fam_R1` (`TrackA/PSL2Main.lean`) and `m_Fam`
(`TrackF/LSFinal.lean`). The fourth column names the files in which the proof of the family ends.

| Groups S | Paper | Theorem | In `KourovkaLean/` | Quoted results (numbers of `ALLOWED.md`) |
|---|---|---|---|---|
| A_n, n >= 5 | II, Part II | `fam_Alt` | `TrackA/AltMain.lean` | 1, 2, 4, 5, 8, 22, 23, 32, 37, 38 (13, 14) |
| PSL_2(q) | II, Part I, Theorem R1 | `fam_R1` | `TrackA/PSL2Main.lean` | 1, 2, 5, 8, 38 (13, 21) |
| the Tits group 2F_4(2)' | II, Part I, Theorem R2 | `fam_R2` | `TrackA/TitsMain.lean, TitsI7.lean` | 1, 2, 3, 4, 8, 24, 26, 27, 28, 29, 30 |
| q even: PSL_n, PSU_n, Omega^-_2n for n >= 4, without PSL_4(2) = A_8 and PSU_4(2); Omega^+_2n for n >= 5 odd; Omega^+_8(2), Sp_6(2) | II, Part III, Theorems A, A' | `fam_III` | `TrackB/ThmA.lean, ThmA2.lean, Fam.lean, ThmB.lean` | 1, 2, 3, 5, 7 (12, 13, 21) |
| q even: Sz(q), PSL_3, PSU_3, Sp_4, G_2, 3D_4, 2F_4 | II, Part IV | `fam_IV` | `TrackB/IV/` | 1, 2, 3, 4, 5, 8, 9, 24, 26, 27, 28, 29, 30, 36 |
| q even: F_4, E_6, 2E_6, E_7, E_8 | II, Part V | `fam_V` | `TrackB/V/` | 1, 2, 3, 4, 5, 7, 24, 26, 27, 28, 29, 30 (12, 13, 21) |
| q even: Sp_2n, n >= 3, and Omega^+_2n, n >= 4 even, without Sp_6(2), Omega^+_8(2) | II, Theorem B, Parts VI, VII | `fam_Gap` | `TrackC/GapFinal.lean` | 1, 2, 3, 4, 5, 6, 7, 33, 34 (12, 13, 21, 41) |
| PSU_4(2) | II, Part VIII | `fam_VIII` | `TrackD/VIII.lean` | 1, 2, 3, 5 |
| q odd: PSL_3, PSU_3 | I, Part T1 | `fam_T1` | `TrackD/TMain.lean` | 1, 2, 3, 8, 9 |
| q odd: PSp_4, q >= 5 | I, TEXT A | `fam_A` | `TrackD/AMain.lean` | 1, 2, 8, 9 |
| q odd: PSL_4, PSU_4 | I, TEXT B | `fam_B` | `TrackD/BMain.lean` | 1, 2, 3, 5, 7 (13) |
| q odd: PSL_n, PSU_n, n >= 5 | I, TEXT C | `fam_C` | `TrackD/CMain.lean, CDone.lean` | 1, 2, 3, 4, 5, 7, 37, 38 (13) |
| q odd: PSp_6, Omega_7, POmega_8^+ | I, TEXT D | `fam_D` | `TrackE/DMain.lean` | 1, 2, 3, 4, 5, 7, 26, 30 (13) |
| q odd: G_2, 3D_4, 2G_2 | I, TEXT E | `fam_E` | `TrackG/EMain.lean` | 1, 2, 3, 4, 5, 8, 9, 24, 26, 27, 28, 29, 30, 31 |
| q odd: POmega_2n^-, n >= 4, and POmega_2n^+, n >= 5 odd | I, TEXT F (A), (B) | `fam_F` | `TrackE/FMain.lean, Final.lean` | 1, 2, 3, 4, 5, 7, 37, 38 (13) |
| q odd: F_4, E_6, 2E_6, E_7, E_8 | I, TEXT G | `fam_G` | `TrackG/GGrp.lean` | 1, 2, 3, 4, 5, 7, 24, 26, 27, 28, 29, 30, 37, 38 (13) |
| q odd: PSp_2n, Omega_2n+1, n >= 4, and POmega_2n^+, n >= 6 even | I, Statement M with TEXTS H, F (C), I, J, L, M | `m_Fam` | `TrackF/SM.lean, LSFinal.lean` | 1, 2, 3, 4, 5, 6, 7, 33, 34, 37, 38 (13, 16, 35, 39, 40) |

## Items 1 to 4: general lemmas

| Theorem | Paper | File |
|---|---|---|
| `volI_textI_lemma1`, `volI_textI_lemma2` | I, TEXT I, Lemmas 1 and 2 | `Item1/` |
| `volII_partIII_L2` | II, Part III, L2 | `Item1/Lemma1.lean` |
| `volII_lemmaVII2` | II, Lemma VII.2 | `Item2/Main.lean` |
| `textC_5`, `suppH`, `textM_28` | I, TEXT C, section 5; Supplement H'; TEXT M, 2.8: numerical tables | `Item3/Main.lean` |
| `textI_31`, `textI_32` | I, TEXT I, (3.1), (3.2), for a group with the properties `SFacts` | `Item4/TextI.lean` |
| `textL_24` | I, TEXT L, Prop. 2.4 | `Item4/Prop24.lean` |

`TrackE/TextIReal.lean` and `TrackF/TextI.lean` apply the last three to the groups of the paper.

## The lemmas, by file

The column "Depends on" follows the paper. Some Lean proofs use less, or other lemmas; `DECISIONS.md` names the
main differences. Every statement in `Blueprint/` is proved, except four that no proof needs: `III_centralizers_exact`,
`III_TheoremA'_PSL42`, `IV_345_count`, `IV_71_count`.

### PSL_2(q): `Blueprint/R1.lean`, proofs in `TrackA/`

| Statements | Depends on |
|---|---|
| `Lemma_I1` | - |
| `Lemma_I2` | - |
| `Lemma_I3` | I.1 |
| `Lemma_I4` | I.1, I.2, I.3 |
| `Lemma_I5` | I.1, I.3 |
| `Lemma_I6` | I.3, I.4 |
| `Schreier` | - |
| `Theorem_R1` | I.5, I.6, `Schreier` |
| `Link_A1` | - |

### Alternating groups and the Tits group: `Blueprint/Alt.lean`, `R2.lean`, proofs in `TrackA/`

| Statements | Depends on |
|---|---|
| `Alt_val`, `Alt_1_1`, `Alt_1_2`, `Alt_3_1`, `Alt_n9_counts`, `Alt_4_2`, `Alt_4_2_card`, `Alt_4_3`, `Alt_4_3_large`, `Alt_5_0`, `Alt_5_H` | - |
| `Alt_1_3`; `Alt_1_4`; `Alt_2_1` | 1.1; 1.1, 1.2; val |
| `Alt_n5_n6`, `Alt_n7`, `Alt_n8`, `Alt_n9_rad`, `Alt_n11`, `Alt_n12` | 1.1 to 1.4, 3.1 |
| `Alt_n9_index`; `Alt_n9` | 1.1, 1.2, `Alt_n9_counts`; the n = 9 parts, 3.1 |
| `Alt_2_2`; `Alt_2_3` | 2.1; 2.2, 1.1, 1.2 |
| `Alt_n10_rad`, `_socle`, `_ident`, `_J2`; `Alt_n10` | 1.1, 1.2, 2.1, 2.3; the four parts |
| `Alt_4_0`; `Alt_4_1`, `Alt_4_1_char`, `Alt_4_7`; `Alt_4_8` | 1.1, 1.4, 2.3, 4.3; 2.1; 4.3 |
| `Alt_4_2_P`, `Alt_4_4_num`, `Alt_4_4`, `Alt_4_5`, `Alt_4_6`; `Alt_4_9` | 2.1, 4.1 to 4.3; 4.4 to 4.8 |
| `Alt_5_1`; `Alt_5_2` | 2.2, 5_H; 1.3, 5_H |
| `Theorem_Alt` | all of the above |
| `Lemma_I7`; `Lemma_I10` | -; `Alt_2_1` |
| `Lemma_I7_G`, `Lemma_I8`, `Lemma_I9`; `Theorem_R2` | `Lemma_I7`, `Alt_3_1`; the above |

### Vol. II, Part III: `Blueprint/PartIIIA.lean`, `PartIII.lean`, proofs in `TrackB/`

| Statements | Depends on |
|---|---|
| `III_L1`, `III_L5`, `III_L6`, `III_L7`, `III_card_Aut`, `III_centralizer`, `III_primes_exist`, `III_unipotent`, `III_LemmaN`, `III_table`, `III_order_gt_sq`, `III_index`, `III_no_small`, `III_6_identify` | - |
| `III_L3`, `III_L4`, `III_L9` | `III_L1` |
| `III_L8`; `III_GL_bound`; `III_twoExponent` | `III_centralizer`; `III_L6`, `III_LemmaN`; `III_unipotent` |
| `III_Link_A`, `III_Link_twistedA`, `III_Link_B`, `III_Link_D` | - |
| `III_centralizers_A`; `III_centralizers_BD` | links A, 2A; links B, D |
| `III_adjacency`, `III_adjacency_small`, `III_count_BD`, `III_count_D4` | centralizers, links |
| `III_L10`, `III_52`, `III_53`; `III_51` | `III_table`; `III_L10` |
| `III_section4` | `III_L7`, `III_LemmaN`, `III_index` |
| `III_Prop1` | L2 to L5, L8, `III_GL_bound`, `III_adjacency`, `III_primes_exist`, `III_twoExponent` |
| `III_TheoremA`; `III_6_radical`; `III_TheoremA'`; `III_Fam` | the above |
| `III_9_primes`, `III_9_factor`, `III_8a`, `III_8b`, `III_TheoremB_full`, `III_for_Gap` | the above |

### Vol. II, Parts VI and VII: `Blueprint/GapNumbers.lean`, `GapDegree.lean`, `Gap.lean`, proofs in `TrackC/`

| File | Statements | Depends on |
|---|---|---|
| `GapNumbers` | `Gap_notation`, `Gap_prime`, `Gap_order`, `Lemma_VII4_lower`, `_upper`, `_range`, `Prop7_pairs`, `Prop7_table`, `Out_dvd_zbg` | - |
| `GapNumbers` | `Lemma_VII4_star` | `_lower`, `_upper` |
| `GapNumbers` | `Prop5_num`; `Prop6_num`; `Prop78_num` | `_lower`; `Gap_prime`; `_star`, `_range`, `Prop7_pairs`, `Prop7_table`, `Out_dvd_zbg` |
| `GapDegree` | `Lemma_VII3_O`, `OrbitBound_mono`, `VII3_A`, `_C`, `_B2`, `_B`, `_D`, `_twistedA`, `_G2`, `_exceptional`, `_LandazuriSeitz` | - |
| `GapDegree` | `Lemma_VII3` | all of `GapDegree` |
| `Gap` | `Gap_index`, `Socle_almostSimple`, `Lemma_A1`, `Out_index`, `Cor_VII2` | - |
| `Gap` | `Lemma_A2`; `Theorem_A3` | `Lemma_A1`; `Lemma_A2`, `III_adjacent`, `III_nonadjacent_two`, `III_ii` |
| `Gap` | `Lemma_VII1` | `Socle_almostSimple`, `III_adjacent`, `III_ii`, `III_i` |
| `Gap` | `Cor_VII3` | `Lemma_VII1`, `Cor_VII2`, `Lemma_VII3` |
| `Gap` | `Prop_5`, `Prop_6`, `Prop_7`, `Prop_8`; `NoViolator`, `Gap_Lemma`; `Fam_Gap_of` | the above; `Prop_5` to `Prop_8`; `NoViolator`, `III_TheoremB` |
| `Gap` | `III_adjacent`, `III_nonadjacent_two`, `III_ii`, `III_i`, `III_TheoremB` | Part III |

### Vol. II, Parts IV and V: `Blueprint/PartIV.lean`, `PartV.lean`, proofs in `TrackB/IV/`, `TrackB/V/`

| Statements | Depends on |
|---|---|
| `IV_torus_link`; `IV_torus_sum`, `IV_torus_order`, `IV_torus_ree` | `TrackA/Torus*`; `IV_torus_link` |
| `IV_11`, `IV_12`, `IV_13`, `IV_14`, `IV_O`, `IV_3prime`, `IV_m`, `IV_L_num` | general lemmas and numbers |
| `IV_2_isolated`, `IV_2` | `IV_13`, `IV_3prime` |
| `IV_345_centralizer`, `IV_3_four`, `IV_3_four_good`; `IV_345` | links, `Lie_unipotent`; the above |
| `IV_61_alt`, `_sporadic`, `_odd`, `_even`; `IV_61` | numbers; `III_index` |
| `IV_71_num`, `IV_71_centralizer`, `IV_71_isolated`, `IV_L`, `IV_9_two`; `IV_8910`; `IV_Fam` | the torus statements; the above |
| `V_torus_order` | `IV_torus_link`, `IV_torus_order` |
| `V_primes`, `V_LemmaA'`, `V_cor_num`, `V_adjacency`, `V_twoExponent` | `IV_torus_sum`, `V_torus_order` |
| `V_stepB`, `V_stepC`, `V_4_claim`, `V_4_GL`, `V_stepD`, `V_5_kind`, `V_5_top`, `V_5_table`, `V_stepE`; `V_Fam` | L2 to L8, `V_adjacency`; the above |

### Vol. II, Part VIII; Vol. I, Part T1 and TEXTS A, B, C: `Blueprint/PartVIII.lean`, `T1.lean`, `TextA.lean`, `TextB.lean`, `TextC.lean`, proofs in `TrackD/`

| Statements | Depends on |
|---|---|
| `VIII_order`, `VIII_2_num`; `VIII_1`; `VIII_2` | -; `III_centralizers_A`; `VIII_2_num` |
| `VIII_reduction`, `VIII_K`; `Theorem_VIII`, `VIII_Fam` | `VIII_1`, `III_L5`; the above |
| `T1_4_isolated`, `T1_4_index`, `T1_6`, `T1_simpleNormal`, `Lie_charPart`, `Lie_cube` | - |
| `T1_order`, `T1_1`, `T1_5`; `T1_2`, `T1_3`, `T1_7`, `T1_8` | -; links A, 2A, the shared lemmas |
| `T1_9A` to `T1_9D`, `T1_9`; `Theorem_T1`, `T1_Fam` | `Lie_...`; the above |
| `A_Link`, `A_order`, `A_15_num`, `A_15`, `A_1`, `A_33`, `A_unipotent`, `A_2` | the shared lemmas |
| `A_41` to `A_44`; `Theorem_A`, `A_Fam` | -; the above |
| `PSL_eIdx`, `PSL_primes`, `PSL_12`, `PSL_13`, `PSL_exponent`, `PSL_31`, `PSL_32`, `PSL_41`, `GL_rPart_14`, `PSL_72` | links, `III_centralizers_A`, L4, L5 |
| `B_0`, `B_03`, `B_04`, `B_05`, `Lie_oddOut`, `B_4_...`, `B_5`; `Theorem_B`, `B_Fam` | the `PSL_...` lemmas |
| `C_01`, `C_40`, `C_51` to `C_53`, `C_53_low`, `C_5`, `C_61`, `C_62`, `C_6`; `Theorem_C`, `C_Fam` | the `PSL_...` lemmas, `Item3.textC_5` |

### Vol. I, TEXTS D, F, H and section 1 of TEXT I: `Blueprint/LinksOdd.lean`, `TextD.lean`, `TextF.lean`, `TextH.lean`, `SFactsReal.lean`, proofs in `TrackE/`

| Statements | Depends on |
|---|---|
| `Link_C`, `Semiregular`, `Lie_unipotent`, `Quad_count`, `Quad_type` | - |
| `Link_BD` | method of `TrackB/Spin` |
| `Cl_centralizer`, `Cl_two`, `Cl_J`, `Cl_p_elements`, `I_13_sq` | `Link_C`, `Link_BD`, `Quad_count`, `Quad_type` |
| `Socle_dvd` | `C_40` |
| `I_coverage`, `I_11`, `I_15`, `I_16`; `I_18`, `I_SFacts` | -; the `Cl_...` lemmas |
| `H_primes`, `H_order`; `H_2`, `H_3`, `H_4`, `H_5`, `H_6a`, `H_6bc`, `H_6`; `Theorem_H` | -; `Cl_...`, `Socle_dvd`, `C_51` to `C_53_low`; the above |
| `F_primes`, `F_12`, `F_order`; `F_13`, `F_3`, `F_41` to `F_43`, `F_51`, `F_5`, `F_61`; `Theorem_F_AB`, `Theorem_F_C`, `F_Fam` | -; as for TEXT H; the above |
| `D_0`, `D_B`, `D_5`, `D_6`, `D_61`, `D_7`, `D_8` | numbers |
| `D_13`, `D_32`, `D_35`, `D_41` to `D_44`; `Theorem_D`, `D_Fam` | `Cl_...`, `Semiregular`, `Lie_unipotent`, shared lemmas; the above |

### Vol. I, TEXTS E and G: `Blueprint/TextE.lean`, `TextG.lean`, proofs in `TrackG/`

| Statements | Depends on |
|---|---|
| `E_1_num`, `E_2_num`, `E_5`, `E_7_num`, `E_51` to `E_54`; `E_25` | - |
| `E_torus`; `E_ree_link`, `E_ree_sum` | `Ext_TorusTables`; `TrackB/IV/Tor*` |
| `E_1`, `E_2`, `E_3`, `E_4`, `E_7`, `E_8`; `Theorem_E`, `E_Fam` | the torus statements, `iv_12` to `iv_14`, `gl_rPart_14`; the above |
| `G_primes`, `G_01`, `G_02`, `G_B_num`, `G_31_num`, `G_64`, `G_6` | - |
| `G_torus_order` | `iv_torus_order`, `V_torus_order` and its lemma on weights |
| `G_A`, `G_B`, `G_31`, `G_32`, `G_41`, `G_5`, `G_61`; `Theorem_G`, `G_Fam` | `G_torus_order`, TEXT C; the above |

### Vol. I, Statement M: `Blueprint/TextI.lean`, `TextJ.lean`, `TextM.lean`, `TextL.lean`, `StatementM.lean`, proofs in `TrackF/`

| Statements | Depends on |
|---|---|
| `I_34`, `I_35`, `I_36`, `I_37`, `I_38` | `TrackE/TextIReal`, `i_...`, `L4_aux`, `iii_centralizer`, `gl_rPart_14` |
| `J_15`, `J_41` to `J_44`, `J_51` to `J_54`; `J_54_Singer` | numbers; link A |
| `Theorem_J` | the above, `I_34`, `I_37`, `I_38` |
| `LS_mono`, `LS_1`, `LS_21`, `LS_O`, `LS_O_mono`, `LS_23` to `LS_26`; `LS_28`, `LS_29`, `LS_num`, `LS_iii` | `TrackC` methods, for every characteristic l; numbers |
| `LS_A`, `LS_twistedA`, `LS_field`, `LS_radical`, `LS_BD`, `LS_exc`, `LS_suzuki`, `LS_small`, `LS_U4`, `LS_U6`, `LS_Sz8`; `LS_degree`, `Lemma_LS` | the above |
| `L_22`, `L_24`; `L_31` to `L_34`, `L_41...`, `L_51...`, `L_61...`, `L_62`, `L_63a`, `L_63b` | `I_35`, `textL_24`; numbers and `I_...` |
| `M_43`, `M_g_num`; `M_d`, `M_e`, `M_filters`, `M_g` | numbers; the above |
| `Statement_M`; `Theorem_M`, `M_Fam` | the above; `theorem_H_done`, `theorem_F_C_done` |
