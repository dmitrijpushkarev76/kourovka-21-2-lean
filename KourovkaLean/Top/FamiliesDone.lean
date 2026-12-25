import KourovkaLean.TrackA.AltMain
import KourovkaLean.TrackA.TitsI7
import KourovkaLean.TrackA.PSL2Main
import KourovkaLean.TrackB.GapInputs
import KourovkaLean.TrackC.GapFinal
import KourovkaLean.TrackB.CentA
import KourovkaLean.TrackD.VIII
import KourovkaLean.TrackD.TMain
import KourovkaLean.TrackD.BMain
import KourovkaLean.TrackE.DMain
import KourovkaLean.TrackG.EMain
import KourovkaLean.TrackG.GGrp
import KourovkaLean.TrackE.Final
import KourovkaLean.TrackD.AMain
import KourovkaLean.TrackD.CDone
import KourovkaLean.TrackB.IV.Fam
import KourovkaLean.TrackB.V.Fam
import KourovkaLean.TrackE.Unipotent

/-!
# The families

Each theorem is the statement of one family (`Blueprint/Families.lean`), from external hypotheses of
`ALLOWED.md` only. `fam_R1` is in `TrackA/PSL2Main.lean`.
-/

namespace Kourovka.Blueprint

open Allowed

/-- `A_n`, `n ≥ 5` (Vol. II, Part II). -/
theorem fam_Alt (hC : Ext_CFSG) (hO : Ext_Orders) (hOut : Ext_Out) (hQ : Ext_Quasisimple)
    (hBM : Ext_BroueMalle) (hCT : Ext_CyclicTori) (hD : Ext_Dickson) (hTh : Ext_Thompson)
    (hFT : Ext_FeitThompson) (hFr : Ext_FrobeniusCount) (hNa : Ext_Nagura)
    (hRS : Ext_RosserSchoenfeld) : Fam_Alt :=
  (theorem_Alt hC hO hOut hQ hBM hCT hD hTh hFT hFr hNa hRS).1

/-- The Tits group (Vol. II, Part I, Theorem R2). -/
theorem fam_R2 (hC : Ext_CFSG) (hO : Ext_Orders) (hS : Ext_Simple) (hQ : Ext_Quasisimple)
    (hTh : Ext_Thompson) (hLS : Ext_LangSteinberg) (hUC : Ext_UnipotentCount)
    (hTC : Ext_TorusCount) (hTP : Ext_TorusParametrization) (hTO : Ext_TorusOrder)
    (hCC : Ext_ConnectedCentralizers) : Fam .R2 :=
  theorem_R2 hC hO hS hQ hTh hLS hUC hTC hTP hTO hCC

/-- Vol. II, Part III, Theorems A and A′. -/
theorem fam_III (hC : Ext_CFSG) (hO : Ext_Orders) (hS : Ext_Simple) (hOut : Ext_Out)
    (hCA : Ext_CA) (hZ : Ext_Zsigmondy) (hFT : Ext_FeitThompson)
    (hF : Ext_FrobeniusComplementTwo) : Fam .III :=
  iii_Fam hC hO hS hOut hCA hZ hFT hF

/-- `Sp_{2n}(2^f)`, `n ≥ 3`, and `Ω⁺_{2n}(2^f)`, `n ≥ 4` even (Vol. II, Theorem B of Part III and the
Gap Lemma), without `Sp_6(2)` and `Ω⁺_8(2)`, which are in `fam_III`. -/
theorem fam_Gap (hC : Ext_CFSG) (hO : Ext_Orders) (hS : Ext_Simple) (hOut : Ext_Out)
    (hQ : Ext_Quasisimple) (hM : Ext_Multiplier) (hCA : Ext_CA) (hZ : Ext_Zsigmondy)
    (hFT : Ext_FeitThompson) (hF : Ext_FrobeniusComplementTwo) (hCo : Ext_Containments)
    (hL : Ext_LandazuriSeitz) (hC1 : Computation_C1) : Fam .Gap :=
  fam_Gap_of hS (iii_TheoremB hC hO hS hOut hCA hZ hFT hF)
    (gap_Lemma hO hOut hQ hM hCo hL hZ hC1 (iii_adjacent hO hS) (iii_nonadjacent_two hO hS)
      (iii_ii hO hS hZ hFT hF hCA) (iii_i hO hS hZ hFT hF hCA))

/-- `PSU_4(2)` (Vol. II, Part VIII). -/
theorem fam_VIII (hC : Ext_CFSG) (hO : Ext_Orders) (hS : Ext_Simple) (hOut : Ext_Out) :
    Fam .VIII :=
  TD.viii_Fam iii_centralizers_A hC hO hS hOut

/-- `PSL_3(q)`, `PSU_3(q)`, `q` odd (Vol. I, Part T1). -/
theorem fam_T1 (hC : Ext_CFSG) (hO : Ext_Orders) (hS : Ext_Simple) (hTh : Ext_Thompson)
    (hGK : Ext_GruenbergKegel) : Fam .T1 :=
  TD.t1_Fam iii_centralizers_A hC hO hS hTh hGK

/-- `PSL_4(q)`, `PSU_4(q)`, `q` odd (Vol. I, TEXT B). -/
theorem fam_B (hC : Ext_CFSG) (hO : Ext_Orders) (hS : Ext_Simple) (hOut : Ext_Out)
    (hFT : Ext_FeitThompson) (hCA : Ext_CA) : Fam .B :=
  TD.b_Fam iii_centralizers_A hC hO hS hOut hFT hCA

/-- `PSp_6(q)`, `Ω_7(q)`, `PΩ_8⁺(q)`, `q` odd (Vol. I, TEXT D). -/
theorem fam_D (hC : Ext_CFSG) (hO : Ext_Orders) (hS : Ext_Simple) (hOut : Ext_Out)
    (hFT : Ext_FeitThompson) (hCA : Ext_CA) (hUC : Ext_UnipotentCount)
    (hCC : Ext_ConnectedCentralizers) (hQ : Ext_Quasisimple) : Fam .D :=
  d_Fam hC hO hS hOut hFT hCA hUC hCC hQ

/-- `PSp_4(q)`, `q ≥ 5` odd (Vol. I, TEXT A). `PSp_4(3) = PSU_4(2)` is in `fam_VIII`. -/
theorem fam_A (hC : Ext_CFSG) (hO : Ext_Orders) (hTh : Ext_Thompson) (hGK : Ext_GruenbergKegel)
    (hUC : Ext_UnipotentCount) (hCC : Ext_ConnectedCentralizers) : Fam .A :=
  TD.a_Fam hC hO hTh hGK hUC hCC

/-- `PSL_n(q)`, `PSU_n(q)`, `n ≥ 5`, `q` odd (Vol. I, TEXT C). -/
theorem fam_C (hC : Ext_CFSG) (hO : Ext_Orders) (hS : Ext_Simple) (hOut : Ext_Out)
    (hFT : Ext_FeitThompson) (hCA : Ext_CA) (hD : Ext_Dickson) (hCT : Ext_CyclicTori)
    (hQ : Ext_Quasisimple) : Fam .C :=
  TD.c_Fam_done hC hO hS hOut hFT hCA hD hCT hQ

/-- `PΩ⁻_{2n}(q)`, `n ≥ 4`, and `PΩ⁺_{2n}(q)`, `n ≥ 5` odd, `q` odd (Vol. I, TEXT F (A), (B)). -/
theorem fam_F (hC : Ext_CFSG) (hO : Ext_Orders) (hS : Ext_Simple) (hOut : Ext_Out)
    (hFT : Ext_FeitThompson) (hCA : Ext_CA) (hD : Ext_Dickson) (hCT : Ext_CyclicTori)
    (hQ : Ext_Quasisimple) : Fam .F :=
  f_Fam_done hC hO hS hOut hFT hCA hD hCT hQ

/-- `Sz(q)`, `²F₄(q)`, `q ≥ 8`; `PSL_3(q)`, `PSU_3(q)`, `Sp_4(q)`, `G₂(q)`, `q ≥ 4`; `³D₄(q)`; `q` even
(Vol. II, Part IV). -/
theorem fam_IV (hC : Ext_CFSG) (hO : Ext_Orders) (hS : Ext_Simple) (hOut : Ext_Out)
    (hTh : Ext_Thompson) (hGK : Ext_GruenbergKegel) (hSz : Ext_SuzukiCentralizers)
    (hQ : Ext_Quasisimple) (hLS : Ext_LangSteinberg) (hUC : Ext_UnipotentCount)
    (hTC : Ext_TorusCount) (hTP : Ext_TorusParametrization) (hTO : Ext_TorusOrder)
    (hCC : Ext_ConnectedCentralizers) : Fam .IV :=
  TB4.iv_Fam_of lie_unipotent hC hO hS hOut hTh hGK hSz hQ hLS hUC hTC hTP hTO hCC

/-- `F₄(q)`, `E₆(q)`, `²E₆(q)`, `E₇(q)`, `E₈(q)`, `q` even (Vol. II, Part V). -/
theorem fam_V (h1 : Ext_CFSG) (h2 : Ext_Orders) (h3 : Ext_Simple) (h4 : Ext_Out) (h5 :
    Ext_Quasisimple) (h6 : Ext_LangSteinberg) (h7 : Ext_UnipotentCount) (h8 : Ext_TorusCount)
    (h9 : Ext_TorusParametrization) (h10 : Ext_TorusOrder) (h11 : Ext_ConnectedCentralizers)
    (h12 : Ext_Zsigmondy) (h13 : Ext_FeitThompson) (h14 : Ext_FrobeniusComplementTwo) (h15 :
    Ext_CA) : Fam .V :=
  TB5.v_Fam h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15

/-- `G₂(q)`, `³D₄(q)`, `²G₂(q)`, `q` odd (Vol. I, TEXT E). -/
theorem fam_E (h1 : Ext_CFSG) (h2 : Ext_Orders) (h3 : Ext_Simple) (h4 : Ext_Out)
    (h5 : Ext_Thompson) (h6 : Ext_GruenbergKegel) (h7 : Ext_Quasisimple)
    (h8 : Ext_LangSteinberg) (h9 : Ext_UnipotentCount) (h10 : Ext_TorusCount)
    (h11 : Ext_TorusParametrization) (h12 : Ext_TorusOrder) (h13 : Ext_ConnectedCentralizers)
    (h14 : Ext_TorusTables) : Fam .E :=
  TG.e_Fam h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14

/-- `F₄(q)`, `E₆(q)`, `²E₆(q)`, `E₇(q)`, `E₈(q)`, `q` odd (Vol. I, TEXT G). -/
theorem fam_G (h1 : Ext_CFSG) (h2 : Ext_Orders) (h3 : Ext_Simple) (h4 : Ext_Out)
    (h5 : Ext_FeitThompson) (h6 : Ext_CA) (h7 : Ext_Dickson) (h8 : Ext_CyclicTori)
    (h9 : Ext_Quasisimple) (h10 : Ext_LangSteinberg) (h11 : Ext_UnipotentCount)
    (h12 : Ext_TorusCount) (h13 : Ext_TorusParametrization) (h14 : Ext_TorusOrder)
    (h15 : Ext_ConnectedCentralizers) : Fam .G :=
  TG.g_Fam h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15

end Kourovka.Blueprint
