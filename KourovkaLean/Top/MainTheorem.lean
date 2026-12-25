import KourovkaLean.Top.Assembly
import KourovkaLean.Top.FamiliesDone
import KourovkaLean.TrackF.LSFinal

/-!
# The Main Theorem from the families

`mainTheorem_of` takes the groups of Statement M as an argument; `mainTheorem` supplies them. The
final form of the theorem, with 24 hypotheses, is `kourovka_21_2` in `KourovkaLean/Main.lean`.
-/

universe u v

namespace Kourovka.Blueprint

open Allowed

theorem mainTheorem_of (eM : M_Fam) : MainTheorem.{u, v} := by
  intro hCFSG hOrders hSimple hOut hQuasisimple hMultiplier hCA hThompson hGruenbergKegel _ _
    hFrobeniusComplementTwo hFeitThompson hFrobeniusCount _ hBurnsideFrattini _ _ _ _ hZsigmondy
    hNagura hRosserSchoenfeld hLangSteinberg _ hUnipotentCount hTorusCount hTorusParametrization
    hTorusOrder hConnectedCentralizers hTorusTables hBroueMalle hContainments hLandazuriSeitz
    hSuzukiCentre hSuzukiCentralizers hCyclicTori hDickson hregion hsurvivors hC1
  refine assembly hCFSG (fam_Alt hCFSG hOrders hOut hQuasisimple hBroueMalle hCyclicTori
    hDickson hThompson hFeitThompson hFrobeniusCount hNagura hRosserSchoenfeld) fun P ↦ ?_
  cases P with
  | R1 =>
    exact fam_R1 hCFSG hOut hDickson hZsigmondy hThompson hFeitThompson
  | R2 =>
    exact fam_R2 hCFSG hOrders hSimple hQuasisimple hThompson hLangSteinberg hUnipotentCount
      hTorusCount hTorusParametrization hTorusOrder hConnectedCentralizers
  | III =>
    exact fam_III hCFSG hOrders hSimple hOut hCA hZsigmondy hFeitThompson
      hFrobeniusComplementTwo
  | IV =>
    exact fam_IV hCFSG hOrders hSimple hOut hThompson hGruenbergKegel hSuzukiCentralizers
      hQuasisimple hLangSteinberg hUnipotentCount hTorusCount hTorusParametrization hTorusOrder
      hConnectedCentralizers
  | V =>
    exact fam_V hCFSG hOrders hSimple hOut hQuasisimple hLangSteinberg hUnipotentCount
      hTorusCount hTorusParametrization hTorusOrder hConnectedCentralizers hZsigmondy
      hFeitThompson hFrobeniusComplementTwo hCA
  | Gap =>
    exact fam_Gap hCFSG hOrders hSimple hOut hQuasisimple hMultiplier hCA hZsigmondy
      hFeitThompson hFrobeniusComplementTwo hContainments hLandazuriSeitz hC1
  | VIII =>
    exact fam_VIII hCFSG hOrders hSimple hOut
  | T1 =>
    exact fam_T1 hCFSG hOrders hSimple hThompson hGruenbergKegel
  | A =>
    exact fam_A hCFSG hOrders hThompson hGruenbergKegel hUnipotentCount hConnectedCentralizers
  | B =>
    exact fam_B hCFSG hOrders hSimple hOut hFeitThompson hCA
  | C =>
    exact fam_C hCFSG hOrders hSimple hOut hFeitThompson hCA hDickson hCyclicTori hQuasisimple
  | D =>
    exact fam_D hCFSG hOrders hSimple hOut hFeitThompson hCA hUnipotentCount
      hConnectedCentralizers hQuasisimple
  | E =>
    exact fam_E hCFSG hOrders hSimple hOut hThompson hGruenbergKegel hQuasisimple hLangSteinberg
      hUnipotentCount hTorusCount hTorusParametrization hTorusOrder hConnectedCentralizers
      hTorusTables
  | F =>
    exact fam_F hCFSG hOrders hSimple hOut hFeitThompson hCA hDickson hCyclicTori hQuasisimple
  | G =>
    exact fam_G hCFSG hOrders hSimple hOut hFeitThompson hCA hDickson hCyclicTori hQuasisimple
      hLangSteinberg hUnipotentCount hTorusCount hTorusParametrization hTorusOrder
      hConnectedCentralizers
  | M =>
    exact eM hCFSG hOrders hSimple hOut hFeitThompson hCA hQuasisimple hBurnsideFrattini
      hMultiplier hContainments hLandazuriSeitz hSuzukiCentre hDickson hCyclicTori hregion
      hsurvivors

/-- **The Main Theorem** (`Kourovka.MainTheorem`, `External/MainTheorem.lean`): from the 41 external
hypotheses of `ALLOWED.md`, every `G ∈ cl(S)` is simple for every finite simple group `S`. -/
theorem mainTheorem : MainTheorem.{u, v} := mainTheorem_of m_Fam

/-- **The Main Theorem from 33 hypotheses.** Eight of the 41 allowed external hypotheses are not
needed: `Ext_GorensteinWalter`, `Ext_BrauerSuzuki`, `Ext_BurnsidePQ`, `Ext_HallHigman`,
`Ext_BrauerCharacter`, `Ext_Witt`, `Ext_ReflectionStabilizer`, `Ext_StableBorel`. -/
theorem mainTheorem_33 (hCFSG : Ext_CFSG) (hOrders : Ext_Orders) (hSimple : Ext_Simple)
    (hOut : Ext_Out) (hQuasisimple : Ext_Quasisimple) (hMultiplier : Ext_Multiplier)
    (hCA : Ext_CA) (hThompson : Ext_Thompson) (hGruenbergKegel : Ext_GruenbergKegel)
    (hFrobeniusComplementTwo : Ext_FrobeniusComplementTwo) (hFeitThompson : Ext_FeitThompson)
    (hFrobeniusCount : Ext_FrobeniusCount) (hBurnsideFrattini : Ext_BurnsideFrattini)
    (hZsigmondy : Ext_Zsigmondy) (hNagura : Ext_Nagura)
    (hRosserSchoenfeld : Ext_RosserSchoenfeld) (hLangSteinberg : Ext_LangSteinberg)
    (hUnipotentCount : Ext_UnipotentCount) (hTorusCount : Ext_TorusCount)
    (hTorusParametrization : Ext_TorusParametrization) (hTorusOrder : Ext_TorusOrder)
    (hConnectedCentralizers : Ext_ConnectedCentralizers) (hTorusTables : Ext_TorusTables)
    (hBroueMalle : Ext_BroueMalle) (hContainments : Ext_Containments)
    (hLandazuriSeitz : Ext_LandazuriSeitz) (hSuzukiCentre : Ext_SuzukiCentre)
    (hSuzukiCentralizers : Ext_SuzukiCentralizers) (hCyclicTori : Ext_CyclicTori)
    (hDickson : Ext_Dickson) (hregion : Computation_region) (hsurvivors : Computation_survivors)
    (hC1 : Computation_C1)
    (S : Type u) (G : Type v) [Group S] [Group G] [Finite S] [IsSimpleGroup S]
    (hG : Item4.InCl G S) : IsSimpleGroup G := by
  refine assembly hCFSG (fam_Alt hCFSG hOrders hOut hQuasisimple hBroueMalle hCyclicTori
    hDickson hThompson hFeitThompson hFrobeniusCount hNagura hRosserSchoenfeld) (fun P ↦ ?_) S G hG
  cases P with
  | R1 =>
    exact fam_R1 hCFSG hOut hDickson hZsigmondy hThompson hFeitThompson
  | R2 =>
    exact fam_R2 hCFSG hOrders hSimple hQuasisimple hThompson hLangSteinberg hUnipotentCount
      hTorusCount hTorusParametrization hTorusOrder hConnectedCentralizers
  | III =>
    exact fam_III hCFSG hOrders hSimple hOut hCA hZsigmondy hFeitThompson
      hFrobeniusComplementTwo
  | IV =>
    exact fam_IV hCFSG hOrders hSimple hOut hThompson hGruenbergKegel hSuzukiCentralizers
      hQuasisimple hLangSteinberg hUnipotentCount hTorusCount hTorusParametrization hTorusOrder
      hConnectedCentralizers
  | V =>
    exact fam_V hCFSG hOrders hSimple hOut hQuasisimple hLangSteinberg hUnipotentCount
      hTorusCount hTorusParametrization hTorusOrder hConnectedCentralizers hZsigmondy
      hFeitThompson hFrobeniusComplementTwo hCA
  | Gap =>
    exact fam_Gap hCFSG hOrders hSimple hOut hQuasisimple hMultiplier hCA hZsigmondy
      hFeitThompson hFrobeniusComplementTwo hContainments hLandazuriSeitz hC1
  | VIII =>
    exact fam_VIII hCFSG hOrders hSimple hOut
  | T1 =>
    exact fam_T1 hCFSG hOrders hSimple hThompson hGruenbergKegel
  | A =>
    exact fam_A hCFSG hOrders hThompson hGruenbergKegel hUnipotentCount hConnectedCentralizers
  | B =>
    exact fam_B hCFSG hOrders hSimple hOut hFeitThompson hCA
  | C =>
    exact fam_C hCFSG hOrders hSimple hOut hFeitThompson hCA hDickson hCyclicTori hQuasisimple
  | D =>
    exact fam_D hCFSG hOrders hSimple hOut hFeitThompson hCA hUnipotentCount
      hConnectedCentralizers hQuasisimple
  | E =>
    exact fam_E hCFSG hOrders hSimple hOut hThompson hGruenbergKegel hQuasisimple hLangSteinberg
      hUnipotentCount hTorusCount hTorusParametrization hTorusOrder hConnectedCentralizers
      hTorusTables
  | F =>
    exact fam_F hCFSG hOrders hSimple hOut hFeitThompson hCA hDickson hCyclicTori hQuasisimple
  | G =>
    exact fam_G hCFSG hOrders hSimple hOut hFeitThompson hCA hDickson hCyclicTori hQuasisimple
      hLangSteinberg hUnipotentCount hTorusCount hTorusParametrization hTorusOrder
      hConnectedCentralizers
  | M =>
    exact m_Fam hCFSG hOrders hSimple hOut hFeitThompson hCA hQuasisimple hBurnsideFrattini
      hMultiplier hContainments hLandazuriSeitz hSuzukiCentre hDickson hCyclicTori hregion
      hsurvivors

end Kourovka.Blueprint
