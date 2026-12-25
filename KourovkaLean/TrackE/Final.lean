import KourovkaLean.TrackD.CDone
import KourovkaLean.TrackD.CForty
import KourovkaLean.TrackE.FMain
import KourovkaLean.TrackE.HMain

/-!
# TEXTS H and F: the final theorems

`HMain`, `FMain` and `ClGen` take five statements of TEXT C as arguments. They are proved in `TrackD/` and
inserted here, so only the hypotheses `Ext_…` remain.
-/

namespace Kourovka.Blueprint

theorem socle_dvd_done : Socle_dvd := TrackE.socle_dvd TD.c_40

theorem theorem_H_done : Theorem_H :=
  theorem_H TD.c_51 TD.c_52 TD.c_53 TD.c_53_low_done TD.c_40

theorem theorem_F_AB_done : Theorem_F_AB :=
  theorem_F_AB TD.c_51 TD.c_52 TD.c_53 TD.c_53_low_done TD.c_40

theorem theorem_F_C_done : Theorem_F_C :=
  theorem_F_C TD.c_51 TD.c_52 TD.c_53 TD.c_53_low_done TD.c_40

theorem f_Fam_done : F_Fam := f_Fam TD.c_51 TD.c_52 TD.c_53 TD.c_53_low_done TD.c_40

end Kourovka.Blueprint
