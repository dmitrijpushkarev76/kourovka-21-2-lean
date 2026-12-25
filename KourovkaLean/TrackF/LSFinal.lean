import KourovkaLean.TrackF.LSDeg
import KourovkaLean.TrackF.LSNum
import KourovkaLean.TrackF.UniL
import KourovkaLean.TrackF.RadL
import KourovkaLean.TrackF.RankL
import KourovkaLean.TrackF.U4L
import KourovkaLean.TrackF.U6L
import KourovkaLean.TrackF.SzL
import KourovkaLean.TrackF.SM

/-!
# TEXT M, Lemma LS; Statement M and the family `M`
-/

namespace Kourovka.Blueprint

theorem lS_degree : LS_degree :=
  TF.lS_degree_of lS_twistedA lS_radical lS_25 lS_U4 lS_U6 lS_Sz8

theorem lemma_LS : Lemma_LS := TF.lemma_LS_of lS_degree lS_num

theorem m_d : M_d := TF.m_d_of lemma_LS

theorem m_e : M_e := TF.m_e_of lemma_LS

theorem m_filters : M_filters := TF.m_filters_of lemma_LS

theorem m_g : M_g := TF.m_g_of lemma_LS

theorem statement_M : Statement_M := TF.statement_M_of lemma_LS

theorem theorem_M : Theorem_M := TF.theorem_M_of lemma_LS

theorem m_Fam : M_Fam := TF.m_Fam_of lemma_LS

end Kourovka.Blueprint
