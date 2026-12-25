import KourovkaLean.TrackC.LemmaVII3
import KourovkaLean.TrackC.TwistedA

/-!
# Vol. II, Part VII: Lemma VII.3, Propositions 7, 8 and the Gap Lemma

The theorems of `LemmaVII3.lean` take the statement on `PSU_{l+1}(Q)` as an argument. It is proved in
`TwistedA.lean` as `vii3_twistedA` and inserted here.
-/

namespace Kourovka.Blueprint

theorem lemma_VII3 : Lemma_VII3 := lemma_VII3_of vii3_twistedA

theorem cor_VII3 : Cor_VII3 := cor_VII3_of_twistedA vii3_twistedA

theorem prop_7 : Prop_7 := prop_7_of_twistedA vii3_twistedA

theorem prop_8 : Prop_8 := prop_8_of_twistedA vii3_twistedA

theorem gap_Lemma : Gap_Lemma := gap_Lemma_of_twistedA vii3_twistedA

end Kourovka.Blueprint
