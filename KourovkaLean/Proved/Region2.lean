import Mathlib.Data.Nat.Totient
import KourovkaLean.Proved.Region1

/-!
# The region computation, part 2: a table of Euler's function

The values `φ(k)`, `k < 440`, as the digits of one number in base 512. The table is verified by the
kernel.
-/

namespace Kourovka.Proved.Reg

/-- `∑_{k < 440} φ(k) 512 ^ k`. -/
def totTable : ℕ :=
  10262832916925212596401582386864856936160941840396770181580335312453845513539657536960095518542735326452211662383538085706952059357853371103058353054530376704373169123366943247705461902699404795528251745589129047984659321215763483526232075652180684583457551805012696917046502940002579331526491101385924677972882941310205529741479488164921795219248717417673578368206576831599772386341034773050156647502702336334946920702284386145932147809492532923624349080519431605268698603933287040260800083540732461615693547789355728187473998851632960949911990208927563490009513187898484026675103387795026952122215256705762007335162848903067907308185277059158285395956886678174906107688512817534083363373442372486330206239389038165317850863694983022917526587645443365843167398094441692638225701891044377442672621284579411287431000170245260258694741506817293834633640487533052044975685166961602540982133899419209326723981168238979517068249250879785468364421328352116051497149896959291609504467640109466388202233927976371218129323207762286794891675956557524995733974077727348352652483704780359220875178694634825902956940754657457187145798301470843821545463297714141267404026048633632723002584288812618085564928

/-- `φ(k)` for `k < 440`, read from the table. -/
def tot (k : ℕ) : ℕ := totTable / 512 ^ k % 512

/-- The number of `a < m` with `gcd(k, a) = 1`. -/
def cnt (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => cond (Nat.beq (Nat.gcd k m) 1) (cnt k m + 1) (cnt k m)

theorem cnt_eq (k m : ℕ) : cnt k m = ((Finset.range m).filter k.Coprime).card := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [cnt, Finset.range_add_one, Finset.filter_insert, ih]
    by_cases h : Nat.gcd k m = 1
    · rw [ite_eq_left h, Finset.card_insert_of_notMem (by simp), h]
      rfl
    · have h1 : Nat.beq (Nat.gcd k m) 1 = false :=
        Bool.eq_false_iff.2 fun h2 ↦ h (Nat.eq_of_beq_eq_true h2)
      rw [ite_eq_right h, h1]
      rfl

theorem table1 : allB 250 (fun k ↦ Nat.beq (cnt k k) (tot k)) = true := by decide +kernel

theorem table2 : allB 110 (fun i ↦ Nat.beq (cnt (i + 250) (i + 250)) (tot (i + 250))) = true := by
  decide +kernel

theorem table3 : allB 80 (fun i ↦ Nat.beq (cnt (i + 360) (i + 360)) (tot (i + 360))) = true := by
  decide +kernel

theorem totient_eq {k : ℕ} (hk : k < 440) : Nat.totient k = tot k := by
  have h : cnt k k = tot k := by
    rcases Nat.lt_or_ge k 250 with h1 | h1
    · exact Nat.eq_of_beq_eq_true (allB_sound table1 k h1)
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h1
      rcases Nat.lt_or_ge i 110 with h2 | h2
      · exact Nat.eq_of_beq_eq_true (allB_sound table2 i h2)
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h2
        exact Nat.eq_of_beq_eq_true (allB_sound table3 j (by omega))
  rw [← h, cnt_eq]
  rfl

end Kourovka.Proved.Reg
