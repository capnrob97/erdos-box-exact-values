import TallBox.Mid6Light
import TallBox.Mid6S2Lemmas
import TallBox.Mid6S2HpA
import TallBox.Mid6S2HpB
import TallBox.Mid6S2Two
import TallBox.Mid6S2One
import TallBox.Mid6S2Zero

namespace TallBox.Mid

/-! Written by Clyde. The 114 per-p lightPair theorems, joined into `lightCheck1 s2 = true`, then bridged
to `check1`. The literal list equality comes from `Mid6S2Lemmas`; each leaf is closed by
the corresponding `hp<i>` theorem (defeq unfolds the private `s2v`/`s2r` defs). -/

set_option Elab.async false

theorem lightCheck1_s2 : lightCheck1 (lcode 7 27 29 30) (lcount 7 27 29 30) = true := by
  rw [lightCheck1_eq_all_lightPair, lightP_eq_literals]
  simp only [List.all_cons, List.all_nil]
  exact Bool.and_eq_true_iff.mpr ⟨hp0, Bool.and_eq_true_iff.mpr ⟨hp1, Bool.and_eq_true_iff.mpr ⟨hp2, Bool.and_eq_true_iff.mpr ⟨hp3, Bool.and_eq_true_iff.mpr ⟨hp4, Bool.and_eq_true_iff.mpr ⟨hp5, Bool.and_eq_true_iff.mpr ⟨hp6, Bool.and_eq_true_iff.mpr ⟨hp7, Bool.and_eq_true_iff.mpr ⟨hp8, Bool.and_eq_true_iff.mpr ⟨hp9, Bool.and_eq_true_iff.mpr ⟨hp10, Bool.and_eq_true_iff.mpr ⟨hp11, Bool.and_eq_true_iff.mpr ⟨hp12, Bool.and_eq_true_iff.mpr ⟨hp13, Bool.and_eq_true_iff.mpr ⟨hp14, Bool.and_eq_true_iff.mpr ⟨hp15, Bool.and_eq_true_iff.mpr ⟨hp16, Bool.and_eq_true_iff.mpr ⟨hp17, Bool.and_eq_true_iff.mpr ⟨hp18, Bool.and_eq_true_iff.mpr ⟨hp19, Bool.and_eq_true_iff.mpr ⟨hp20, Bool.and_eq_true_iff.mpr ⟨hp21, Bool.and_eq_true_iff.mpr ⟨hp22, Bool.and_eq_true_iff.mpr ⟨hp23, Bool.and_eq_true_iff.mpr ⟨hp24, Bool.and_eq_true_iff.mpr ⟨hp25, Bool.and_eq_true_iff.mpr ⟨hp26, Bool.and_eq_true_iff.mpr ⟨hp27, Bool.and_eq_true_iff.mpr ⟨hp28, Bool.and_eq_true_iff.mpr ⟨hp29, Bool.and_eq_true_iff.mpr ⟨hp30, Bool.and_eq_true_iff.mpr ⟨hp31, Bool.and_eq_true_iff.mpr ⟨hp32, Bool.and_eq_true_iff.mpr ⟨hp33, Bool.and_eq_true_iff.mpr ⟨hp34, Bool.and_eq_true_iff.mpr ⟨hp35, Bool.and_eq_true_iff.mpr ⟨hp36, Bool.and_eq_true_iff.mpr ⟨hp37, Bool.and_eq_true_iff.mpr ⟨hp38, Bool.and_eq_true_iff.mpr ⟨hp39, Bool.and_eq_true_iff.mpr ⟨hp40, Bool.and_eq_true_iff.mpr ⟨hp41, Bool.and_eq_true_iff.mpr ⟨hp42, Bool.and_eq_true_iff.mpr ⟨hp43, Bool.and_eq_true_iff.mpr ⟨hp44, Bool.and_eq_true_iff.mpr ⟨hp45, Bool.and_eq_true_iff.mpr ⟨hp46, Bool.and_eq_true_iff.mpr ⟨hp47, Bool.and_eq_true_iff.mpr ⟨hp48, Bool.and_eq_true_iff.mpr ⟨hp49, Bool.and_eq_true_iff.mpr ⟨hp50, Bool.and_eq_true_iff.mpr ⟨hp51, Bool.and_eq_true_iff.mpr ⟨hp52, Bool.and_eq_true_iff.mpr ⟨hp53, Bool.and_eq_true_iff.mpr ⟨hp54, Bool.and_eq_true_iff.mpr ⟨hp55, Bool.and_eq_true_iff.mpr ⟨hp56, Bool.and_eq_true_iff.mpr ⟨hp57, Bool.and_eq_true_iff.mpr ⟨hp58, Bool.and_eq_true_iff.mpr ⟨hp59, Bool.and_eq_true_iff.mpr ⟨hp60, Bool.and_eq_true_iff.mpr ⟨hp61, Bool.and_eq_true_iff.mpr ⟨hp62, Bool.and_eq_true_iff.mpr ⟨hp63, Bool.and_eq_true_iff.mpr ⟨hp64, Bool.and_eq_true_iff.mpr ⟨hp65, Bool.and_eq_true_iff.mpr ⟨hp66, Bool.and_eq_true_iff.mpr ⟨hp67, Bool.and_eq_true_iff.mpr ⟨hp68, Bool.and_eq_true_iff.mpr ⟨hp69, Bool.and_eq_true_iff.mpr ⟨hp70, Bool.and_eq_true_iff.mpr ⟨hp71, Bool.and_eq_true_iff.mpr ⟨hp72, Bool.and_eq_true_iff.mpr ⟨hp73, Bool.and_eq_true_iff.mpr ⟨hp74, Bool.and_eq_true_iff.mpr ⟨hp75, Bool.and_eq_true_iff.mpr ⟨hp76, Bool.and_eq_true_iff.mpr ⟨hp77, Bool.and_eq_true_iff.mpr ⟨hp78, Bool.and_eq_true_iff.mpr ⟨hp79, Bool.and_eq_true_iff.mpr ⟨hp80, Bool.and_eq_true_iff.mpr ⟨hp81, Bool.and_eq_true_iff.mpr ⟨hp82, Bool.and_eq_true_iff.mpr ⟨hp83, Bool.and_eq_true_iff.mpr ⟨hp84, Bool.and_eq_true_iff.mpr ⟨hp85, Bool.and_eq_true_iff.mpr ⟨hp86, Bool.and_eq_true_iff.mpr ⟨hp87, Bool.and_eq_true_iff.mpr ⟨hp88, Bool.and_eq_true_iff.mpr ⟨hp89, Bool.and_eq_true_iff.mpr ⟨hp90, Bool.and_eq_true_iff.mpr ⟨hp91, Bool.and_eq_true_iff.mpr ⟨hp92, Bool.and_eq_true_iff.mpr ⟨hp93, Bool.and_eq_true_iff.mpr ⟨hp94, Bool.and_eq_true_iff.mpr ⟨hp95, Bool.and_eq_true_iff.mpr ⟨hp96, Bool.and_eq_true_iff.mpr ⟨hp97, Bool.and_eq_true_iff.mpr ⟨hp98, Bool.and_eq_true_iff.mpr ⟨hp99, Bool.and_eq_true_iff.mpr ⟨hp100, Bool.and_eq_true_iff.mpr ⟨hp101, Bool.and_eq_true_iff.mpr ⟨hp102, Bool.and_eq_true_iff.mpr ⟨hp103, Bool.and_eq_true_iff.mpr ⟨hp104, Bool.and_eq_true_iff.mpr ⟨hp105, Bool.and_eq_true_iff.mpr ⟨hp106, Bool.and_eq_true_iff.mpr ⟨hp107, Bool.and_eq_true_iff.mpr ⟨hp108, Bool.and_eq_true_iff.mpr ⟨hp109, Bool.and_eq_true_iff.mpr ⟨hp110, Bool.and_eq_true_iff.mpr ⟨hp111, Bool.and_eq_true_iff.mpr ⟨hp112, Bool.and_eq_true_iff.mpr ⟨hp113, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 1000000 in
/-- `check1 7 27 29 30 = true` (statement unchanged from the original file). -/
theorem start_ok_2 : check1 7 27 29 30 = true := by
  exact step_of_lightCheck1 lightCheck1_s2

end TallBox.Mid
