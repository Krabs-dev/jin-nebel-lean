import JinNebel.Height4
import JinNebel.CertRun

/-!
# Assembly

`RectUnimodal₂` (property (1) for the shifts `d = b + 1`, `d = a + 1`) splits into
* `b ≤ 3`, all widths, and `b = 4`, `a ≥ 140`: §3 (`SmallHeights.lean`, `Height4.lean`), proved;
* `4 ≤ b ≤ 35`, `a < thr b`: §6 (`CertRun.lean`, `decide +kernel`), proved;
* `5 ≤ b ≤ 10`, `a ≥ thr b`: §4 (`MidRegime`);
* `b ≥ 11`, `a ≥ thr b` (`a ≥ b` when `b ≥ 36`): §5 (`FourierRegime`).
-/

namespace JinNebel

open Polynomial

/-- §4: heights `5 ≤ b ≤ 10` above the thresholds. -/
def MidRegime : Prop :=
  ∀ a b d : ℕ, 5 ≤ b → b ≤ 10 → thr b ≤ a → (d = b + 1 ∨ d = a + 1) → Target a b d

/-- §5: heights `b ≥ 11` above the thresholds (all `a ≥ b` once `b ≥ 36`). -/
def FourierRegime : Prop :=
  ∀ a b d : ℕ, 11 ≤ b → b ≤ a → (b ≤ 35 → thr b ≤ a) → (d = b + 1 ∨ d = a + 1) → Target a b d

theorem small_target (a b d : ℕ) (hb1 : 1 ≤ b) (hb : b ≤ 4) (hba : b ≤ a)
    (hd : d = b + 1 ∨ d = a + 1) : Target a b d := by
  interval_cases b
  · exact target_of_crit (crit_one a d (by omega))
  · exact target_of_crit (crit_two a d hba (by omega))
  · exact target_of_crit (crit_three a d hba hd)
  · by_cases ha : 140 ≤ a
    · exact target_of_crit (crit_four a d ha hd)
    · have := cert_finite (b := 4) le_rfl (by norm_num) hba (by simp [thr]; omega)
      rcases hd with rfl | rfl
      · exact this.1
      · exact this.2

theorem main_of_analytic (H3 : MidRegime) (H4 : FourierRegime) : Conjecture := by
  refine main_of_rect₂ fun a b d hb hba hd => ?_
  by_cases h4 : b ≤ 4
  · exact small_target a b d hb h4 hba hd
  by_cases h35 : b ≤ 35
  · by_cases hthr : a < thr b
    · have := cert_finite (by omega) h35 hba hthr
      rcases hd with rfl | rfl
      · exact this.1
      · exact this.2
    · by_cases h10 : b ≤ 10
      · exact H3 a b d (by omega) h10 (by omega) hd
      · exact H4 a b d (by omega) hba (fun _ => by omega) hd
  · exact H4 a b d (by omega) hba (fun h => absurd h h35) hd

end JinNebel
