import JinNebel.CertCore

/-!
# §6, run: the finite certificate, checked by the kernel

The packed checker of `CertCore.lean` is run by `decide +kernel`: the kernel evaluates
`run … = true` by itself (arithmetic on `Nat` literals is done with GMP inside the kernel).
**No `native_decide`, no `Lean.ofReduceBool`.** The range `4 ≤ b ≤ 35`, `b ≤ a < thr b` is
cut in chunks, each restarting from row `0` with a slot width `W` adapted to the size of the
coefficients (`4 · C(a+b, b) < 2^(W-1)` is itself checked by `chk`).
-/

namespace JinNebel

theorem chunk1 : run 190 0 300 (rowAt 190 0 (List.replicate 36 1)) = true := by decide +kernel
theorem chunk2 : run 190 300 130 (rowAt 190 300 (List.replicate 36 1)) = true := by decide +kernel
theorem chunk3 : run 190 430 95 (rowAt 190 430 (List.replicate 36 1)) = true := by decide +kernel
theorem chunk4 : run 93 525 564 (rowAt 93 525 (List.replicate 14 1)) = true := by decide +kernel
theorem chunk5 : run 60 1089 909 (rowAt 60 1089 (List.replicate 7 1)) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem thr_split {a b : ℕ} (h35 : b ≤ 35) (hab : a < thr b) :
    a < 525 ∨ (a < 1089 ∧ b ≤ 13) ∨ (a < 1998 ∧ b ≤ 6) := by
  unfold thr at hab; split_ifs at hab <;> omega

/-- The finite part of property (1), for the two shifts used. -/
theorem cert_finite {a b : ℕ} (h4 : 4 ≤ b) (h35 : b ≤ 35) (hba : b ≤ a) (hab : a < thr b) :
    Target a b (b + 1) ∧ Target a b (a + 1) := by
  have low : a < 525 → Target a b (b + 1) ∧ Target a b (a + 1) := fun h => by
    by_cases h1 : a < 300
    · exact chunk_sound chunk1 a (by omega) (by omega) b h35 h4 hba hab
    by_cases h2 : a < 430
    · exact chunk_sound chunk2 a (by omega) (by omega) b h35 h4 hba hab
    · exact chunk_sound chunk3 a (by omega) (by omega) b h35 h4 hba hab
  rcases thr_split h35 hab with h | ⟨h, hb⟩ | ⟨h, hb⟩
  · exact low h
  · by_cases h1 : a < 525
    · exact low h1
    · exact chunk_sound chunk4 a (by omega) (by omega) b hb h4 hba hab
  · by_cases h1 : a < 525
    · exact low h1
    by_cases h2 : a < 1089
    · exact chunk_sound chunk4 a (by omega) (by omega) b (by omega) h4 hba hab
    · exact chunk_sound chunk5 a (by omega) (by omega) b hb h4 hba hab

end JinNebel
