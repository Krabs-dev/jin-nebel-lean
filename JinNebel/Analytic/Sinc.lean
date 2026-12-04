import Mathlib

/-!
# §5, elementary inequalities on `sinc`

`sinc u ≤ sinc v · exp(-(u² - v²)/6)` for `0 ≤ v ≤ u ≤ π` (Lemma 5.2 of the note), from
`sin x - x cos x ≥ (x²/3) sin x` on `[0, π]`.
-/

namespace JinNebel.Analytic

open Real Set

theorem sin_sub_mul_cos_nonneg {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ π) : 0 ≤ sin x - x * cos x := by
  have hmono : MonotoneOn (fun x => sin x - x * cos x) (Icc 0 π) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 π) (by fun_prop) (by fun_prop) ?_
    intro y hy
    rw [interior_Icc] at hy
    have hd : HasDerivAt (fun x => sin x - x * cos x) (y * sin y) y := by
      have := ((hasDerivAt_sin y).sub ((hasDerivAt_id' y).mul (hasDerivAt_cos y)))
      convert this using 1; ring
    rw [hd.deriv]
    exact mul_nonneg hy.1.le (sin_nonneg_of_nonneg_of_le_pi hy.1.le hy.2.le)
  have := hmono ⟨le_rfl, pi_pos.le⟩ ⟨h0, hx⟩ h0
  simpa using this

theorem sin_sub_mul_cos_ge {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ π) :
    x ^ 2 / 3 * sin x ≤ sin x - x * cos x := by
  have hmono : MonotoneOn (fun x => sin x - x * cos x - x ^ 2 / 3 * sin x) (Icc 0 π) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 π) (by fun_prop) (by fun_prop) ?_
    intro y hy
    rw [interior_Icc] at hy
    have hd : HasDerivAt (fun x => sin x - x * cos x - x ^ 2 / 3 * sin x)
        (y / 3 * (sin y - y * cos y)) y := by
      have h1 := (hasDerivAt_sin y).sub ((hasDerivAt_id' y).mul (hasDerivAt_cos y))
      have h2 := ((hasDerivAt_pow 2 y).div_const 3).mul (hasDerivAt_sin y)
      convert h1.sub h2 using 1; simp only [Nat.cast_ofNat]; ring
    rw [hd.deriv]
    exact mul_nonneg (by linarith [hy.1]) (sin_sub_mul_cos_nonneg hy.1.le hy.2.le)
  have := hmono ⟨le_rfl, pi_pos.le⟩ ⟨h0, hx⟩ h0
  simp at this
  linarith

/-- `sinc x · exp(x²/6)` is antitone on `[0, π]`. -/
theorem sinc_mul_exp_antitoneOn :
    AntitoneOn (fun x => sinc x * exp (x ^ 2 / 6)) (Icc 0 π) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 π)
    ((continuous_sinc.mul (by fun_prop)).continuousOn) ?_ ?_
  · intro y hy
    rw [interior_Icc] at hy
    have : (fun x => sinc x * exp (x ^ 2 / 6)) =ᶠ[nhds y] fun x => sin x / x * exp (x ^ 2 / 6) := by
      filter_upwards [lt_mem_nhds hy.1] with x hx
      rw [sinc_of_ne_zero hx.ne']
    exact (((hasDerivAt_sin y).div (hasDerivAt_id y) hy.1.ne').mul
      (((hasDerivAt_pow 2 y).div_const 6).exp)).differentiableAt.congr_of_eventuallyEq this
      |>.differentiableWithinAt
  · intro y hy
    rw [interior_Icc] at hy
    have hy0 : y ≠ 0 := hy.1.ne'
    have : (fun x => sinc x * exp (x ^ 2 / 6)) =ᶠ[nhds y] fun x => sin x / x * exp (x ^ 2 / 6) := by
      filter_upwards [lt_mem_nhds hy.1] with x hx
      rw [sinc_of_ne_zero hx.ne']
    have hd := (((hasDerivAt_sin y).div (hasDerivAt_id y) hy0).mul
      (((hasDerivAt_pow 2 y).div_const 6).exp)).congr_of_eventuallyEq this
    rw [hd.deriv]
    have key := sin_sub_mul_cos_ge hy.1.le hy.2.le
    have he := exp_pos (y ^ 2 / 6)
    have hy2 : 0 < y ^ 2 := by positivity
    simp only [id, Pi.div_apply, Nat.cast_ofNat]
    rw [show (cos y * y - sin y * 1) / y ^ 2 * exp (y ^ 2 / 6) +
        sin y / y * (exp (y ^ 2 / 6) * (↑2 * y ^ (2 - 1) / 6)) =
        exp (y ^ 2 / 6) / y ^ 2 * (y * cos y - sin y + y ^ 2 / 3 * sin y) by
      field_simp; ring]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)

/-- Lemma 5.2 of the note: `sinc u ≤ sinc v · exp(-(u²-v²)/6)` for `0 ≤ v ≤ u ≤ π`. -/
theorem sinc_le_sinc_mul_exp {u v : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u) (hu : u ≤ π) :
    sinc u ≤ sinc v * exp (-(u ^ 2 - v ^ 2) / 6) := by
  have := sinc_mul_exp_antitoneOn ⟨hv, hvu.trans hu⟩ ⟨hv.trans hvu, hu⟩ hvu
  simp only at this
  have he : exp (-(u ^ 2 - v ^ 2) / 6) = exp (v ^ 2 / 6) / exp (u ^ 2 / 6) := by
    rw [← exp_sub]; ring_nf
  rw [he, mul_div_assoc', le_div_iff₀ (exp_pos _)]
  linarith

end JinNebel.Analytic
