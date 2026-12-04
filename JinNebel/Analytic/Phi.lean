import JinNebel.Analytic.Diff
import JinNebel.Analytic.Sinc

/-!
# §5, step 3a: `Ψ_G` as a product of sinc ratios near `0`

With `M = ∏_{j=1}^b (a+j)/j` (`= C(a+b, b)`), `u_j = (a+j)t/2`, `v_j = jt/2`, for `0 < t < 2π/b`:
`Ψ_G(t) = M ∏ sinc(u_j)/sinc(v_j)`. On `(0, 2π/N]` (`N = a + b`):
* `0 ≤ Ψ_G(t) ≤ M exp(-ab(N+1)t²/24)` (sinc inequality);
* `Ψ_G(t) ≥ M (1 - bN²t²/24)`.
-/

namespace JinNebel.Analytic

open Real Finset

/-- `M = ∏_{j<b} (a+j+1)/(j+1)`. -/
noncomputable def Mr (a b : ℕ) : ℝ := ∏ j ∈ range b, (((a : ℝ) + j + 1) / ((j : ℝ) + 1))

theorem Mr_pos (a b : ℕ) : 0 < Mr a b := prod_pos fun j _ => by positivity

theorem sin_pos_of_lt {x : ℝ} (h0 : 0 < x) (h : x < π) : 0 < sin x := sin_pos_of_pos_of_lt_pi h0 h

/-- `Ψ_G = M ∏ sinc(u_j)/sinc(v_j)` for `0 < t < 2π/b`. -/
theorem Psi_eq_sinc (a b : ℕ) {t : ℝ} (ht : 0 < t) (htb : (b : ℝ) * t < 2 * π) :
    Psi (a * b) (G a b) t = Mr a b * ∏ j ∈ range b,
      (sinc (((a : ℝ) + j + 1) * t / 2) / sinc (((j : ℝ) + 1) * t / 2)) := by
  have hv : ∀ j ∈ range b, 0 < sin (((j : ℝ) + 1) * t / 2) := by
    intro j hj
    have hj' : (j : ℝ) + 1 ≤ b := by
      have := mem_range.mp hj; exact_mod_cast this
    exact sin_pos_of_lt (by positivity) (by nlinarith)
  have hP := Psi_G_prod a b t
  have hne : ∏ j ∈ range b, sin (((j : ℝ) + 1) * t / 2) ≠ 0 := (prod_pos hv).ne'
  have e1 : Psi (a * b) (G a b) t = (∏ j ∈ range b, sin (((a : ℝ) + j + 1) * t / 2)) /
      ∏ j ∈ range b, sin (((j : ℝ) + 1) * t / 2) := by
    rw [← hP, mul_div_assoc, div_self hne, mul_one]
  rw [e1, Mr, ← prod_mul_distrib, ← prod_div_distrib]
  refine prod_congr rfl fun j hj => ?_
  have hu0 : ((a : ℝ) + j + 1) * t / 2 ≠ 0 := by positivity
  have hv0 : ((j : ℝ) + 1) * t / 2 ≠ 0 := by positivity
  rw [sinc_of_ne_zero hu0, sinc_of_ne_zero hv0]
  have := (hv j hj).ne'
  field_simp

theorem sinc_nonneg_of_le_pi {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ π) : 0 ≤ sinc x := by
  rcases eq_or_lt_of_le h0 with rfl | h0
  · simp
  · rw [sinc_of_ne_zero h0.ne']; exact div_nonneg (sin_nonneg_of_nonneg_of_le_pi h0.le h) h0.le

theorem sinc_pos_of_lt_pi {x : ℝ} (h0 : 0 ≤ x) (h : x < π) : 0 < sinc x :=
  sinc_pos (by rw [abs_of_nonneg h0]; exact h)

theorem one_sub_sq_div_six_le_sinc {x : ℝ} (h0 : 0 ≤ x) : 1 - x ^ 2 / 6 ≤ sinc x := by
  rcases eq_or_lt_of_le h0 with rfl | h0
  · simp
  · rw [sinc_of_ne_zero h0.ne', le_div_iff₀ h0]
    have := sin_ge_sub_cube h0.le
    nlinarith

/-- `∏ y_j ≥ 1 - Σ x_j` when `y_j ∈ [0,1]`, `y_j ≥ 1 - x_j`. -/
theorem prod_ge_one_sub_sum {ι : Type*} (s : Finset ι) (x y : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ y i)
    (h1 : ∀ i ∈ s, y i ≤ 1) (h : ∀ i ∈ s, 1 - x i ≤ y i) :
    1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, y i ∧ ∏ i ∈ s, y i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun j hj => h0 j (mem_insert_of_mem hj))
      (fun j hj => h1 j (mem_insert_of_mem hj)) (fun j hj => h j (mem_insert_of_mem hj))
    rw [prod_insert hi, sum_insert hi]
    have hy0 := h0 i (mem_insert_self i s)
    have hy1 := h1 i (mem_insert_self i s)
    have hy := h i (mem_insert_self i s)
    have hP0 : 0 ≤ ∏ j ∈ s, y j := prod_nonneg fun j hj => h0 j (mem_insert_of_mem hj)
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr hy1) (sub_nonneg.mpr ih2)]
    · nlinarith

/-- The factors on `(0, 2π/N]`. -/
theorem ratio_bounds (a b j : ℕ) (hj : j < b) (ha1 : 1 ≤ a) {t : ℝ} (ht : 0 < t)
    (htN : ((a : ℝ) + b) * t ≤ 2 * π) :
    0 ≤ sinc (((a : ℝ) + j + 1) * t / 2) / sinc (((j : ℝ) + 1) * t / 2) ∧
    sinc (((a : ℝ) + j + 1) * t / 2) / sinc (((j : ℝ) + 1) * t / 2) ≤
      exp (-((((a : ℝ) + j + 1) * t / 2) ^ 2 - (((j : ℝ) + 1) * t / 2) ^ 2) / 6) ∧
    sinc (((a : ℝ) + j + 1) * t / 2) ≤ sinc (((a : ℝ) + j + 1) * t / 2) / sinc (((j : ℝ) + 1) * t / 2) := by
  have hj' : (j : ℝ) + 1 ≤ b := by exact_mod_cast hj
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hu : ((a : ℝ) + j + 1) * t / 2 ≤ π := by nlinarith
  have hv0 : 0 ≤ ((j : ℝ) + 1) * t / 2 := by positivity
  have hvu : ((j : ℝ) + 1) * t / 2 ≤ ((a : ℝ) + j + 1) * t / 2 := by nlinarith
  have hvpi : ((j : ℝ) + 1) * t / 2 < π := by
    have : (1 : ℝ) ≤ a := by exact_mod_cast ha1
    nlinarith [Real.pi_pos]
  have hsv := sinc_pos_of_lt_pi hv0 hvpi
  have hsu := sinc_nonneg_of_le_pi (hv0.trans hvu) hu
  refine ⟨div_nonneg hsu hsv.le, ?_, ?_⟩
  · rw [div_le_iff₀ hsv]
    have := sinc_le_sinc_mul_exp hv0 hvu hu
    linarith
  · rw [le_div_iff₀ hsv]
    exact mul_le_of_le_one_right hsu (sinc_le_one _)

/-- Gaussian upper bound and nonnegativity on `(0, 2π/N]`. -/
theorem Psi_gauss (a b : ℕ) {t : ℝ} (ht : 0 < t) (htN : ((a : ℝ) + b) * t ≤ 2 * π) (hb : 1 ≤ b)
    (ha : 1 ≤ a) :
    0 ≤ Psi (a * b) (G a b) t ∧
      Psi (a * b) (G a b) t ≤ Mr a b * exp (-((a : ℝ) * b * (a + b + 1) * t ^ 2 / 24)) := by
  have htb : (b : ℝ) * t < 2 * π := by
    have : (1 : ℝ) ≤ a := by exact_mod_cast ha
    nlinarith
  rw [Psi_eq_sinc a b ht htb]
  have hM := Mr_pos a b
  refine ⟨mul_nonneg hM.le (prod_nonneg fun j hj => (ratio_bounds a b j (mem_range.mp hj) ha ht htN).1), ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ hM.le
  calc ∏ j ∈ range b, (sinc (((a : ℝ) + j + 1) * t / 2) / sinc (((j : ℝ) + 1) * t / 2))
      ≤ ∏ j ∈ range b, exp (-((((a : ℝ) + j + 1) * t / 2) ^ 2 - (((j : ℝ) + 1) * t / 2) ^ 2) / 6) :=
        prod_le_prod₀ (fun j hj => (ratio_bounds a b j (mem_range.mp hj) ha ht htN).1)
          (fun j hj => (ratio_bounds a b j (mem_range.mp hj) ha ht htN).2.1)
    _ = exp (-((a : ℝ) * b * (a + b + 1) * t ^ 2 / 24)) := by
        rw [← exp_sum]
        congr 1
        have : ∀ j ∈ range b, -((((a : ℝ) + j + 1) * t / 2) ^ 2 - (((j : ℝ) + 1) * t / 2) ^ 2) / 6 =
            -((a : ℝ) ^ 2 * t ^ 2 / 24) - (a : ℝ) * t ^ 2 / 12 * ((j : ℝ) + 1) := fun j _ => by ring
        have hs : (∑ i ∈ range b, (i : ℝ)) = (b : ℝ) * (b - 1) / 2 := by
          have h := Finset.sum_range_id_mul_two b
          have h2 : ((∑ i ∈ range b, i : ℕ) : ℝ) * 2 = (b : ℝ) * ((b - 1 : ℕ) : ℝ) := by
            exact_mod_cast h
          rw [Nat.cast_sum, Nat.cast_sub hb, Nat.cast_one] at h2
          linarith
        rw [sum_congr rfl this, sum_sub_distrib, sum_const, card_range, ← mul_sum, sum_add_distrib,
          sum_const, card_range, hs]
        simp only [nsmul_eq_mul]
        ring

/-- Lower bound near `0`: `Ψ_G(t) ≥ M (1 - bN²t²/24)` on `(0, 2π/N]`. -/
theorem Psi_lower (a b : ℕ) {t : ℝ} (ht : 0 < t) (htN : ((a : ℝ) + b) * t ≤ 2 * π)
    (ha : 1 ≤ a) :
    Mr a b * (1 - (b : ℝ) * ((a : ℝ) + b) ^ 2 * t ^ 2 / 24) ≤ Psi (a * b) (G a b) t := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have htb : (b : ℝ) * t < 2 * π := by nlinarith
  rw [Psi_eq_sinc a b ht htb]
  refine mul_le_mul_of_nonneg_left ?_ (Mr_pos a b).le
  have hpb := prod_ge_one_sub_sum (range b) (fun j => (((a : ℝ) + j + 1) * t / 2) ^ 2 / 6)
    (fun j => sinc (((a : ℝ) + j + 1) * t / 2))
    (fun j hj => sinc_nonneg_of_le_pi (by positivity) (by
          have : (j : ℝ) + 1 ≤ b := by exact_mod_cast mem_range.mp hj
          nlinarith))
    (fun j _ => sinc_le_one _) (fun j _ => one_sub_sq_div_six_le_sinc (by positivity))
  have hsum : ∑ j ∈ range b, (((a : ℝ) + j + 1) * t / 2) ^ 2 / 6 ≤
      (b : ℝ) * ((a : ℝ) + b) ^ 2 * t ^ 2 / 24 := by
    have : ∀ j ∈ range b, (((a : ℝ) + j + 1) * t / 2) ^ 2 / 6 ≤ ((a : ℝ) + b) ^ 2 * t ^ 2 / 24 := by
      intro j hj
      have : (j : ℝ) + 1 ≤ b := by exact_mod_cast mem_range.mp hj
      have h1 : ((a : ℝ) + j + 1) * t ≤ ((a : ℝ) + b) * t := by nlinarith
      have h2 : 0 ≤ ((a : ℝ) + j + 1) * t := by positivity
      nlinarith
    calc _ ≤ ∑ j ∈ range b, ((a : ℝ) + b) ^ 2 * t ^ 2 / 24 := sum_le_sum this
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring
  calc 1 - (b : ℝ) * ((a : ℝ) + b) ^ 2 * t ^ 2 / 24
      ≤ 1 - ∑ j ∈ range b, (((a : ℝ) + j + 1) * t / 2) ^ 2 / 6 := by linarith
    _ ≤ ∏ j ∈ range b, sinc (((a : ℝ) + j + 1) * t / 2) := hpb.1
    _ ≤ _ := prod_le_prod₀ (fun j hj => by
          have : (j : ℝ) + 1 ≤ b := by exact_mod_cast mem_range.mp hj
          exact sinc_nonneg_of_le_pi (by positivity) (by nlinarith))
        (fun j hj => (ratio_bounds a b j (mem_range.mp hj) ha ht htN).2.2)

end JinNebel.Analytic
