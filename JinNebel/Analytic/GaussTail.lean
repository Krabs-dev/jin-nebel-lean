import JinNebel.Analytic.Tails

/-!
# §5, step 4a: the first (Gaussian) tail `[π/(a+1), 2π/N]`

`∫ fI ≥ -(M z / N³) (6π + 72/(πb))/(W² b) (2/3)^b` for `W ≤ a/N`
(primitive `F(t) = -(t/(2c) + 1/(4c² t_p)) e^{-ct²}`, `c = ab(N+1)/24`, and `e^{π²/24} ≥ 3/2`).
-/

namespace JinNebel.Analytic

open Real Finset MeasureTheory

/-- Integral bounded by a primitive of a pointwise majorant. -/
theorem integral_le_antideriv {h F F' : ℝ → ℝ} {α β : ℝ} (hαβ : α ≤ β)
    (hF : ∀ t ∈ Set.Icc α β, HasDerivAt F (F' t) t) (hF' : ContinuousOn F' (Set.Icc α β))
    (hh : IntervalIntegrable h volume α β) (hle : ∀ t ∈ Set.Icc α β, h t ≤ F' t) :
    ∫ t in α..β, h t ≤ F β - F α := by
  have hI : IntervalIntegrable F' volume α β := by
    apply ContinuousOn.intervalIntegrable; rwa [Set.uIcc_of_le hαβ]
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (by rwa [Set.uIcc_of_le hαβ]) hI]
  exact intervalIntegral.integral_mono_on hαβ hh hI hle

theorem exp_pi_sq_div_24 : (3 / 2 : ℝ) ≤ exp (π ^ 2 / 24) := by
  have hx : (41 / 100 : ℝ) ≤ π ^ 2 / 24 := by nlinarith [pi_gt_d2]
  have h := sum_le_exp_of_nonneg (x := (41 / 100 : ℝ)) (by norm_num) 4
  simp only [sum_range_succ, sum_range_zero, Nat.factorial] at h
  norm_num at h
  exact (by linarith : (3 / 2 : ℝ) ≤ exp (41 / 100)).trans (exp_le_exp.mpr hx)

/-- `exp(-b π²/24) ≤ (2/3)^b`. -/
theorem exp_neg_b_pi (b : ℕ) : exp (-((b : ℝ) * π ^ 2 / 24)) ≤ (2 / 3 : ℝ) ^ b := by
  rw [show -((b : ℝ) * π ^ 2 / 24) = (b : ℝ) * (-(π ^ 2 / 24)) by ring, exp_nat_mul,
    exp_neg]
  apply pow_le_pow_left₀ (by positivity)
  rw [inv_le_comm₀ (exp_pos _) (by norm_num)]
  have := exp_pi_sq_div_24
  norm_num at this ⊢
  linarith

theorem gauss_integral {c tp t1 : ℝ} (hc : 0 < c) (htp : 0 < tp) (h : tp ≤ t1) :
    ∫ t in tp..t1, t ^ 2 * exp (-(c * t ^ 2)) ≤ (tp / (2 * c) + 1 / (4 * c ^ 2 * tp)) * exp (-(c * tp ^ 2)) := by
  set F : ℝ → ℝ := fun t => -((t / (2 * c) + 1 / (4 * c ^ 2 * tp)) * exp (-(c * t ^ 2)))
  set F' : ℝ → ℝ := fun t => exp (-(c * t ^ 2)) * (t ^ 2 - 1 / (2 * c) + t / (2 * c * tp))
  have hF : ∀ t ∈ Set.Icc tp t1, HasDerivAt F (F' t) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => -(c * t ^ 2)) (-(c * (2 * t))) t := by
      have := ((hasDerivAt_pow 2 t).const_mul c).neg
      convert this using 1
      simp
    have h2 := h1.exp
    have h3 : HasDerivAt (fun t : ℝ => t / (2 * c) + 1 / (4 * c ^ 2 * tp)) (1 / (2 * c)) t := by
      have := (hasDerivAt_id t).div_const (2 * c)
      simpa using this.add_const (1 / (4 * c ^ 2 * tp))
    have h4 := (h3.mul h2).neg
    convert h4 using 1
    simp only [F']
    field_simp
    ring
  have hF' : ContinuousOn F' (Set.Icc tp t1) := by
    apply Continuous.continuousOn; fun_prop
  have hle : ∀ t ∈ Set.Icc tp t1, t ^ 2 * exp (-(c * t ^ 2)) ≤ F' t := by
    intro t ⟨h1, _⟩
    simp only [F']
    have : 1 / (2 * c) ≤ t / (2 * c * tp) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have he := exp_pos (-(c * t ^ 2))
    nlinarith
  have hint : IntervalIntegrable (fun t => t ^ 2 * exp (-(c * t ^ 2))) volume tp t1 :=
    (by fun_prop : Continuous fun t : ℝ => t ^ 2 * exp (-(c * t ^ 2))).intervalIntegrable _ _
  refine (integral_le_antideriv h hF hF' hint hle).trans ?_
  simp only [F]
  have : 0 ≤ (t1 / (2 * c) + 1 / (4 * c ^ 2 * tp)) * exp (-(c * t1 ^ 2)) := by
    have : 0 ≤ t1 := htp.le.trans h
    positivity
  linarith

theorem gauss_alg1 {a b W : ℝ} (ha' : 1 ≤ a) (hb' : 2 ≤ b) (hW : 0 < W) (hWa : W * (a + b) ≤ a) :
    (a + b) ^ 3 / 2 * (π / (a + 1) / (2 * (a * b * (a + b + 1) / 24))) ≤ 6 * π / (W ^ 2 * b) := by
  set N := a + b with hN
  have hN0 : 0 < N := by positivity
  have hW2 : W ^ 2 * N ^ 2 ≤ a ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hWa 2; nlinarith
  have key : N ^ 3 * W ^ 2 ≤ (a + 1) * a * (N + 1) := by
    have : N * a ^ 2 ≤ (a + 1) * a * (N + 1) := by nlinarith
    nlinarith
  rw [show N ^ 3 / 2 * (π / (a + 1) / (2 * (a * b * (a + b + 1) / 24))) =
      6 * π * N ^ 3 / ((a + 1) * a * b * (N + 1)) by rw [hN]; field_simp; ring]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hpi := pi_pos
  have e1 : 6 * π * N ^ 3 * (W ^ 2 * b) = 6 * π * b * (N ^ 3 * W ^ 2) := by ring
  have e2 : 6 * π * ((a + 1) * a * b * (N + 1)) = 6 * π * b * ((a + 1) * a * (N + 1)) := by ring
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left key (by positivity)

theorem gauss_alg2 {a b W : ℝ} (ha' : 1 ≤ a) (hb' : 2 ≤ b) (hW : 0 < W) (hWa : W * (a + b) ≤ a) :
    (a + b) ^ 3 / 2 * (1 / (4 * (a * b * (a + b + 1) / 24) ^ 2 * (π / (a + 1)))) ≤
      72 / (π * b) / (W ^ 2 * b) := by
  set N := a + b with hN
  have hN0 : 0 < N := by positivity
  have hW2 : W ^ 2 * N ^ 2 ≤ a ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hWa 2; nlinarith
  have key : N ^ 3 * (a + 1) * W ^ 2 ≤ a ^ 2 * (N + 1) ^ 2 := by
    have h1 : N * (a + 1) ≤ (N + 1) ^ 2 := by nlinarith
    have h2 : N ^ 3 * (a + 1) * W ^ 2 = (N * (a + 1)) * (W ^ 2 * N ^ 2) := by ring
    rw [h2]
    calc (N * (a + 1)) * (W ^ 2 * N ^ 2) ≤ (N + 1) ^ 2 * a ^ 2 :=
          mul_le_mul h1 hW2 (by positivity) (by positivity)
      _ = _ := by ring
  rw [show N ^ 3 / 2 * (1 / (4 * (a * b * (a + b + 1) / 24) ^ 2 * (π / (a + 1)))) =
      72 * (N ^ 3 * (a + 1)) / (π * a ^ 2 * b ^ 2 * (N + 1) ^ 2) by rw [hN]; field_simp; ring]
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have hpi := pi_pos
  have e1 : 72 * (N ^ 3 * (a + 1)) * (π * b * (W ^ 2 * b)) =
      72 * π * b ^ 2 * (N ^ 3 * (a + 1) * W ^ 2) := by ring
  have e2 : 72 * (π * a ^ 2 * b ^ 2 * (N + 1) ^ 2) = 72 * π * b ^ 2 * (a ^ 2 * (N + 1) ^ 2) := by ring
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left key (by positivity)

theorem gauss_exp {a b : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b) :
    exp (-((a : ℝ) * b * (a + b + 1) / 24 * (π / ((a : ℝ) + 1)) ^ 2)) ≤ (2 / 3 : ℝ) ^ b := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  refine le_trans (exp_le_exp.mpr ?_) (exp_neg_b_pi b)
  rw [neg_le_neg_iff, div_pow]
  rw [show (a : ℝ) * b * (a + b + 1) / 24 * (π ^ 2 / ((a : ℝ) + 1) ^ 2) =
      (b : ℝ) * π ^ 2 / 24 * ((a : ℝ) * (a + b + 1) / ((a : ℝ) + 1) ^ 2) by field_simp]
  have : 1 ≤ (a : ℝ) * (a + b + 1) / ((a : ℝ) + 1) ^ 2 := by
    rw [one_le_div (by positivity)]; nlinarith
  have hp : 0 ≤ (b : ℝ) * π ^ 2 / 24 := by positivity
  nlinarith

/-- **First tail (6)**. -/
theorem gauss_tail (a b d : ℕ) {z W : ℝ} (ha : 1 ≤ a) (hb : 2 ≤ b) (hba : b ≤ a) (hz : 0 ≤ z)
    (hW : 0 < W) (hWa : W * ((a : ℝ) + b) ≤ a) :
    -(Mr a b * z / ((a : ℝ) + b) ^ 3 * ((6 * π + 72 / (π * b)) / (W ^ 2 * b) * (2 / 3 : ℝ) ^ b)) ≤
      ∫ t in π / ((a : ℝ) + 1)..2 * π / ((a : ℝ) + b), fI a b d z t := by
  set N : ℝ := (a : ℝ) + b with hN
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hba' : (b : ℝ) ≤ a := by exact_mod_cast hba
  have hN0 : 0 < N := by positivity
  set M := Mr a b with hM
  have hM0 : 0 < M := Mr_pos a b
  set c : ℝ := (a : ℝ) * b * (a + b + 1) / 24 with hc
  have hc0 : 0 < c := by positivity
  set tp := π / ((a : ℝ) + 1) with htp
  set t1 := 2 * π / N with ht1
  have htp0 : 0 < tp := by positivity
  have htp1 : tp ≤ t1 := by
    rw [htp, ht1, div_le_div_iff₀ (by positivity) hN0]
    nlinarith [pi_pos]
  -- pointwise bound
  set g : ℝ → ℝ := fun t => M * exp (-(c * t ^ 2)) with hg
  have hgb : ∀ t ∈ Set.Icc tp t1, |Psi (a * b) (G a b) t| ≤ g t := by
    intro t ⟨h1, h2⟩
    have ht0 : 0 < t := htp0.trans_le h1
    have hNt : ((a : ℝ) + b) * t ≤ 2 * π := by
      rw [ht1, le_div_iff₀ hN0] at h2; linarith
    obtain ⟨hP0, hP1⟩ := Psi_gauss a b ht0 hNt (by omega) ha
    rw [abs_of_nonneg hP0]
    simp only [g, hc]
    convert hP1 using 3
    ring
  have hint : IntervalIntegrable (fun t => z * t ^ 2 / 2 * g t) volume tp t1 :=
    (by fun_prop : Continuous fun t : ℝ => z * t ^ 2 / 2 * (M * exp (-(c * t ^ 2)))).intervalIntegrable _ _
  refine le_trans ?_ (tail_lower a b d hz htp0.le htp1 g hgb hint)
  rw [neg_le_neg_iff]
  have e : ∫ t in tp..t1, z * t ^ 2 / 2 * g t = z * M / 2 * ∫ t in tp..t1, t ^ 2 * exp (-(c * t ^ 2)) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext t; simp only [g]; ring
  rw [e]
  have hG := gauss_integral hc0 htp0 htp1
  have hexp : exp (-(c * tp ^ 2)) ≤ (2 / 3 : ℝ) ^ b := gauss_exp ha hb
  have hA1 := gauss_alg1 ha' hb' hW hWa
  have hA2 := gauss_alg2 ha' hb' hW hWa
  simp only [← hN] at hA1 hA2
  have hfin : N ^ 3 / 2 * ((tp / (2 * c) + 1 / (4 * c ^ 2 * tp)) * exp (-(c * tp ^ 2))) ≤
      (6 * π + 72 / (π * b)) / (W ^ 2 * b) * (2 / 3 : ℝ) ^ b := by
    have hs : N ^ 3 / 2 * (tp / (2 * c) + 1 / (4 * c ^ 2 * tp)) ≤ (6 * π + 72 / (π * b)) / (W ^ 2 * b) := by
      rw [add_div]; nlinarith
    have h0 : 0 ≤ N ^ 3 / 2 * (tp / (2 * c) + 1 / (4 * c ^ 2 * tp)) := by positivity
    calc N ^ 3 / 2 * ((tp / (2 * c) + 1 / (4 * c ^ 2 * tp)) * exp (-(c * tp ^ 2)))
        = (N ^ 3 / 2 * (tp / (2 * c) + 1 / (4 * c ^ 2 * tp))) * exp (-(c * tp ^ 2)) := by ring
      _ ≤ (6 * π + 72 / (π * b)) / (W ^ 2 * b) * (2 / 3 : ℝ) ^ b :=
          mul_le_mul hs hexp (exp_pos _).le (by positivity)
  have hzM : 0 ≤ z * M / 2 := by positivity
  have hfin' : z * M / 2 * ((tp / (2 * c) + 1 / (4 * c ^ 2 * tp)) * exp (-(c * tp ^ 2))) ≤
      M * z / N ^ 3 * ((6 * π + 72 / (π * b)) / (W ^ 2 * b) * (2 / 3 : ℝ) ^ b) := by
    have e2 : z * M / 2 * ((tp / (2 * c) + 1 / (4 * c ^ 2 * tp)) * exp (-(c * tp ^ 2))) =
        M * z / N ^ 3 * (N ^ 3 / 2 * ((tp / (2 * c) + 1 / (4 * c ^ 2 * tp)) * exp (-(c * tp ^ 2)))) := by
      field_simp
    rw [e2]
    exact mul_le_mul_of_nonneg_left hfin (by positivity)
  exact (mul_le_mul_of_nonneg_left hG hzM).trans hfin'

end JinNebel.Analytic
