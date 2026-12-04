import JinNebel.Analytic.SecondTail

/-!
# §5, steps 4c–5c: elongated second tail and far slices

* `elong_tail` : `∫_{2π/N}^{π/(2b)} fI ≥ -(Mz/N³) (8³/2) (3/10)^b (1/3 + 1/(b-3))` (cut at `Nt = 8`);
* `far_slice` : on `[α, β] ⊆ (0, π]`, if `e² b exp(2√(ab)/(Nσ)) ≤ S² X` with `σ ≤ sin(α/2)`,
  then `|Ψ_G| ≤ M S` and `∫_α^β fI ≥ -(M z/2) S (β³ - α³)/3`.
-/

namespace JinNebel.Analytic

open Real Finset MeasureTheory

theorem const_tail (a b d : ℕ) {z α β K : ℝ} (hz : 0 ≤ z) (hα : 0 ≤ α) (hαβ : α ≤ β)
    (hg : ∀ t ∈ Set.Icc α β, |Psi (a * b) (G a b) t| ≤ Mr a b * K) :
    -(Mr a b * z / 2 * K * ((β ^ 3 - α ^ 3) / 3)) ≤ ∫ t in α..β, fI a b d z t := by
  have hint : IntervalIntegrable (fun t => z * t ^ 2 / 2 * (fun _ => Mr a b * K) t) volume α β :=
    (by fun_prop : Continuous fun t : ℝ => z * t ^ 2 / 2 * (Mr a b * K)).intervalIntegrable _ _
  refine le_trans (le_of_eq ?_) (tail_lower a b d hz hα hαβ (fun _ => Mr a b * K) hg hint)
  congr 1
  have : ∀ t : ℝ, z * t ^ 2 / 2 * (Mr a b * K) = (Mr a b * z / 2 * K) * t ^ 2 := fun t => by ring
  simp only [this, intervalIntegral.integral_const_mul, integral_pow]
  norm_num

/-- First part of the elongated tail, on `[2π/N, m]` with `m ≤ min(8/N, π/(2b))`. -/
theorem elong_part1 (a b d : ℕ) {z m : ℝ} (hb : 1 ≤ b) (hba : 15 * b ≤ a) (hz : 0 ≤ z)
    (hm1 : 2 * π / ((a : ℝ) + b) ≤ m) (hm8 : m ≤ 8 / ((a : ℝ) + b)) (hm2 : m ≤ π / (2 * b)) :
    -(Mr a b * z / ((a : ℝ) + b) ^ 3 * (8 ^ 3 / 2 * (3 / 10 : ℝ) ^ b * (1 / 3))) ≤
      ∫ t in 2 * π / ((a : ℝ) + b)..m, fI a b d z t := by
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hN0 : (0 : ℝ) < (a : ℝ) + b := by positivity
  have ht10 : 0 < 2 * π / ((a : ℝ) + b) := by positivity
  have h := const_tail a b d hz ht10.le hm1 (K := (3 / 10 : ℝ) ^ b) fun t ⟨h1, h2⟩ => by
    refine (Psi_elong a b hb hba ?_ ?_).1
    · rw [div_le_iff₀ hN0] at h1; linarith
    · have := h2.trans hm2
      rw [le_div_iff₀ (by positivity)] at this; linarith
  refine le_trans ?_ h
  rw [neg_le_neg_iff]
  have hm0 : 0 ≤ m := ht10.le.trans hm1
  have hm3 : m ^ 3 ≤ (8 / ((a : ℝ) + b)) ^ 3 := pow_le_pow_left₀ hm0 hm8 3
  have ht3 : 0 ≤ (2 * π / ((a : ℝ) + b)) ^ 3 := by positivity
  have hMz : 0 ≤ Mr a b * z / 2 * (3 / 10 : ℝ) ^ b := by have := (Mr_pos a b).le; positivity
  calc Mr a b * z / 2 * (3 / 10 : ℝ) ^ b * ((m ^ 3 - (2 * π / ((a : ℝ) + b)) ^ 3) / 3)
      ≤ Mr a b * z / 2 * (3 / 10 : ℝ) ^ b * ((8 / ((a : ℝ) + b)) ^ 3 / 3) :=
        mul_le_mul_of_nonneg_left (by linarith) hMz
    _ = _ := by field_simp

/-- Second part of the elongated tail, on `[8/N, π/(2b)]`. -/
theorem elong_part2 (a n d : ℕ) {z : ℝ} (hba : 15 * (n + 4) ≤ a) (hz : 0 ≤ z)
    (h8 : 8 / ((a : ℝ) + (n + 4 : ℕ)) ≤ π / (2 * (n + 4 : ℕ))) :
    -(Mr a (n + 4) * z / ((a : ℝ) + (n + 4 : ℕ)) ^ 3 * (8 ^ 3 / 2 * (3 / 10 : ℝ) ^ (n + 4) * (1 / ((n : ℝ) + 1)))) ≤
      ∫ t in 8 / ((a : ℝ) + (n + 4 : ℕ))..π / (2 * (n + 4 : ℕ)), fI a (n + 4) d z t := by
  set b := n + 4 with hbdef
  set N : ℝ := (a : ℝ) + b with hN
  have hN0 : 0 < N := by positivity
  set M := Mr a b with hM
  have hM0 : 0 < M := Mr_pos a b
  set m := 8 / N with hm
  set t2 := π / (2 * (b : ℝ)) with ht2
  have hm0 : 0 < m := by positivity
  set g : ℝ → ℝ := fun t => M * (12 / (5 * (N * t))) ^ b with hg
  have hgb : ∀ t ∈ Set.Icc m t2, |Psi (a * b) (G a b) t| ≤ g t := by
    intro t ⟨h1, h2⟩
    refine (Psi_elong a b (by omega) hba ?_ ?_).2
    · rw [hm, div_le_iff₀ hN0] at h1; nlinarith [pi_lt_d2]
    · rw [ht2, le_div_iff₀ (by positivity)] at h2; linarith
  set C := z * M / 2 * (12 / (5 * N)) ^ b with hC
  have hcont : ContinuousOn (fun t => z * t ^ 2 / 2 * g t) (Set.Icc m t2) := by
    apply ContinuousOn.mul (by fun_prop)
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.pow
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro t ht; have := hm0.trans_le ht.1; positivity
  have hint : IntervalIntegrable (fun t => z * t ^ 2 / 2 * g t) volume m t2 :=
    hcont.intervalIntegrable_of_Icc h8
  refine le_trans ?_ (tail_lower a b d hz hm0.le h8 g hgb hint)
  rw [neg_le_neg_iff]
  have hF : ∀ t ∈ Set.Icc m t2,
      HasDerivAt (fun t => -(C / ((n : ℝ) + 1) * (t ^ (n + 1))⁻¹)) (C * (t ^ (n + 2))⁻¹) t := by
    intro t ht
    have ht0 : t ≠ 0 := (hm0.trans_le ht.1).ne'
    have h1 := ((hasDerivAt_pow (n + 1) t).inv (pow_ne_zero _ ht0)).const_mul (C / ((n : ℝ) + 1))
    have h2 := h1.neg
    convert h2 using 1
    push_cast
    field_simp
    ring
  have hF' : ContinuousOn (fun t => C * (t ^ (n + 2))⁻¹) (Set.Icc m t2) := by
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.inv₀ (by fun_prop)
    intro t ht; have := hm0.trans_le ht.1; positivity
  have hle : ∀ t ∈ Set.Icc m t2, z * t ^ 2 / 2 * g t ≤ C * (t ^ (n + 2))⁻¹ := by
    intro t ht
    have ht0 : 0 < t := hm0.trans_le ht.1
    have ht0' := ht0.ne'
    have hN' := hN0.ne'
    apply le_of_eq
    simp only [g, hC, hbdef]
    rw [show 12 / (5 * (N * t)) = 12 / (5 * N) * t⁻¹ by field_simp, mul_pow, inv_pow,
      show n + 4 = (n + 2) + 2 by ring, pow_add t (n + 2) 2]
    field_simp
  refine (integral_le_antideriv h8 hF hF' hint hle).trans ?_
  have hC0 : 0 ≤ C := by positivity
  have h20 : 0 ≤ C / ((n : ℝ) + 1) * (t2 ^ (n + 1))⁻¹ := by
    have : 0 < t2 := hm0.trans_le h8; positivity
  have e : C / ((n : ℝ) + 1) * (m ^ (n + 1))⁻¹ =
      M * z / N ^ 3 * (8 ^ 3 / 2 * (3 / 10 : ℝ) ^ b * (1 / ((n : ℝ) + 1))) := by
    have hN' := hN0.ne'
    rw [hC, hm, show 12 / (5 * N) = 3 / 10 * (8 / N) by field_simp; norm_num, mul_pow, hbdef,
      show n + 4 = (n + 1) + 3 by ring, pow_add (8 / N)]
    field_simp
  linarith

/-- **Second tail, elongated case** (`15 b ≤ a`, `b ≥ 4`). -/
theorem elong_tail (a b d : ℕ) {z : ℝ} (hb : 4 ≤ b) (hba : 15 * b ≤ a) (hz : 0 ≤ z) :
    -(Mr a b * z / ((a : ℝ) + b) ^ 3 * (8 ^ 3 / 2 * (3 / 10 : ℝ) ^ b * (1 / 3 + 1 / ((b : ℝ) - 3)))) ≤
      ∫ t in 2 * π / ((a : ℝ) + b)..π / (2 * b), fI a b d z t := by
  have hb' : (4 : ℝ) ≤ b := by exact_mod_cast hb
  have hba' : 15 * (b : ℝ) ≤ a := by exact_mod_cast hba
  have hN0 : (0 : ℝ) < (a : ℝ) + b := by positivity
  have hpi := pi_pos
  have hpi4 := pi_lt_d2
  have h12 : 2 * π / ((a : ℝ) + b) ≤ π / (2 * b) := by
    rw [div_le_div_iff₀ hN0 (by positivity)]; nlinarith
  have h1m : 2 * π / ((a : ℝ) + b) ≤ 8 / ((a : ℝ) + b) := by
    rw [div_le_div_iff_of_pos_right hN0]; linarith
  have hfc : Continuous (fI a b d z) := continuous_fI a b d z
  have hMz : 0 ≤ Mr a b * z / ((a : ℝ) + b) ^ 3 := by have := (Mr_pos a b).le; positivity
  have hb3 : 0 < (b : ℝ) - 3 := by linarith
  have hK2 : 0 ≤ 8 ^ 3 / 2 * (3 / 10 : ℝ) ^ b * (1 / ((b : ℝ) - 3)) := by positivity
  rcases le_or_gt (8 / ((a : ℝ) + b)) (π / (2 * b)) with h8 | h8
  · rw [← intervalIntegral.integral_add_adjacent_intervals (b := 8 / ((a : ℝ) + b))
      (hfc.intervalIntegrable _ _) (hfc.intervalIntegrable _ _)]
    have p1 := elong_part1 a b d (by omega) hba hz h1m le_rfl h8
    obtain ⟨n, rfl⟩ : ∃ n, b = n + 4 := ⟨b - 4, by omega⟩
    have p2 := elong_part2 a n d hba hz h8
    have e : ((n + 4 : ℕ) : ℝ) - 3 = (n : ℝ) + 1 := by push_cast; ring
    rw [e]
    have : Mr a (n + 4) * z / ((a : ℝ) + (n + 4 : ℕ)) ^ 3 *
        (8 ^ 3 / 2 * (3 / 10 : ℝ) ^ (n + 4) * (1 / 3 + 1 / ((n : ℝ) + 1))) =
        Mr a (n + 4) * z / ((a : ℝ) + (n + 4 : ℕ)) ^ 3 * (8 ^ 3 / 2 * (3 / 10 : ℝ) ^ (n + 4) * (1 / 3)) +
        Mr a (n + 4) * z / ((a : ℝ) + (n + 4 : ℕ)) ^ 3 *
          (8 ^ 3 / 2 * (3 / 10 : ℝ) ^ (n + 4) * (1 / ((n : ℝ) + 1))) := by ring
    rw [this]
    linarith
  · have p1 := elong_part1 a b d (by omega) hba hz h12 h8.le le_rfl
    have : Mr a b * z / ((a : ℝ) + b) ^ 3 * (8 ^ 3 / 2 * (3 / 10 : ℝ) ^ b * (1 / 3)) ≤
        Mr a b * z / ((a : ℝ) + b) ^ 3 * (8 ^ 3 / 2 * (3 / 10 : ℝ) ^ b * (1 / 3 + 1 / ((b : ℝ) - 3))) := by
      apply mul_le_mul_of_nonneg_left _ hMz
      have : 0 ≤ 8 ^ 3 / 2 * (3 / 10 : ℝ) ^ b * (1 / ((b : ℝ) - 3)) := hK2
      linarith [show 8 ^ 3 / 2 * (3 / 10 : ℝ) ^ b * (1 / 3 + 1 / ((b : ℝ) - 3)) =
        8 ^ 3 / 2 * (3 / 10 : ℝ) ^ b * (1 / 3) + 8 ^ 3 / 2 * (3 / 10 : ℝ) ^ b * (1 / ((b : ℝ) - 3)) by ring]
    linarith

/-- **Far slices**: `|Ψ_G| ≤ M S` on `[α, β]` from the extraction bound. -/
theorem far_slice (a b d : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) {z α β σ S : ℝ} (hz : 0 ≤ z) (hα : 0 < α)
    (hαβ : α ≤ β) (hβ : β ≤ π) (hσ : 0 < σ) (hσα : σ ≤ sin (α / 2)) (hS : 0 ≤ S)
    (hSX : exp 1 ^ 2 * b * exp (2 * sqrt ((a : ℝ) * b) / (((a : ℝ) + b) * σ)) ≤ S ^ 2 * Xab a b) :
    -(Mr a b * z / 2 * S * ((β ^ 3 - α ^ 3) / 3)) ≤ ∫ t in α..β, fI a b d z t := by
  refine const_tail a b d hz hα.le hαβ fun t ⟨h1, h2⟩ => ?_
  have ht0 : 0 < t := hα.trans_le h1
  have htπ : t ≤ π := h2.trans hβ
  have hP := Psi_far a b ha hb ht0 htπ
  have hsin : σ ≤ sin (t / 2) := by
    refine hσα.trans (sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ ?_)
    · linarith [pi_pos]
    · linarith
    · linarith
  have hN0 : (0 : ℝ) < (a : ℝ) + b := by positivity
  have hexp : exp (2 * sqrt ((a : ℝ) * b) / (((a : ℝ) + b) * sin (t / 2))) ≤
      exp (2 * sqrt ((a : ℝ) * b) / (((a : ℝ) + b) * σ)) := by
    apply exp_le_exp.mpr
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left hsin hN0.le
  have hX : 0 < Xab a b := by unfold Xab; positivity
  have hML := Mr_lower a b ha hb
  have hM0 := Mr_pos a b
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hsq : sqrt (b : ℝ) ^ 2 = b := sq_sqrt hb0.le
  -- Ψ² e² b ≤ X e² b exp(..) ≤ S² X² ≤ S² e² b M²
  have h1 : (Psi (a * b) (G a b) t) ^ 2 * (exp 1 ^ 2 * b) ≤ (S * Mr a b) ^ 2 * (exp 1 ^ 2 * b) := by
    have hE : 0 < exp 1 ^ 2 * b := by positivity
    calc (Psi (a * b) (G a b) t) ^ 2 * (exp 1 ^ 2 * b)
        ≤ Xab a b * exp (2 * sqrt ((a : ℝ) * b) / (((a : ℝ) + b) * σ)) * (exp 1 ^ 2 * b) :=
          mul_le_mul_of_nonneg_right (hP.trans (mul_le_mul_of_nonneg_left hexp hX.le)) hE.le
      _ = Xab a b * (exp 1 ^ 2 * b * exp (2 * sqrt ((a : ℝ) * b) / (((a : ℝ) + b) * σ))) := by ring
      _ ≤ Xab a b * (S ^ 2 * Xab a b) := mul_le_mul_of_nonneg_left hSX hX.le
      _ = S ^ 2 * Xab a b ^ 2 := by ring
      _ ≤ S ^ 2 * (exp 1 * sqrt b * Mr a b) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX.le hML 2) (by positivity)
      _ = (S * Mr a b) ^ 2 * (exp 1 ^ 2 * b) := by
          rw [mul_pow (exp 1 * sqrt b), mul_pow (exp 1), hsq]; ring
  have h2 : (Psi (a * b) (G a b) t) ^ 2 ≤ (S * Mr a b) ^ 2 :=
    le_of_mul_le_mul_right h1 (by positivity)
  rw [← sq_abs] at h2
  exact ((pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) two_ne_zero).mp h2).trans_eq
    (mul_comm _ _)

end JinNebel.Analytic
