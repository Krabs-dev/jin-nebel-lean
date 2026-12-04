import JinNebel.Analytic.Phi

/-!
# §5, step 5: a bound far from `0` by extraction on a circle (bound (7))

* q-binomial: `[X^b] ∏_{j<N} (1 + s w^j X) = s^b w^{C(b,2)} [N, b]_w`.
* Cauchy estimate by the `M`-th roots of unity: `|[X^b] p| r^b ≤ sup_{|x|=r} |p(x)|`.
* `|1 + z|² ≤ (1 + r²) exp(2 Re z/(1 + r²))` for `|z| = r`, and `|Σ_{j<N} e^{ijt}| ≤ 1/sin(t/2)`.
Result: `Ψ_G(t)² r^{2b} ≤ (1 + r²)^N exp(2r/((1+r²) sin(t/2)))` for `0 < t ≤ π`, `r > 0`.
-/

namespace JinNebel.Analytic

open Complex Polynomial Finset

theorem coeff_prod_one_add (w : ℂ) : ∀ (N b : ℕ) (s : ℂ),
    (∏ j ∈ range N, (1 + Polynomial.C (s * w ^ j) * X)).coeff b =
      s ^ b * w ^ (b.choose 2) * ((gauss N b).map (Nat.castRingHom ℂ)).eval w
  | 0, b, s => by
    rcases b with _ | b
    · simp [gauss]
    · simp [gauss, coeff_one]
  | N + 1, b, s => by
    rw [prod_range_succ']
    have hR := coeff_prod_one_add w N
    simp only [pow_succ, ← mul_assoc, pow_zero, mul_one]
    have e : ∀ j ∈ range N, (1 + Polynomial.C (s * w ^ j * w) * X : ℂ[X]) =
        1 + Polynomial.C ((s * w) * w ^ j) * X := fun j _ => by ring_nf
    rw [prod_congr rfl e]
    set R := ∏ j ∈ range N, (1 + Polynomial.C ((s * w) * w ^ j) * X)
    rcases b with _ | k
    · rw [mul_add, mul_one, coeff_add, show R * (Polynomial.C s * X) = Polynomial.C s * R * X by ring,
        coeff_mul_X_zero, add_zero, hR]
      simp [gauss]
    · rw [mul_add, mul_one, coeff_add, show R * (Polynomial.C s * X) = Polynomial.C s * R * X by ring,
        coeff_mul_X, coeff_C_mul, hR, hR]
      simp only [gauss, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
        eval_add, eval_mul, eval_pow, eval_X]
      rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right]
      ring

/-- Cauchy estimate on a circle, via the roots of unity. -/
theorem coeff_bound (p : ℂ[X]) (b : ℕ) {r K : ℝ} (hr : 0 < r)
    (h : ∀ x : ℂ, ‖x‖ = r → ‖p.eval x‖ ≤ K) : ‖p.coeff b‖ * r ^ b ≤ K := by
  set M := p.natDegree + b + 1 with hM
  have hM0 : M ≠ 0 := by omega
  set ζ := cexp (2 * Real.pi * I / M) with hζ
  have hprim : IsPrimitiveRoot ζ M := Complex.isPrimitiveRoot_exp M hM0
  have hζn : ‖ζ‖ = 1 := hprim.norm'_eq_one hM0
  have hdeg : p.natDegree < M := by omega
  -- the sum `Σ_k p(r ζ^k) (ζ^k)^{M-b}`
  have key : ∑ k ∈ range M, p.eval ((r : ℂ) * ζ ^ k) * (ζ ^ k) ^ (M - b) = (M : ℂ) * (p.coeff b * (r : ℂ) ^ b) := by
    have e1 : ∀ k ∈ range M, p.eval ((r : ℂ) * ζ ^ k) * (ζ ^ k) ^ (M - b) =
        ∑ m ∈ range M, p.coeff m * (r : ℂ) ^ m * (ζ ^ (m + (M - b))) ^ k := by
      intro k _
      rw [eval_eq_sum_range' hdeg, sum_mul]
      refine sum_congr rfl fun m _ => ?_
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
        show (m + (M - b)) * k = k * m + k * (M - b) by ring, pow_add]
      ring
    rw [sum_congr rfl e1, sum_comm]
    have e2 : ∀ m ∈ range M, ∑ k ∈ range M, p.coeff m * (r : ℂ) ^ m * (ζ ^ (m + (M - b))) ^ k =
        if m = b then (M : ℂ) * (p.coeff b * (r : ℂ) ^ b) else 0 := by
      intro m hm
      have hm' := mem_range.mp hm
      rw [← mul_sum]
      split_ifs with hmb
      · subst hmb
        rw [show m + (M - m) = M by omega, hprim.pow_eq_one]
        simp; ring
      · have hne : ζ ^ (m + (M - b)) ≠ 1 := by
          rw [Ne, hprim.pow_eq_one_iff_dvd]
          intro hd
          obtain ⟨c, hc⟩ := hd
          rcases c with _ | _ | c
          · omega
          · omega
          · have : 2 * M ≤ M * (c + 1 + 1) := by nlinarith
            omega
        rw [geom_sum_eq hne, ← pow_mul, mul_comm (m + (M - b)) M, pow_mul, hprim.pow_eq_one, one_pow,
          sub_self, zero_div, mul_zero]
    rw [sum_congr rfl e2, sum_ite_eq']
    simp only [mem_range]
    rw [ite_eq_left (by omega)]
  have hb : ‖(M : ℂ) * (p.coeff b * (r : ℂ) ^ b)‖ ≤ M * K := by
    rw [← key]
    refine (norm_sum_le _ _).trans ?_
    have : ∀ k ∈ range M, ‖p.eval ((r : ℂ) * ζ ^ k) * (ζ ^ k) ^ (M - b)‖ ≤ K := by
      intro k _
      rw [norm_mul, norm_pow, norm_pow, hζn, one_pow, one_pow, mul_one]
      refine h _ ?_
      rw [norm_mul, norm_pow, hζn, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    refine (sum_le_sum this).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr] at hb
  have hMp : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM0
  nlinarith

theorem norm_one_add_sq_le (z : ℂ) (r : ℝ) (hz : ‖z‖ = r) :
    ‖1 + z‖ ^ 2 ≤ (1 + r ^ 2) * Real.exp (2 * z.re / (1 + r ^ 2)) := by
  have h1 : ‖1 + z‖ ^ 2 = 1 + r ^ 2 + 2 * z.re := by
    rw [← hz, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp; ring
  have hr : 0 < 1 + r ^ 2 := by positivity
  have h2 := Real.add_one_le_exp (2 * z.re / (1 + r ^ 2))
  rw [h1]
  have : 1 + r ^ 2 + 2 * z.re = (1 + r ^ 2) * (2 * z.re / (1 + r ^ 2) + 1) := by field_simp; ring
  rw [this]
  exact mul_le_mul_of_nonneg_left h2 hr.le

theorem norm_geom_cexp_le (N : ℕ) {t : ℝ} (ht0 : 0 < t) (htπ : t ≤ Real.pi) :
    ‖∑ j ∈ range N, cexp (t * I) ^ j‖ ≤ 1 / Real.sin (t / 2) := by
  have hs : 0 < Real.sin (t / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hw : ‖cexp (t * I) - 1‖ = 2 * Real.sin (t / 2) := by
    have := one_sub_cexp (t / 2)
    rw [show (2 : ℂ) * ((t / 2 : ℝ) : ℂ) * I = (t : ℂ) * I by push_cast; ring] at this
    rw [← norm_neg, neg_sub, this, norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I,
      ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    simp
  have hne : cexp (t * I) ≠ 1 := by
    intro h; rw [h, sub_self, norm_zero] at hw; linarith
  rw [geom_sum_eq hne, norm_div, hw, le_div_iff₀ hs]
  have : ‖cexp (t * I) ^ N - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow, norm_one]; norm_num
  calc ‖cexp (t * I) ^ N - 1‖ / (2 * Real.sin (t / 2)) * Real.sin (t / 2)
      = ‖cexp (t * I) ^ N - 1‖ / 2 := by field_simp
    _ ≤ 1 := by linarith

/-- **Bound (7)**, squared: `Ψ_G(t)² r^{2b} ≤ (1+r²)^N exp(2r/((1+r²) sin(t/2)))`. -/
theorem Psi_extract (a b : ℕ) {t : ℝ} (ht0 : 0 < t) (htπ : t ≤ Real.pi) {r : ℝ} (hr : 0 < r) :
    (Psi (a * b) (G a b) t) ^ 2 * r ^ (2 * b) ≤
      (1 + r ^ 2) ^ (a + b) * Real.exp (2 * r / ((1 + r ^ 2) * Real.sin (t / 2))) := by
  set w := cexp (t * I) with hw
  have hwn : ‖w‖ = 1 := by rw [hw]; exact Complex.norm_exp_ofReal_mul_I t
  set Q : ℂ[X] := ∏ j ∈ range (a + b), (1 + Polynomial.C (1 * w ^ j) * X) with hQ
  have hc := coeff_prod_one_add w (a + b) b 1
  rw [one_pow, one_mul] at hc
  have h2 : ‖ev (G a b) t‖ = |Psi (a * b) (G a b) t| := by
    rw [ev_eq_Psi (palin_G a b) t, norm_mul, Complex.norm_exp]
    simp
  have hPsi : |Psi (a * b) (G a b) t| = ‖Q.coeff b‖ := by
    rw [hc, norm_mul, norm_pow, hwn, one_pow, one_mul, ← h2]; rfl
  have hs : 0 < Real.sin (t / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  set K := Real.sqrt ((1 + r ^ 2) ^ (a + b) * Real.exp (2 * r / ((1 + r ^ 2) * Real.sin (t / 2)))) with hK
  have hbound : ∀ x : ℂ, ‖x‖ = r → ‖Q.eval x‖ ≤ K := by
    intro x hx
    rw [hK]
    apply Real.le_sqrt_of_sq_le
    rw [hQ, eval_prod, norm_prod, ← prod_pow]
    simp only [eval_add, eval_one, eval_mul, eval_C, eval_X, one_mul]
    have h1 : ∀ j ∈ range (a + b), ‖1 + w ^ j * x‖ ^ 2 ≤
        (1 + r ^ 2) * Real.exp (2 * (w ^ j * x).re / (1 + r ^ 2)) := fun j _ =>
      norm_one_add_sq_le _ r (by rw [norm_mul, norm_pow, hwn, one_pow, one_mul, hx])
    refine (prod_le_prod₀ (fun j _ => by positivity) h1).trans ?_
    rw [prod_mul_distrib, prod_const, card_range, ← Real.exp_sum]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    rw [← sum_div, ← mul_sum, ← Complex.re_sum, ← sum_mul]
    have hre : (x * ∑ j ∈ range (a + b), w ^ j).re ≤ r / Real.sin (t / 2) := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, hx, hw]
      calc r * ‖∑ j ∈ range (a + b), cexp (t * I) ^ j‖ ≤ r * (1 / Real.sin (t / 2)) :=
            mul_le_mul_of_nonneg_left (norm_geom_cexp_le _ ht0 htπ) hr.le
        _ = r / Real.sin (t / 2) := by ring
    have hpos : 0 < 1 + r ^ 2 := by positivity
    rw [mul_comm (∑ j ∈ range (a + b), w ^ j) x]
    calc 2 * (x * ∑ j ∈ range (a + b), w ^ j).re / (1 + r ^ 2) ≤ 2 * (r / Real.sin (t / 2)) / (1 + r ^ 2) := by
          gcongr
      _ = 2 * r / ((1 + r ^ 2) * Real.sin (t / 2)) := by field_simp
  have hcb := coeff_bound Q b hr hbound
  rw [← hPsi] at hcb
  have hK2 : K ^ 2 = (1 + r ^ 2) ^ (a + b) * Real.exp (2 * r / ((1 + r ^ 2) * Real.sin (t / 2))) :=
    Real.sq_sqrt (by positivity)
  rw [← hK2]
  have h0 : 0 ≤ |Psi (a * b) (G a b) t| * r ^ b := by positivity
  have h1 := pow_le_pow_left₀ h0 hcb 2
  rw [mul_pow, sq_abs, ← pow_mul, mul_comm b 2] at h1
  exact h1

end JinNebel.Analytic
