import JinNebel.Product
import JinNebel.Analytic.Fourier

/-!
# §5, the sinc product formula for `G(a,b)`

`Ψ_G(t) · ∏_{j=1}^b sin(jt/2) = ∏_{j=1}^b sin((a+j)t/2)`, where `Ψ_G` is the centred cosine
transform of `G(a,b)` (degree `ab`). Dividing by `∏ (jt/2)` gives the characteristic function
`φ(t) = ∏ sinc((a+j)t/2)/sinc(jt/2)` of Section 5 of the note, up to the factor `binom(a+b, b)`.
-/

namespace JinNebel.Analytic

open Complex Polynomial Finset

theorem one_sub_cexp (θ : ℝ) :
    (1 : ℂ) - cexp (2 * θ * I) = -2 * I * Complex.sin θ * cexp (θ * I) := by
  rw [Complex.sin]
  have h1 : cexp (2 * θ * I) = cexp (θ * I) * cexp (θ * I) := by
    rw [← Complex.exp_add]; ring_nf
  have h2 : cexp (-↑θ * I) * cexp (θ * I) = 1 := by
    rw [← Complex.exp_add]; simp
  rw [h1]
  linear_combination (-1 : ℂ) * h2 +
    (cexp (-↑θ * I) * cexp (θ * I) - cexp (θ * I) * cexp (θ * I)) * I_sq

/-- Evaluation of a natural polynomial at `e^{it}`. -/
noncomputable def ev (p : ℕ[X]) (t : ℝ) : ℂ := (p.map (Nat.castRingHom ℂ)).eval (cexp (t * I))

theorem ev_pow_X (m : ℕ) (t : ℝ) : cexp (t * I) ^ m = cexp (2 * ((m : ℝ) * t / 2) * I) := by
  rw [← Complex.exp_nat_mul]; push_cast; ring_nf

/-- The product identity evaluated on the unit circle. -/
theorem ev_G_mul (a b : ℕ) (t : ℝ) :
    (∏ j ∈ range b, ((1 : ℂ) - cexp (t * I) ^ (j + 1))) * ev (G a b) t =
      ∏ j ∈ range b, ((1 : ℂ) - cexp (t * I) ^ (a + j + 1)) := by
  have h := congrArg (fun p : ℤ[X] => (p.map (Int.castRingHom ℂ)).eval (cexp (t * I)))
    (pq_mul_Gz a b)
  simp only [pq, Gz, Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_sub,
    Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X, eval_mul, eval_prod, eval_sub,
    eval_one, eval_pow, eval_X, Polynomial.map_map] at h
  rw [ev]
  convert h using 2

end JinNebel.Analytic
