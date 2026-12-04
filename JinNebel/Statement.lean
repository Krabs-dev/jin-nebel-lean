import Mathlib

/-!
# The Jin–Nebel conjecture

E. Y. Jin and M. E. Nebel, *New proofs of two q-analogues of Koshy's formula*,
Proc. Amer. Math. Soc. 143 (2015) 5027–5042, Section 7.
-/

namespace JinNebel

open Polynomial

/-- The Gaussian binomial coefficient `[m, k]_q`, via the q-Pascal rule
`[m+1, k+1]_q = [m, k]_q + q^(k+1) [m, k+1]_q`. -/
noncomputable def gauss : ℕ → ℕ → ℕ[X]
  | _, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, k + 1 => gauss m k + X ^ (k + 1) * gauss m (k + 1)

/-- The q-integer `[j]_q = 1 + q + ⋯ + q^(j-1)`. -/
noncomputable def qint (j : ℕ) : ℕ[X] := ∑ i ∈ Finset.range j, X ^ i

/-- A polynomial with natural coefficients is unimodal: its coefficient sequence
weakly increases up to some index `c` and weakly decreases from `c` on. -/
def Unimodal (p : ℕ[X]) : Prop :=
  ∃ c : ℕ, (∀ i j, i ≤ j → j ≤ c → p.coeff i ≤ p.coeff j) ∧
    (∀ i j, c ≤ i → i ≤ j → p.coeff j ≤ p.coeff i)

/-- The Jin–Nebel conjecture: (a) for odd `n` and `m ≥ n ≥ 1`, `(1 + q^n) [m, n-1]_q` is
unimodal; (b) for even `n`, every even `j ≥ 2` and `m ≥ n ≥ 1`,
`(1 + q^n) [j]_q [m, n-1]_q` is unimodal. -/
def Conjecture : Prop :=
  ∀ m n : ℕ, 1 ≤ n → n ≤ m →
    (Odd n → Unimodal ((1 + X ^ n) * gauss m (n - 1))) ∧
    (Even n → ∀ j : ℕ, Even j → 2 ≤ j → Unimodal ((1 + X ^ n) * qint j * gauss m (n - 1)))

end JinNebel
