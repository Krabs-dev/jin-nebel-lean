# JinNebel — Lean 4 formalisation

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24805380.svg)](https://doi.org/10.5281/zenodo.24805380)

Formal proof, in Lean 4 with Mathlib, of the unimodality conjecture of Jin and Nebel, following the note
*Unimodality of (1+q^n) times a Gaussian binomial coefficient: a proof of the Jin–Nebel conjecture*
(Yassine Smara, 2026),
[doi:10.5281/zenodo.24805344](https://doi.org/10.5281/zenodo.24805344).

## Statement

Let `[m, k]_q` be the Gaussian binomial coefficient and `[j]_q = 1 + q + ⋯ + q^(j-1)`. E. Y. Jin and
M. E. Nebel (*New proofs of two q-analogues of Koshy's formula*, Proc. Amer. Math. Soc. 143 (2015), 5027–5042,
doi:10.1090/proc/12627, Section 7) conjectured that, for `m ≥ n ≥ 1`,

- (a) if `n` is odd, `(1 + q^n) [m, n-1]_q` is unimodal;
- (b) if `n` is even, `(1 + q^n) [j]_q [m, n-1]_q` is unimodal for every even `j ≥ 2`

(the source says "for any even `j ≠ 0`"; with `[j]_q` as above this means even `j ≥ 2`). Here a polynomial
`∑ p_k q^k` is unimodal if `p_0 ≤ p_1 ≤ ⋯ ≤ p_c ≥ p_{c+1} ≥ ⋯` for some index `c`, as in Section 4 of the source.

In `JinNebel/Statement.lean`:

| Lean | Meaning |
|---|---|
| `gauss m k : ℕ[X]` | `[m, k]_q`, defined by `gauss m 0 = 1`, `gauss 0 (k+1) = 0` and the q-Pascal rule `gauss (m+1) (k+1) = gauss m k + X^(k+1) * gauss m (k+1)` |
| `qint j : ℕ[X]` | `∑ i ∈ range j, X^i` |
| `Unimodal p` | `∃ c, (∀ i j, i ≤ j → j ≤ c → p.coeff i ≤ p.coeff j) ∧ (∀ i j, c ≤ i → i ≤ j → p.coeff j ≤ p.coeff i)` |
| `Conjecture` | `∀ m n, 1 ≤ n → n ≤ m → (Odd n → Unimodal ((1 + X^n) * gauss m (n-1))) ∧ (Even n → ∀ j, Even j → 2 ≤ j → Unimodal ((1 + X^n) * qint j * gauss m (n-1)))` |

Main theorem (`JinNebel/Final.lean`):

```lean
theorem JinNebel.main : JinNebel.Conjecture
```

`#print axioms JinNebel.main` reports only `propext`, `Classical.choice` and `Quot.sound` (no `sorry`).

**No `native_decide`.** The project uses no `native_decide`, `Lean.ofReduceBool`, `implemented_by` or
`extern`. The finite computations of the proof are checked by the kernel (`decide +kernel`): polynomials with
natural coefficients are packed into one natural number `p(2^W)` (Kronecker substitution), and the verified
checkers only use operations on `Nat`/`Int` literals that the kernel evaluates with GMP (`+`, `-`, `*`, `/`, `%`,
`<<<`, `>>>`, `&&&`). Their soundness is proved in Lean.

## Structure of the proof

Write `G(a,b) = [a+b, b]_q` (partitions in a box with `b` rows and `a` columns). The conjecture is reduced to the
unimodality of `P = (1+q^d) (1+q)^σ G(a,b)` for `a ≥ b ≥ 1` and `d ∈ {b+1, a+1}`, where `σ = 1` if `ab` and `d`
are even and `σ = 0` otherwise (property (1) of the note). This is proved in four regimes:

- heights `b ≤ 3` (all `a`) and `b = 4`, `a ≥ 140`: explicit formulas;
- `5 ≤ b ≤ 10`, `a ≥ thr b`: quasi-polynomial kernel and concavity on the critical band (`MidRegime`);
- `b ≥ 11`, `a ≥ thr b` (all `a ≥ b` once `b ≥ 36`): Fourier estimates (`FourierRegime`);
- `4 ≤ b ≤ 35`, `b ≤ a < thr b`: finite certificate (14 888 rectangles, `a ≤ 1997`), checked by the kernel.

The thresholds `thr b` are defined in `JinNebel/CertCore.lean`
(`thr 4 = 140`; `1394, 1998, 134, 182, 161, 237` for `b = 5, …, 10`; `1089, 756, 624, 490` for `b = 11, …, 14`;
`24 b` for `15 ≤ b ≤ 17`; `15 b` for `18 ≤ b ≤ 35`).

Section signs in the source comments refer to the sections of the note (§2 reduction, Sylvester's theorem and
criterion; §3 heights `b ≤ 4`; §4 heights `5 ≤ b ≤ 10`; §5 Fourier regime; §6 finite range); equation numbers
(1)–(8) are those of the note.

## Files

| File | Content |
|---|---|
| `JinNebel/Statement.lean` | definitions and the statement `Conjecture` |
| `JinNebel/Gauss.lean` | `G a b = gauss (a+b) b`, q-factorial identity, symmetry `G a b = G b a`, palindromicity |
| `JinNebel/Centered.lean` | palindromic polynomials (`Palin`), sums of centred intervals (`CU`), their products, equivalence with unimodality |
| `JinNebel/Reduction.lean` | the reduction `main_of_rect₂ : RectUnimodal₂ → Conjecture` (property (1) for `d ∈ {b+1, a+1}`) |
| `JinNebel/Sylvester.lean` | unimodality of `G(a,b)` (`gauss_unimodal`; sl₂ argument, operators as derivations of `MvPolynomial ℕ ℚ`) |
| `JinNebel/Criterion.lean` | criterion (2) (`Crit`, `target_of_crit`, `target_of_band`) |
| `JinNebel/Product.lean` | product formula over `ℤ`, integer-indexed coefficients, recurrence for `(1-q) G(a,b)` |
| `JinNebel/SmallHeights.lean` | heights `b ≤ 3`: closed formulas and criterion (2) (`crit_one`, `crit_two`, `crit_three`) |
| `JinNebel/Height4.lean` | height `b = 4`, `a ≥ 140` (`crit_four`) |
| `JinNebel/CertCore.lean`, `JinNebel/CertRun.lean` | verified packed checker for the finite range and its kernel run (`cert_finite`) |
| `JinNebel/Main.lean` | assembly `main_of_analytic : MidRegime → FourierRegime → Conjecture` |
| `JinNebel/Kernel.lean`, `JinNebel/KernelRec.lean` | the kernel `E_b` and the subset expansion; recurrence of step `ℓ = lcm(1, …, b)` and polynomiality on residue classes |
| `JinNebel/KernelBound.lean`, `JinNebel/KernelCert.lean` | verified checker for bound (3) and its kernel runs (`5 ≤ b ≤ 10`) |
| `JinNebel/Concave.lean` | concavity on the band implies unimodality |
| `JinNebel/Mid/Tools.lean`, `JinNebel/Mid/GridCert.lean`, `JinNebel/Mid/Assembly.lean`, `JinNebel/Mid/Regime.lean` | Taylor bound, grid checker and kernel grids, assembly, `midRegime` |
| `JinNebel/Analytic/Sinc.lean` | `sinc u ≤ sinc v · exp(-(u²-v²)/6)` on `[0, π]` |
| `JinNebel/Analytic/Fourier.lean`, `JinNebel/Analytic/SincProduct.lean`, `JinNebel/Analytic/ProductReal.lean`, `JinNebel/Analytic/Diff.lean` | Fourier inversion for palindromic polynomials, product formula on the unit circle, formula (4) |
| `JinNebel/Analytic/Phi.lean`, `JinNebel/Analytic/Extract.lean`, `JinNebel/Analytic/Binom.lean` | bounds on the characteristic function near 0, coefficient extraction by roots of unity, Stirling, bound (7) |
| `JinNebel/Analytic/Tails.lean`, `JinNebel/Analytic/GaussTail.lean`, `JinNebel/Analytic/SecondTail.lean`, `JinNebel/Analytic/FarTail.lean`, `JinNebel/Analytic/Slices.lean` | positive arc (5), first tail (6), second tails, far tails (8) |
| `JinNebel/Analytic/Numerics.lean`, `JinNebel/Analytic/Regime.lean` | rational comparisons, `fourierRegime` |
| `JinNebel/Final.lean` | `JinNebel.main` |
| `Check.lean` | `#print axioms` for the main theorem and the main intermediate results |

## Differences with the note

- **Shifts.** Property (1) is formalised for `d ∈ {b+1, a+1}` only (the shifts used by the reduction) for the
  heights `b = 3, 4` and in the finite range; heights `b ≤ 2` and the estimates of the analytic regimes are
  formalised for all `1 ≤ d ≤ a+1`. (The note treats heights `b ≤ 4` for all `1 ≤ d ≤ a+1`.)
- **Small heights.** For `b ≤ 3`, closed formulas in Presburger arithmetic for the coefficients of `(1-q) G(a,b)`
  below rank `2a+3`; the factor `(1+q)^σ` is handled by adding two consecutive coefficients, and the inequalities
  (2) are closed by `omega` (for `b = 3`, after a case split on `a mod 6` and on the rank mod 6) instead of the
  case analysis of the note. For `b = 4`, the same formula for the steps, but a pairing of the steps instead of
  the averaging argument of the note; this needs `a ≥ 140` (the note: `a ≥ 134`), and the widths `4 ≤ a < 140` are
  in the finite certificate.
- **Middle regime.** Same bound (3) and same thresholds. The constants of the checker are those of Table 1 of
  the note multiplied by `(2ℓ)^p p!`, except for `b = 10`, where `e_0 = 625501169250` (the maximum over the
  residue classes) is used instead of `51^7`; the negative indices are checked separately (`KB.negOK`). Instead
  of the margin `m_b` of the note, three one-dimensional bounds on `h(y) = ∑_{r<b} (-1)^r C(b-1,r) (y-r)₊^p` (and
  its analogue with exponent `p-1`), verified on rational grids by the kernel with Lipschitz corrections; a
  discrete monotonicity step; an algebraic Taylor bound; the sharper `U_J = ((b+1)/2 - |J|) H + max(-c_J, 0)`.
  Only the weak inequality (second difference `≤ 0` on the band) is formalised.
- **Fourier regime.** Coefficient extraction by averaging over roots of unity; Stirling's formula from Mathlib,
  hence the constant `e√b` instead of `3√b` in bound (7); a sharper base in the elongated far tail (series lower
  bound for `e^{15/16 - 8/(3T)}`); `√b ≤ b/6` for `b ≥ 36`; `3.14 < π < 3.15`, `e < 2.7183`. Same thresholds.
  Only the weak inequality (the integral of formula (4) is `≥ 0`) is formalised.
- **Sylvester's theorem.** The note uses the exterior power `⋀^b ℂ^(a+b)` and the adjointness of the raising and
  lowering operators. The formal proof uses the homogeneous polynomials of degree `b` in the variables
  `x_0, …, x_a` over `ℚ` (monomials of weight `∑ i α_i = k` are counted by the coefficient of `q^k` in `G(a,b)`),
  with `E = ∑ (i+1)(a-i) x_{i+1} ∂_i`, `F = ∑ x_i ∂_{i+1}`, `H = [E, F]` as derivations, and deduces the injectivity
  of `E` below the middle weight from the commutation relations (`Sylvester.highest_weight`).

The finite range is checked as described in Section 6 of the note: the checker tests the monotonicity of the
coefficients of `P` on the band `⌊(ab+σ)/2⌋ < k ≤ ⌊(ab+σ+d)/2⌋` on Kronecker-packed integers
(slot widths `W = 190, 93, 60`).

## Build

Lean `v4.35.0` (see `lean-toolchain`), Mathlib tag `v4.35.0`, commit
`56a005855ea17e0b0958f73ec801ae140b0a1679` (see `lakefile.toml` and `lake-manifest.json`).

```sh
lake exe cache get   # download the prebuilt Mathlib
lake build
lake env lean Check.lean
```

`lake build` compiles without warnings. The kernel runs are the expensive part: `JinNebel/KernelCert.lean`
(about 4 minutes, peak memory about 20 GB), `JinNebel/CertRun.lean` (about 35 s, about 15 GB),
`JinNebel/Mid/GridCert.lean` (about 35 s, about 7 GB). Do not build these files in parallel on a machine with
32 GB of memory or less (for instance, build `JinNebel.CertRun`, `JinNebel.KernelCert` and
`JinNebel.Mid.GridCert` one after the other with `lake build <module>` before the final `lake build`).

## Note on authorship

The proof was found, and the formalisation produced, with the assistance of AI tools; the result is checked by the
Lean kernel.

## License

Apache License 2.0 (see `LICENSE`).
