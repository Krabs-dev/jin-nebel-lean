import JinNebel.Mid.Tools

/-!
# §4, (D): the one-variable checks on the main term, by the kernel (`decide +kernel`)

`h(y) = Σ_{r<b} (-1)^r C(b-1,r) (y-r)₊^p` (`p = b-3`) and `h₁` (same, exponent `p-1`):
* (D1) `h ≤ -μ_u` on `[b/2, (b+1)/2]`;
* (D2) `h ≥ μ_w` on `[(b-4)/2, (b-2)/2]`;
* (D3) `h₁ ≤ -κ` on `[(b-2)/2, b/2]`.
Grid `j/N` plus local Lipschitz correction (`gridOK_sound`).
-/

namespace JinNebel.Mid

/-- Coefficients `(-1)^r C(b-1,r)`, `r < b`. -/
def hcoef (b : ℕ) : List ℤ := (List.range b).map fun r => (-1) ^ r * ((b - 1).choose r : ℤ)

/-- The opposite coefficients. -/
def hneg (b : ℕ) : List ℤ := (List.range b).map fun r => -((-1) ^ r * ((b - 1).choose r : ℤ))

theorem gridU5 : gridOK (hcoef 5) 2 250 (-87) 100 625 125 = true := by decide +kernel

theorem gridW5 : gridOK (hneg 5) 2 250 (-6) 25 125 250 = true := by decide +kernel

theorem gridK5 : gridOK (hcoef 5) 1 250 (-43) 100 375 250 = true := by decide +kernel

theorem gridU6 : gridOK (hcoef 6) 3 250 (-193) 100 750 125 = true := by decide +kernel

theorem gridW6 : gridOK (hneg 6) 3 250 (-49) 50 250 250 = true := by decide +kernel

theorem gridK6 : gridOK (hcoef 6) 2 250 (-83) 100 500 250 = true := by decide +kernel

theorem gridU7 : gridOK (hcoef 7) 4 1000 (-427) 50 3500 500 = true := by decide +kernel

theorem gridW7 : gridOK (hneg 7) 4 250 (-231) 50 375 250 = true := by decide +kernel

theorem gridK7 : gridOK (hcoef 7) 3 250 (-43) 25 625 250 = true := by decide +kernel

theorem gridU8 : gridOK (hcoef 8) 5 1000 (-3287) 100 4000 500 = true := by decide +kernel

theorem gridW8 : gridOK (hneg 8) 5 250 (-2453) 100 500 250 = true := by decide +kernel

theorem gridK8 : gridOK (hcoef 8) 4 500 (-641) 100 1500 500 = true := by decide +kernel

theorem gridU9 : gridOK (hcoef 9) 6 2000 (-3511) 20 9000 1000 = true := by decide +kernel

theorem gridW9 : gridOK (hneg 9) 6 500 (-15153) 100 1250 500 = true := by decide +kernel

theorem gridK9 : gridOK (hcoef 9) 5 1000 (-3031) 100 3500 1000 = true := by decide +kernel

theorem gridU10 : gridOK (hcoef 10) 7 4000 (-26938) 25 20000 2000 = true := by decide +kernel

theorem gridW10 : gridOK (hneg 10) 7 2000 (-10663) 10 6000 2000 = true := by decide +kernel

theorem gridK10 : gridOK (hcoef 10) 6 2000 (-17357) 100 8000 2000 = true := by decide +kernel

end JinNebel.Mid
