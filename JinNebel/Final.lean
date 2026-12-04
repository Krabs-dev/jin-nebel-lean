import JinNebel.Mid.Regime
import JinNebel.Analytic.Regime

/-!
# The Jin–Nebel conjecture

`MidRegime` (§4, `Mid/Regime.lean`) and `FourierRegime` (§5, `Analytic/Regime.lean`), combined by
`main_of_analytic` (§2, §3, §6 and Sylvester's theorem).
-/

namespace JinNebel

/-- **The Jin–Nebel conjecture.** -/
theorem main : Conjecture := main_of_analytic midRegime fourierRegime

end JinNebel
