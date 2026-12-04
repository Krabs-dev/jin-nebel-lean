import JinNebel.Main
import JinNebel.Concave
import JinNebel.KernelCert
import JinNebel.Mid.GridCert

/-!
# §4, (E): assembly of the middle regime `5 ≤ b ≤ 10`, `a ≥ thr b`

With `p = b - 3`, `H = 2a + b + 1`, `X(v) = 2v + B - 2`, the second differences
`S(v) = [q^v](1-q)² G(a,b)` satisfy (subset expansion + bound (3) + Taylor (C))
`|c_b S(v) - Σ_r (-1)^r C(b,r) (X(v) - rH)₊^p| ≤ Σ_J err_J(H)`, and the main terms of the two
values `v = k+1`, `v = k+1-d` add up to at most `-(μ_u + μ_w) H^p` (Pascal + one-variable checks
(D1)–(D3)). Comparisons at the threshold, lifted to all `H ≥ H₀` by `scale_le`, conclude.
-/

namespace JinNebel.Mid

open Finset Polynomial

/-! ### Second differences -/

/-- `S(v) = [q^v] (1-q)² G(a,b)`. -/
noncomputable def S (a b : ℕ) (v : ℤ) : ℤ := fz ((1 - X) ^ 2 * Gz a b) v

theorem fz_sq (p : ℤ[X]) (v : ℤ) :
    fz ((1 - X) ^ 2 * p) v = fz p v - 2 * fz p (v - 1) + fz p (v - 2) := by
  have h1 : ((1 - X) ^ 2 * p : ℤ[X]) = (1 - X ^ 1) * ((1 - X ^ 1) * p) := by ring
  rw [h1, fz_one_sub_X_pow_mul, fz_one_sub_X_pow_mul, fz_one_sub_X_pow_mul, Nat.cast_one,
    show v - 1 - 1 = v - 2 by ring]
  ring

theorem second_diff (a b d : ℕ) (k : ℤ) :
    dl ((1 + X ^ d) * G a b) (k + 1) - dl ((1 + X ^ d) * G a b) k = S a b (k + 1) + S a b (k + 1 - d) := by
  unfold dl S
  rw [cz_one_add_X_pow_mul, cz_one_add_X_pow_mul, cz_one_add_X_pow_mul, cz_one_add_X_pow_mul,
    fz_sq, fz_sq, fz_Gz, fz_Gz, fz_Gz, fz_Gz, fz_Gz, fz_Gz,
    show k + 1 - 1 = k by ring, show k + 1 - 2 = k - 1 by ring, show k + 1 - d - 1 = k - d by ring,
    show k + 1 - d - 2 = k - 1 - d by ring]
  ring

/-! ### Subsets -/

/-- `c_J = Σ_{i ∈ J} (2i + 1 - b)` (indices `i < b` stand for `i + 1 ∈ {1..b}`). -/
def cJ (b : ℕ) (J : Finset ℕ) : ℤ := ∑ i ∈ J, (2 * (i : ℤ) + 1 - b)

theorem two_sum_shift (a b : ℕ) (J : Finset ℕ) :
    2 * ((∑ i ∈ J, (a + i + 1) : ℕ) : ℤ) = J.card * ((2 * a + b + 1 : ℕ) : ℤ) + cJ b J := by
  rw [cJ]
  push_cast
  rw [mul_sum]
  calc ∑ i ∈ J, 2 * ((a : ℤ) + i + 1) = ∑ i ∈ J, ((2 * (a : ℤ) + b + 1) + (2 * i + 1 - b)) :=
        sum_congr rfl fun i _ => by ring
    _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul]

theorem abs_cJ_le {b : ℕ} {J : Finset ℕ} (hJ : J ⊆ range b) : |cJ b J| ≤ b * b := by
  rw [cJ]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ i ∈ J, |2 * (i : ℤ) + 1 - b| ≤ b := fun i hi => by
    have := mem_range.mp (hJ hi)
    rw [abs_le]; constructor <;> omega
  refine (sum_le_sum h1).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have := card_le_card hJ
  rw [card_range] at this
  have : (J.card : ℤ) ≤ b := by exact_mod_cast this
  nlinarith

/-- The reflection `i ↦ b - 1 - i` changes the sign of `c_J`: the linear Taylor terms cancel. -/
theorem sum_mul_cJ (b : ℕ) (f : ℕ → ℚ) :
    ∑ J ∈ (range b).powerset, f J.card * (cJ b J : ℚ) = 0 := by
  set σ : Finset ℕ → Finset ℕ := fun J => J.image (fun i => b - 1 - i) with hσ
  have inj : ∀ J ∈ (range b).powerset, Set.InjOn (fun i => b - 1 - i) (J : Set ℕ) := by
    intro J hJ x hx y hy hxy
    have := mem_range.mp (mem_powerset.mp hJ hx)
    have := mem_range.mp (mem_powerset.mp hJ hy)
    simp only at hxy; omega
  have mem : ∀ J ∈ (range b).powerset, σ J ∈ (range b).powerset := by
    intro J hJ
    rw [mem_powerset]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    have := mem_range.mp (mem_powerset.mp hJ hi)
    exact mem_range.mpr (by omega)
  have invol : ∀ J ∈ (range b).powerset, σ (σ J) = J := by
    intro J hJ
    simp only [hσ, image_image]
    rw [image_congr (g := id) (fun i hi => by
      have := mem_range.mp (mem_powerset.mp hJ hi)
      simp only [Function.comp, id]; omega), image_id]
  have card : ∀ J ∈ (range b).powerset, (σ J).card = J.card := fun J hJ =>
    card_image_of_injOn (inj J hJ)
  have sgn : ∀ J ∈ (range b).powerset, cJ b (σ J) = -cJ b J := by
    intro J hJ
    rw [cJ, cJ, sum_image (inj J hJ), ← sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp (mem_powerset.mp hJ hi)
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  have key : ∑ J ∈ (range b).powerset, f J.card * (cJ b J : ℚ) =
      ∑ J ∈ (range b).powerset, -(f J.card * (cJ b J : ℚ)) :=
    sum_nbij' σ σ mem mem invol invol fun J hJ => by
      rw [card J hJ, sgn J hJ]; push_cast; ring
  rw [sum_neg_distrib] at key
  linarith

/-! ### Main terms -/

/-- `Σ_{r ≤ n} (-1)^r C(n,r) (s - rH)₊^q`. -/
def Mq (n q : ℕ) (H s : ℚ) : ℚ := ∑ r ∈ range (n + 1), (-1 : ℚ) ^ r * (n.choose r : ℚ) * pp q (s - r * H)

theorem Mq_powerset (b q : ℕ) (H s : ℚ) :
    ∑ J ∈ (range b).powerset, (-1 : ℚ) ^ J.card * pp q (s - J.card * H) = Mq b q H s := by
  rw [sum_powerset_apply_card (fun m => (-1 : ℚ) ^ m * pp q (s - m * H)), card_range, Mq]
  refine sum_congr rfl fun r _ => ?_
  rw [nsmul_eq_mul]; ring

/-- Pascal: `M_{n+1}(s) = M_n(s) - M_n(s - H)`. -/
theorem Mq_succ (n q : ℕ) (H s : ℚ) : Mq (n + 1) q H s = Mq n q H s - Mq n q H (s - H) := by
  unfold Mq
  rw [sum_range_succ' _ (n + 1)]
  have e0 : ∑ r ∈ range (n + 1), (-1 : ℚ) ^ (r + 1) * ((n + 1).choose (r + 1) : ℚ) *
      pp q (s - ((r + 1 : ℕ) : ℚ) * H) =
      ∑ r ∈ range (n + 1), (-1 : ℚ) ^ (r + 1) * (n.choose r : ℚ) * pp q (s - ((r + 1 : ℕ) : ℚ) * H) +
      ∑ r ∈ range (n + 1), (-1 : ℚ) ^ (r + 1) * (n.choose (r + 1) : ℚ) *
        pp q (s - ((r + 1 : ℕ) : ℚ) * H) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    rw [Nat.choose_succ_succ', Nat.cast_add]; ring
  have e1 : ∑ r ∈ range (n + 1), (-1 : ℚ) ^ (r + 1) * (n.choose r : ℚ) * pp q (s - ((r + 1 : ℕ) : ℚ) * H) =
      -∑ r ∈ range (n + 1), (-1 : ℚ) ^ r * (n.choose r : ℚ) * pp q (s - H - r * H) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun r _ => ?_
    rw [show s - ((r + 1 : ℕ) : ℚ) * H = s - H - r * H by push_cast; ring, pow_succ]; ring
  have e2 : ∑ r ∈ range (n + 1), (-1 : ℚ) ^ (r + 1) * (n.choose (r + 1) : ℚ) *
      pp q (s - ((r + 1 : ℕ) : ℚ) * H) + (-1 : ℚ) ^ 0 * ((n + 1).choose 0 : ℚ) * pp q (s - ((0 : ℕ) : ℚ) * H) =
      ∑ r ∈ range (n + 1), (-1 : ℚ) ^ r * (n.choose r : ℚ) * pp q (s - r * H) := by
    have := sum_range_succ' (fun r => (-1 : ℚ) ^ r * (n.choose r : ℚ) * pp q (s - r * H)) (n + 1)
    rw [sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_mul, add_zero] at this
    rw [this]; simp
  linarith

theorem pp_scale (q : ℕ) {H : ℚ} (hH : 0 < H) (s r : ℚ) :
    pp q (s - r * H) = H ^ q * pp q (s / H - r) := by
  rw [pp, pp, ← mul_pow]
  congr 1
  rw [mul_max_of_nonneg _ _ hH.le, mul_zero]
  congr 1
  field_simp

/-- Homogeneity: `M_n(s) = H^q h(s/H)` with the coefficient list of `GridCert.lean`. -/
theorem Mq_hom (n q : ℕ) {H : ℚ} (hH : 0 < H) (s : ℚ) :
    Mq n q H s = H ^ q * gF q (s / H) (hcoef (n + 1)) 0 := by
  rw [hcoef, gF_map_range, Mq, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [pp_scale q hH]
  push_cast
  ring

theorem gF_hneg (b q : ℕ) (y : ℚ) : gF q y (hneg b) 0 = -gF q y (hcoef b) 0 := by
  rw [hneg, hcoef, gF_map_range, gF_map_range, ← sum_neg_distrib]
  refine sum_congr rfl fun r _ => ?_
  push_cast; ring

/-! ### The error of one subset -/

/-- `U_J = ((b+1)/2 - |J|) H + max(-c_J, 0)`: bounds both Taylor arguments. -/
def UJ (b : ℕ) (J : Finset ℕ) (H : ℚ) : ℚ := (((b : ℚ) + 1) / 2 - J.card) * H + max (-(cJ b J : ℚ)) 0

/-- Error of the subset `J`: bound (3) plus Taylor (C); zero when `2|J| > b + 1`. -/
def errJ (b L : ℕ) (Ebd : List ℤ) (H : ℚ) (J : Finset ℕ) : ℚ :=
  if 2 * J.card ≤ b + 1 then
    (∑ j ∈ range (b - 3), (Ebd.getD j 0 : ℚ) / L * UJ b J H ^ j) +
      ((b - 3).choose 2 : ℚ) * (cJ b J : ℚ) ^ 2 * UJ b J H ^ (b - 3 - 2)
  else 0

theorem Xk_sub (a b : ℕ) (J : Finset ℕ) (v : ℤ) :
    ((KB.Xk b (v - ((∑ i ∈ J, (a + i + 1) : ℕ) : ℤ)) : ℤ) : ℚ) =
      (KB.Xk b v : ℚ) - J.card * ((2 * a + b + 1 : ℕ) : ℚ) - cJ b J := by
  have h := two_sum_shift a b J
  have : KB.Xk b (v - ((∑ i ∈ J, (a + i + 1) : ℕ) : ℤ)) =
      KB.Xk b v - (J.card * ((2 * a + b + 1 : ℕ) : ℤ) + cJ b J) := by
    unfold KB.Xk; linarith
  rw [this]; push_cast; ring

theorem Xk_cast (b : ℕ) (k : ℤ) :
    ((KB.Xk b k : ℤ) : ℚ) = 2 * (k : ℚ) + ((b * (b + 1) / 2 : ℕ) : ℚ) - 2 := by
  simp only [KB.Xk, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]

theorem B_ge {b : ℕ} (hb : 5 ≤ b) : 15 ≤ b * (b + 1) / 2 := by
  rw [Nat.le_div_iff_mul_le (by norm_num)]; nlinarith

theorem errJ_bound {b ℓ W : ℕ} {Ebd : List ℤ} (hE : KB.ebCheck b ℓ W Ebd = true)
    (hEbd : ∀ j, 0 ≤ Ebd.getD j 0) (hL : 0 < KB.LL b ℓ) (hb : 5 ≤ b) (a : ℕ) {J : Finset ℕ}
    (hJ : J ∈ (range b).powerset) (v : ℤ)
    (hH : 2 * ((b * b : ℕ) : ℚ) ≤ ((2 * a + b + 1 : ℕ) : ℚ))
    (hv : 2 * (KB.Xk b v : ℚ) ≤ ((b : ℚ) + 1) * ((2 * a + b + 1 : ℕ) : ℚ)) :
    |(KB.cb b : ℚ) * (Ez b (v - ((∑ i ∈ J, (a + i + 1) : ℕ) : ℤ)) : ℚ)
        - pp (b - 3) ((KB.Xk b v : ℚ) - J.card * ((2 * a + b + 1 : ℕ) : ℚ))
        + (cJ b J : ℚ) * ((b - 3 : ℕ) : ℚ) *
          pp (b - 3 - 1) ((KB.Xk b v : ℚ) - J.card * ((2 * a + b + 1 : ℕ) : ℚ))|
      ≤ errJ b (KB.LL b ℓ) Ebd ((2 * a + b + 1 : ℕ) : ℚ) J := by
  set H : ℚ := ((2 * a + b + 1 : ℕ) : ℚ) with hHdef
  set X : ℚ := (KB.Xk b v : ℚ) - J.card * H with hX
  set k' : ℤ := v - ((∑ i ∈ J, (a + i + 1) : ℕ) : ℤ) with hk'
  have hY : ((KB.Xk b k' : ℤ) : ℚ) = X - cJ b J := by rw [hk', Xk_sub, hX]
  have hH0 : 0 ≤ H := by positivity
  have hc : |(cJ b J : ℚ)| ≤ ((b * b : ℕ) : ℚ) := by
    have := abs_cJ_le (mem_powerset.mp hJ)
    push_cast
    exact_mod_cast this
  have hp : 2 ≤ b - 3 := by omega
  by_cases hr : 2 * J.card ≤ b + 1
  · rw [errJ, ite_eq_left hr]
    set U := UJ b J H with hU
    have hr' : (2 * J.card : ℚ) ≤ b + 1 := by exact_mod_cast hr
    have hα : 0 ≤ ((b : ℚ) + 1) / 2 - J.card := by linarith
    have hU0 : 0 ≤ U := add_nonneg (mul_nonneg hα hH0) (le_max_right _ _)
    have hXU : X ≤ U := by
      rw [hX, hU, UJ]
      nlinarith [le_max_right (-(cJ b J : ℚ)) 0]
    have hYU : X - cJ b J ≤ U := by
      rw [hX, hU, UJ]
      nlinarith [le_max_left (-(cJ b J : ℚ)) 0]
    have hEq : (KB.LL b ℓ : ℚ) * |(KB.cb b : ℚ) * (Ez b k' : ℚ) - pp (b - 3) (X - cJ b J)| ≤
        ∑ j ∈ range (b - 3), (Ebd.getD j 0 : ℚ) * max (X - cJ b J) 0 ^ j := by
      have := (Int.cast_le (R := ℚ)).mpr (KB.E_bound hE k')
      push_cast at this
      rw [hY] at this
      simpa [pp] using this
    have hL' : (0 : ℚ) < KB.LL b ℓ := by exact_mod_cast hL
    have hE2 : |(KB.cb b : ℚ) * (Ez b k' : ℚ) - pp (b - 3) (X - cJ b J)| ≤
        ∑ j ∈ range (b - 3), (Ebd.getD j 0 : ℚ) / (KB.LL b ℓ) * U ^ j := by
      calc |(KB.cb b : ℚ) * (Ez b k' : ℚ) - pp (b - 3) (X - cJ b J)|
          = ((KB.LL b ℓ : ℚ) * |(KB.cb b : ℚ) * (Ez b k' : ℚ) - pp (b - 3) (X - cJ b J)|) /
              (KB.LL b ℓ) := by field_simp
        _ ≤ (∑ j ∈ range (b - 3), (Ebd.getD j 0 : ℚ) * max (X - cJ b J) 0 ^ j) / (KB.LL b ℓ) :=
            div_le_div_of_nonneg_right hEq hL'.le
        _ = ∑ j ∈ range (b - 3), (Ebd.getD j 0 : ℚ) / (KB.LL b ℓ) * max (X - cJ b J) 0 ^ j := by
            rw [sum_div]; refine sum_congr rfl fun j _ => by ring
        _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (le_max_right _ _) (max_le hYU hU0) _)
            (div_nonneg (by exact_mod_cast hEbd j) hL'.le)
    have hT := taylor_pp hp hYU hXU hU0
    rw [show X - cJ b J - X = -(cJ b J : ℚ) by ring, neg_sq] at hT
    have e : (KB.cb b : ℚ) * (Ez b k' : ℚ) - pp (b - 3) X + (cJ b J : ℚ) * ((b - 3 : ℕ) : ℚ) * pp (b - 3 - 1) X =
        ((KB.cb b : ℚ) * (Ez b k' : ℚ) - pp (b - 3) (X - cJ b J)) +
          (pp (b - 3) (X - cJ b J) - pp (b - 3) X - ((b - 3 : ℕ) : ℚ) * pp (b - 3 - 1) X * -(cJ b J : ℚ)) := by
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith
  · rw [errJ, ite_eq_right hr]
    have hr' : (b : ℚ) + 2 ≤ 2 * J.card := by exact_mod_cast (by omega : b + 2 ≤ 2 * J.card)
    have hXH : 2 * X ≤ -H := by
      rw [hX]; nlinarith [mul_le_mul_of_nonneg_right hr' hH0]
    have hcneg := neg_abs_le (cJ b J : ℚ)
    have hY0 : X - cJ b J ≤ 0 := by linarith
    have hX0 : X ≤ 0 := by linarith
    rw [pp_of_nonpos (by omega) hX0, pp_of_nonpos (by omega) hX0]
    have hk : k' < 0 := by
      have h1 : ((KB.Xk b k' : ℤ) : ℚ) ≤ 0 := by rw [hY]; exact hY0
      have h2 : KB.Xk b k' ≤ 0 := by exact_mod_cast h1
      have := B_ge hb
      unfold KB.Xk at h2
      omega
    rw [Ez, ite_eq_left hk]
    simp

/-- `|c_b S(v) - M_b(X(v))| ≤ Σ_J err_J(H)`. -/
theorem S_approx {b ℓ W : ℕ} {Ebd : List ℤ} (hE : KB.ebCheck b ℓ W Ebd = true)
    (hEbd : ∀ j, 0 ≤ Ebd.getD j 0) (hL : 0 < KB.LL b ℓ) (hb : 5 ≤ b) (a : ℕ) (v : ℤ)
    (hH : 2 * ((b * b : ℕ) : ℚ) ≤ ((2 * a + b + 1 : ℕ) : ℚ))
    (hv : 2 * (KB.Xk b v : ℚ) ≤ ((b : ℚ) + 1) * ((2 * a + b + 1 : ℕ) : ℚ)) :
    |(KB.cb b : ℚ) * (S a b v : ℚ) - Mq b (b - 3) ((2 * a + b + 1 : ℕ) : ℚ) (KB.Xk b v)| ≤
      ∑ J ∈ (range b).powerset, errJ b (KB.LL b ℓ) Ebd ((2 * a + b + 1 : ℕ) : ℚ) J := by
  set H : ℚ := ((2 * a + b + 1 : ℕ) : ℚ) with hHdef
  rw [S, fz_second]
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [← Mq_powerset]
  have hR := sum_mul_cJ b
    (fun r => (-1 : ℚ) ^ r * ((b - 3 : ℕ) : ℚ) * pp (b - 3 - 1) ((KB.Xk b v : ℚ) - r * H))
  have e : (KB.cb b : ℚ) * ∑ J ∈ (range b).powerset,
        (-1 : ℚ) ^ J.card * (Ez b (v - ((∑ i ∈ J, (a + i + 1) : ℕ) : ℤ)) : ℚ) -
      ∑ J ∈ (range b).powerset, (-1 : ℚ) ^ J.card * pp (b - 3) ((KB.Xk b v : ℚ) - J.card * H) =
      ∑ J ∈ (range b).powerset, (-1 : ℚ) ^ J.card *
        ((KB.cb b : ℚ) * (Ez b (v - ((∑ i ∈ J, (a + i + 1) : ℕ) : ℤ)) : ℚ)
          - pp (b - 3) ((KB.Xk b v : ℚ) - J.card * H)
          + (cJ b J : ℚ) * ((b - 3 : ℕ) : ℚ) * pp (b - 3 - 1) ((KB.Xk b v : ℚ) - J.card * H)) -
      ∑ J ∈ (range b).powerset, (-1 : ℚ) ^ J.card * ((b - 3 : ℕ) : ℚ) *
        pp (b - 3 - 1) ((KB.Xk b v : ℚ) - J.card * H) * (cJ b J : ℚ) := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun J _ => by ring
  rw [e, hR, sub_zero]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun J hJ => ?_)
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact errJ_bound hE hEbd hL hb a hJ v hH hv

/-! ### (D3): discrete monotonicity of `M_{b-1}` on `[(b-2)H/2, bH/2]` -/

theorem Mh_step {b : ℕ} (hb : 5 ≤ b) {H κ : ℚ} (hH : 0 < H)
    (hK : ∀ y : ℚ, ((b : ℚ) - 2) / 2 ≤ y → y ≤ (b : ℚ) / 2 → gF (b - 3 - 1) y (hcoef b) 0 ≤ -κ)
    (hnum : ∑ r ∈ range b, ((b - 1).choose r : ℚ) * ((b - 3).choose 2 : ℚ) *
        (max (((b : ℚ) - 2 * r) / 2) 0 * H) ^ (b - 3 - 2) ≤ ((b - 3 : ℕ) : ℚ) * κ * H ^ (b - 3 - 1))
    {s : ℚ} (hs1 : ((b : ℚ) - 2) * H ≤ 2 * s) (hs2 : 2 * (s + 1) ≤ b * H) :
    Mq (b - 1) (b - 3) H (s + 1) ≤ Mq (b - 1) (b - 3) H s := by
  obtain ⟨n, rfl⟩ : ∃ n, b = n + 1 := ⟨b - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hnum ⊢
  set p := n + 1 - 3 with hpdef
  have hp : 2 ≤ p := by omega
  have hlead : ∑ r ∈ range (n + 1), (-1 : ℚ) ^ r * (n.choose r : ℚ) * ((p : ℚ) * pp (p - 1) (s - r * H)) =
      (p : ℚ) * H ^ (p - 1) * gF (p - 1) (s / H) (hcoef (n + 1)) 0 := by
    have := Mq_hom n (p - 1) hH s
    unfold Mq at this
    rw [mul_assoc, ← this, mul_sum]
    refine sum_congr rfl fun r _ => by ring
  have hK' : gF (p - 1) (s / H) (hcoef (n + 1)) 0 ≤ -κ :=
    hK (s / H) (by rw [le_div_iff₀ hH]; push_cast at hs1 ⊢; linarith)
      (by rw [div_le_iff₀ hH]; push_cast at hs2 ⊢; linarith)
  have hdiff : Mq n p H (s + 1) - Mq n p H s -
      ∑ r ∈ range (n + 1), (-1 : ℚ) ^ r * (n.choose r : ℚ) * ((p : ℚ) * pp (p - 1) (s - r * H)) ≤
      ∑ r ∈ range (n + 1), (n.choose r : ℚ) * (p.choose 2 : ℚ) *
        (max ((((n + 1 : ℕ) : ℚ) - 2 * r) / 2) 0 * H) ^ (p - 2) := by
    unfold Mq
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_le_sum fun r _ => ?_
    set V := max ((((n + 1 : ℕ) : ℚ) - 2 * r) / 2) 0 * H with hV
    have hV1 : s + 1 - r * H ≤ V := by
      rw [hV]
      have := le_max_left ((((n + 1 : ℕ) : ℚ) - 2 * r) / 2) 0
      have h2 : ((((n + 1 : ℕ) : ℚ) - 2 * r) / 2) * H ≤ max ((((n + 1 : ℕ) : ℚ) - 2 * r) / 2) 0 * H :=
        mul_le_mul_of_nonneg_right this hH.le
      push_cast at hs2 h2 ⊢
      nlinarith
    have hV0 : 0 ≤ V := mul_nonneg (le_max_right _ _) hH.le
    have hT := taylor_pp (x := s + 1 - r * H) (y := s - r * H) hp hV1 (by linarith) hV0
    rw [show s + 1 - r * H - (s - r * H) = 1 by ring, one_pow, mul_one, mul_one] at hT
    have hc : (0 : ℚ) ≤ n.choose r := Nat.cast_nonneg _
    calc (-1 : ℚ) ^ r * (n.choose r : ℚ) * pp p (s + 1 - r * H) - (-1 : ℚ) ^ r * (n.choose r : ℚ) *
          pp p (s - r * H) - (-1 : ℚ) ^ r * (n.choose r : ℚ) * ((p : ℚ) * pp (p - 1) (s - r * H))
        = (-1 : ℚ) ^ r * (n.choose r : ℚ) *
            (pp p (s + 1 - r * H) - pp p (s - r * H) - (p : ℚ) * pp (p - 1) (s - r * H)) := by ring
      _ ≤ |(-1 : ℚ) ^ r * (n.choose r : ℚ) *
            (pp p (s + 1 - r * H) - pp p (s - r * H) - (p : ℚ) * pp (p - 1) (s - r * H))| :=
          le_abs_self _
      _ = (n.choose r : ℚ) * |pp p (s + 1 - r * H) - pp p (s - r * H) - (p : ℚ) * pp (p - 1) (s - r * H)| := by
          rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hc]
      _ ≤ (n.choose r : ℚ) * ((p.choose 2 : ℚ) * V ^ (p - 2)) := mul_le_mul_of_nonneg_left hT hc
      _ = _ := by ring
  have hpH : (0 : ℚ) ≤ (p : ℚ) * H ^ (p - 1) := by positivity
  have := mul_le_mul_of_nonneg_left hK' hpH
  rw [hlead] at hdiff
  linarith

theorem Mh_mono {b : ℕ} (hb : 5 ≤ b) {H κ : ℚ} (hH : 0 < H)
    (hK : ∀ y : ℚ, ((b : ℚ) - 2) / 2 ≤ y → y ≤ (b : ℚ) / 2 → gF (b - 3 - 1) y (hcoef b) 0 ≤ -κ)
    (hnum : ∑ r ∈ range b, ((b - 1).choose r : ℚ) * ((b - 3).choose 2 : ℚ) *
        (max (((b : ℚ) - 2 * r) / 2) 0 * H) ^ (b - 3 - 2) ≤ ((b - 3 : ℕ) : ℚ) * κ * H ^ (b - 3 - 1))
    {s : ℚ} (hs1 : ((b : ℚ) - 2) * H ≤ 2 * s) :
    ∀ m : ℕ, 2 * (s + m) ≤ b * H → Mq (b - 1) (b - 3) H (s + m) ≤ Mq (b - 1) (b - 3) H s
  | 0, _ => by simp
  | m + 1, h => by
    have ih := Mh_mono hb hH hK hnum hs1 m (by push_cast at h; linarith)
    have st := Mh_step hb hH hK hnum (s := s + m) (by have : (0 : ℚ) ≤ m := Nat.cast_nonneg m; linarith)
      (by push_cast at h; linarith)
    push_cast
    rw [← add_assoc]
    linarith

/-- The main terms of the two values: `M_b(t) + M_b(t - 2d) ≤ -(μ_u + μ_w) H^p`. -/
theorem main_bound {b : ℕ} (hb : 5 ≤ b) {Hn d : ℕ} {μu μw κ : ℚ}
    (hU : ∀ y : ℚ, (b : ℚ) / 2 ≤ y → y ≤ ((b : ℚ) + 1) / 2 → gF (b - 3) y (hcoef b) 0 ≤ -μu)
    (hW : ∀ y : ℚ, ((b : ℚ) - 4) / 2 ≤ y → y ≤ ((b : ℚ) - 2) / 2 → μw ≤ gF (b - 3) y (hcoef b) 0)
    (hK : ∀ y : ℚ, ((b : ℚ) - 2) / 2 ≤ y → y ≤ (b : ℚ) / 2 → gF (b - 3 - 1) y (hcoef b) 0 ≤ -κ)
    (hnum : ∑ r ∈ range b, ((b - 1).choose r : ℚ) * ((b - 3).choose 2 : ℚ) *
        (max (((b : ℚ) - 2 * r) / 2) 0 * Hn) ^ (b - 3 - 2) ≤ ((b - 3 : ℕ) : ℚ) * κ * (Hn : ℚ) ^ (b - 3 - 1))
    (hH : 0 < Hn) (hd : 2 * d ≤ Hn) {t : ℚ} (h1 : b * (Hn : ℚ) ≤ 2 * t) (h2 : 2 * t ≤ b * Hn + 2 * d) :
    Mq b (b - 3) Hn t + Mq b (b - 3) Hn (t - 2 * d) ≤ -(μu + μw) * (Hn : ℚ) ^ (b - 3) := by
  set H : ℚ := (Hn : ℚ) with hHdef
  have hH' : (0 : ℚ) < H := by rw [hHdef]; exact_mod_cast hH
  have hd' : 2 * (d : ℚ) ≤ H := by rw [hHdef]; exact_mod_cast hd
  have hd0 : (0 : ℚ) ≤ d := Nat.cast_nonneg d
  have mono := Mh_mono hb hH' hK hnum (s := t - H) (by linarith) (Hn - 2 * d)
    (by rw [Nat.cast_sub hd]; push_cast; linarith)
  rw [Nat.cast_sub hd, show t - H + ((Hn : ℚ) - ((2 * d : ℕ) : ℚ)) = t - 2 * d by push_cast; ring] at mono
  obtain ⟨n, rfl⟩ : ∃ n, b = n + 1 := ⟨b - 1, by omega⟩
  rw [Nat.add_sub_cancel] at mono
  rw [Mq_succ, Mq_succ]
  have hHp : (0 : ℚ) < H ^ (n + 1 - 3) := by positivity
  have A : Mq n (n + 1 - 3) H t ≤ -μu * H ^ (n + 1 - 3) := by
    rw [Mq_hom n _ hH']
    have := hU (t / H) (by rw [le_div_iff₀ hH']; linarith) (by rw [div_le_iff₀ hH']; push_cast at h2 ⊢; linarith)
    nlinarith
  have Bv : μw * H ^ (n + 1 - 3) ≤ Mq n (n + 1 - 3) H (t - 2 * d - H) := by
    rw [Mq_hom n _ hH']
    have := hW ((t - 2 * d - H) / H) (by rw [le_div_iff₀ hH']; push_cast at h1 ⊢; linarith)
      (by rw [div_le_iff₀ hH']; push_cast at h2 ⊢; linarith)
    nlinarith
  linarith

/-! ### Lifting the comparisons from `H₀` to `H ≥ H₀` -/

theorem errJ_lift {b L : ℕ} {Ebd : List ℤ} (hEbd : ∀ j, 0 ≤ Ebd.getD j 0) (hL : 0 < L)
    (hb : 5 ≤ b) {H0 H : ℚ} (h0 : 0 < H0) (hH : H0 ≤ H) (J : Finset ℕ) :
    errJ b L Ebd H J * H0 ^ (b - 3) ≤ errJ b L Ebd H0 J * H ^ (b - 3) := by
  unfold errJ
  split_ifs with hr
  · have hr' : (2 * J.card : ℚ) ≤ b + 1 := by exact_mod_cast hr
    have hα : 0 ≤ ((b : ℚ) + 1) / 2 - J.card := by linarith
    have hβ : 0 ≤ max (-(cJ b J : ℚ)) 0 := le_max_right _ _
    have hL' : (0 : ℚ) < L := by exact_mod_cast hL
    rw [add_mul, add_mul, sum_mul, sum_mul]
    refine add_le_add (sum_le_sum fun j hj => ?_) ?_
    · have hj' : j ≤ b - 3 := (mem_range.mp hj).le
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (scale_le hα hβ h0 hH hj')
        (div_nonneg (by exact_mod_cast hEbd j) hL'.le)
    · have hs := scale_le (j := b - 3 - 2) (P := b - 3) hα hβ h0 hH (by omega)
      have hc : (0 : ℚ) ≤ ((b - 3).choose 2 : ℚ) * (cJ b J : ℚ) ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_left hs hc
      unfold UJ
      linarith
  · simp

/-! ### The generic statement -/

theorem getD_nonneg {l : List ℤ} (h : ∀ x ∈ l, 0 ≤ x) (j : ℕ) : 0 ≤ l.getD j 0 := by
  rw [List.getD_eq_getElem?_getD]
  cases hj : l[j]? with
  | none => simp
  | some x => simpa using h x (List.mem_of_getElem? hj)

theorem mid_generic {b ℓ W : ℕ} {Ebd : List ℤ} (hE : KB.ebCheck b ℓ W Ebd = true) (hb : 5 ≤ b)
    (hL : 0 < KB.LL b ℓ) (hEbd : ∀ j, 0 ≤ Ebd.getD j 0) {μu μw κ : ℚ}
    (hU : ∀ y : ℚ, (b : ℚ) / 2 ≤ y → y ≤ ((b : ℚ) + 1) / 2 → gF (b - 3) y (hcoef b) 0 ≤ -μu)
    (hW : ∀ y : ℚ, ((b : ℚ) - 4) / 2 ≤ y → y ≤ ((b : ℚ) - 2) / 2 → gF (b - 3) y (hneg b) 0 ≤ -μw)
    (hK : ∀ y : ℚ, ((b : ℚ) - 2) / 2 ≤ y → y ≤ (b : ℚ) / 2 → gF (b - 3 - 1) y (hcoef b) 0 ≤ -κ)
    (a0 : ℕ) (ha0 : b * b ≤ a0)
    (hn1 : 2 * ∑ J ∈ (range b).powerset, errJ b (KB.LL b ℓ) Ebd ((2 * a0 + b + 1 : ℕ) : ℚ) J ≤
      (μu + μw) * ((2 * a0 + b + 1 : ℕ) : ℚ) ^ (b - 3))
    (hn3 : ∑ r ∈ range b, ((b - 1).choose r : ℚ) * ((b - 3).choose 2 : ℚ) *
        (max (((b : ℚ) - 2 * r) / 2) 0 * ((2 * a0 + b + 1 : ℕ) : ℚ)) ^ (b - 3 - 2) ≤
      ((b - 3 : ℕ) : ℚ) * κ * ((2 * a0 + b + 1 : ℕ) : ℚ) ^ (b - 3 - 1)) :
    ∀ a d : ℕ, a0 ≤ a → d ≤ a + 1 → Target a b d := by
  intro a d ha hd
  set H0 : ℚ := ((2 * a0 + b + 1 : ℕ) : ℚ) with hH0def
  set H : ℚ := ((2 * a + b + 1 : ℕ) : ℚ) with hHdef
  have hH0 : 0 < H0 := by positivity
  have hHH : H0 ≤ H := by rw [hH0def, hHdef]; exact_mod_cast (by omega : 2 * a0 + b + 1 ≤ 2 * a + b + 1)
  have hHp : 0 < H ^ (b - 3) := by positivity
  have hH0p : 0 < H0 ^ (b - 3) := by positivity
  -- (D3) comparison at `H`
  have hn3' : ∑ r ∈ range b, ((b - 1).choose r : ℚ) * ((b - 3).choose 2 : ℚ) *
      (max (((b : ℚ) - 2 * r) / 2) 0 * H) ^ (b - 3 - 2) ≤ ((b - 3 : ℕ) : ℚ) * κ * H ^ (b - 3 - 1) := by
    have hl : (∑ r ∈ range b, ((b - 1).choose r : ℚ) * ((b - 3).choose 2 : ℚ) *
        (max (((b : ℚ) - 2 * r) / 2) 0 * H) ^ (b - 3 - 2)) * H0 ^ (b - 3 - 1) ≤
        (∑ r ∈ range b, ((b - 1).choose r : ℚ) * ((b - 3).choose 2 : ℚ) *
        (max (((b : ℚ) - 2 * r) / 2) 0 * H0) ^ (b - 3 - 2)) * H ^ (b - 3 - 1) := by
      rw [sum_mul, sum_mul]
      refine sum_le_sum fun r _ => ?_
      have := scale_le (le_max_right (((b : ℚ) - 2 * r) / 2) 0) le_rfl hH0 hHH
        (j := b - 3 - 2) (P := b - 3 - 1) (by omega)
      simp only [add_zero] at this
      have hc : (0 : ℚ) ≤ ((b - 1).choose r : ℚ) * ((b - 3).choose 2 : ℚ) := by positivity
      have := mul_le_mul_of_nonneg_left this hc
      linarith
    have h3 := mul_le_mul_of_nonneg_right hn3 (pow_nonneg (le_of_lt (lt_of_lt_of_le hH0 hHH)) (b - 3 - 1))
    have hpos : 0 < H0 ^ (b - 3 - 1) := by positivity
    have : (∑ r ∈ range b, ((b - 1).choose r : ℚ) * ((b - 3).choose 2 : ℚ) *
        (max (((b : ℚ) - 2 * r) / 2) 0 * H) ^ (b - 3 - 2)) * H0 ^ (b - 3 - 1) ≤
        (((b - 3 : ℕ) : ℚ) * κ * H ^ (b - 3 - 1)) * H0 ^ (b - 3 - 1) := by
      exact hl.trans (h3.trans (le_of_eq (by ring)))
    exact le_of_mul_le_mul_right this hpos
  -- error comparison at `H`
  have hn1' : 2 * ∑ J ∈ (range b).powerset, errJ b (KB.LL b ℓ) Ebd H J ≤ (μu + μw) * H ^ (b - 3) := by
    have hl : (∑ J ∈ (range b).powerset, errJ b (KB.LL b ℓ) Ebd H J) * H0 ^ (b - 3) ≤
        (∑ J ∈ (range b).powerset, errJ b (KB.LL b ℓ) Ebd H0 J) * H ^ (b - 3) := by
      rw [sum_mul, sum_mul]
      exact sum_le_sum fun J _ => errJ_lift hEbd hL hb hH0 hHH J
    have h3 := mul_le_mul_of_nonneg_right hn1 hHp.le
    have : (2 * ∑ J ∈ (range b).powerset, errJ b (KB.LL b ℓ) Ebd H J) * H0 ^ (b - 3) ≤
        ((μu + μw) * H ^ (b - 3)) * H0 ^ (b - 3) := by nlinarith
    exact le_of_mul_le_mul_right this hH0p
  have hW' : ∀ y : ℚ, ((b : ℚ) - 4) / 2 ≤ y → y ≤ ((b : ℚ) - 2) / 2 → μw ≤ gF (b - 3) y (hcoef b) 0 :=
    fun y h1 h2 => by have := hW y h1 h2; rw [gF_hneg] at this; linarith
  refine target_of_concave fun k hk1 hk2 => ?_
  have hsd := second_diff a b d k
  suffices hS : S a b (k + 1) + S a b (k + 1 - d) ≤ 0 by linarith
  have hcb : (0 : ℚ) < KB.cb b := by unfold KB.cb; positivity
  have hB : 2 * ((b * (b + 1) / 2 : ℕ) : ℚ) = (b : ℚ) * (b + 1) := by
    have := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self b)
    exact_mod_cast this
  have hk1' : ((a * b : ℕ) : ℚ) < 2 * (k : ℚ) := by exact_mod_cast hk1
  have hk2' : 2 * (k : ℚ) ≤ ((a * b : ℕ) : ℚ) + d := by exact_mod_cast hk2
  push_cast at hk1' hk2'
  set t : ℚ := ((KB.Xk b (k + 1) : ℤ) : ℚ) with ht
  have htv : t = 2 * k + ((b * (b + 1) / 2 : ℕ) : ℚ) := by
    rw [ht, Xk_cast]; simp only [Int.cast_add, Int.cast_one]; ring
  have ht2 : ((KB.Xk b (k + 1 - d) : ℤ) : ℚ) = t - 2 * d := by
    rw [htv, Xk_cast]; simp only [Int.cast_add, Int.cast_sub, Int.cast_one, Int.cast_natCast]; ring
  have hHv : H = 2 * a + b + 1 := by rw [hHdef]; push_cast; ring
  have hd2 : 2 * (d : ℚ) ≤ H := by
    have : (d : ℚ) ≤ a + 1 := by exact_mod_cast hd
    have : (1 : ℚ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
    rw [hHv]; linarith
  have hbH : (b : ℚ) * H = 2 * (a * b) + 2 * ((b * (b + 1) / 2 : ℕ) : ℚ) := by rw [hB, hHv]; ring
  have h1 : (b : ℚ) * H ≤ 2 * t := by rw [htv, hbH]; linarith
  have h2 : 2 * t ≤ (b : ℚ) * H + 2 * d := by rw [htv, hbH]; linarith
  have hHbig : 2 * ((b * b : ℕ) : ℚ) ≤ H := by
    rw [hHv]
    have : ((b * b : ℕ) : ℚ) ≤ a := by exact_mod_cast (le_trans ha0 ha)
    have : (0 : ℚ) ≤ b := Nat.cast_nonneg b
    linarith
  have hv1 : 2 * ((KB.Xk b (k + 1) : ℤ) : ℚ) ≤ ((b : ℚ) + 1) * H := by rw [← ht]; nlinarith
  have hv2 : 2 * ((KB.Xk b (k + 1 - d) : ℤ) : ℚ) ≤ ((b : ℚ) + 1) * H := by
    rw [ht2]; have : (0 : ℚ) ≤ d := Nat.cast_nonneg d; nlinarith
  have A1 := S_approx hE hEbd hL hb a (k + 1) hHbig hv1
  have A2 := S_approx hE hEbd hL hb a (k + 1 - d) hHbig hv2
  rw [← ht] at A1
  rw [ht2] at A2
  have MB := main_bound hb (Hn := 2 * a + b + 1) (d := d) hU hW' hK hn3' (by omega) (by omega)
    (t := t) (by rw [← hHdef]; exact h1) (by rw [← hHdef]; exact h2)
  rw [← hHdef] at MB
  have e1 := le_abs_self ((KB.cb b : ℚ) * (S a b (k + 1) : ℚ) - Mq b (b - 3) H t)
  have e2 := le_abs_self ((KB.cb b : ℚ) * (S a b (k + 1 - d) : ℚ) - Mq b (b - 3) H (t - 2 * d))
  have key : (KB.cb b : ℚ) * ((S a b (k + 1) : ℚ) + (S a b (k + 1 - d) : ℚ)) ≤ 0 := by
    nlinarith
  have : ((S a b (k + 1) : ℚ) + (S a b (k + 1 - d) : ℚ)) ≤ 0 := by
    by_contra hc
    push Not at hc
    have := mul_pos hcb hc
    linarith
  exact_mod_cast this

end JinNebel.Mid
