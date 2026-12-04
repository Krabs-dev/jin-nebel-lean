import JinNebel.KernelRec
import JinNebel.CertCore

/-!
# §4, (B3): the bound (3) on the kernel `E_b`, checked by the kernel

For each residue class `ρ mod ℓ`, `E(ρ + mℓ) = Σ_{k≤p} C(m,k) δ_k` (`E_class`), so
`L·(c_b E - X^p)` (with `X = 2k + B - 2`, `L = (2ℓ)^p p!`, `c_b = 2^p b! p!`) is an integer
polynomial `Γ` in `X` of degree `< p`; the checker computes `Γ` for every class and compares
its coefficients with given bounds `Ebd`. The values `E(n)`, `n < (b-2)ℓ`, are obtained from
the packed product `∏_{i≤b} Σ_t q^{it}` (partitions into parts `≤ b`).
-/

namespace JinNebel.KB

open Finset Polynomial

/-! ### The program -/

/-- Packed `Σ_{t<n} q^{i t}`. -/
def pgeom (W i n : ℕ) : ℕ := (2 ^ (W * (i * n)) - 1) / (2 ^ (W * i) - 1)

/-- Packed `∏_{i=1}^{b} Σ_{t ≤ K/i} q^{i t}`. -/
def pfull (W K : ℕ) : ℕ → ℕ
  | 0 => 1
  | b + 1 => pfull W K b * pgeom W (b + 1) (K / (b + 1) + 1)

/-- The first `K` slots of a packed number (fuel `f`, `K ≤ 2^f`). -/
def slots (W : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, n, _ => [n % 2 ^ W]
  | f + 1, n, K => if K ≤ 1 then (if K = 1 then [n % 2 ^ W] else [])
      else slots W f (n % 2 ^ (W * (K / 2))) (K / 2) ++ slots W f (n / 2 ^ (W * (K / 2))) (K - K / 2)

/-- Second differences. -/
def eAux : ℤ → ℤ → List ℕ → List ℤ
  | _, _, [] => []
  | p1, p2, x :: xs => ((x : ℤ) - 2 * p1 + p2) :: eAux x p1 xs

/-- Rows of length `ℓ`. -/
def rowsOf (ℓ : ℕ) : ℕ → List ℤ → List (List ℤ)
  | 0, _ => []
  | r + 1, l => l.take ℓ :: rowsOf ℓ r (l.drop ℓ)

/-- Columns. -/
def transp (ℓ : ℕ) : List (List ℤ) → List (List ℤ)
  | [] => List.replicate ℓ []
  | r :: rs => List.zipWith (· :: ·) r (transp ℓ rs)

def pAdd : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x + y) :: pAdd xs ys

def pScale (c : ℤ) (l : List ℤ) : List ℤ := l.map (c * ·)

/-- `(X + a) · l`. -/
def pMulLin (a : ℤ) (l : List ℤ) : List ℤ := pAdd (0 :: l) (pScale a l)

/-- `Δ^k u(0)` from the values `u(0), …, u(k)`. -/
def newton (col : List ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ range (k + 1), (-1 : ℤ) ^ (k - i) * (k.choose i : ℤ) * col.getD i 0

/-- Coefficient of the `k`-th Newton basis polynomial. -/
def coefK (c ℓ p : ℕ) (col : List ℤ) (k : ℕ) : ℤ :=
  (c : ℤ) * newton col k * (2 * ℓ : ℤ) ^ (p - k) * ((p.factorial / k.factorial : ℕ) : ℤ)

def gammaGo (c ℓ X0 p : ℕ) (col : List ℤ) : ℕ → ℕ → List ℤ → List ℤ → List ℤ
  | 0, _, _, acc => acc
  | f + 1, k, basis, acc =>
    gammaGo c ℓ X0 p col f (k + 1) (pMulLin (-((X0 : ℤ) + 2 * ℓ * k)) basis)
      (pAdd acc (pScale (coefK c ℓ p col k) basis))

/-- `Γ = L (c_b E - X^p)` as a polynomial in `X`, for the class starting at `X0`. -/
def gamma (c ℓ X0 p : ℕ) (col : List ℤ) : List ℤ :=
  pAdd (gammaGo c ℓ X0 p col (p + 1) 0 [1] []) (List.replicate p 0 ++ [-(((2 * ℓ) ^ p * p.factorial : ℕ) : ℤ)])

def colOK (c ℓ B p : ℕ) (Ebd : List ℤ) (ρ : ℕ) (col : List ℤ) : Bool :=
  let G := gamma c ℓ (2 * ρ + B - 2) p col
  decide (G.length ≤ p + 1) && decide (G.getD p 0 = 0) &&
    (List.range p).all fun j => decide (|G.getD j 0| ≤ Ebd.getD j 0)

def colsOK (c ℓ B p : ℕ) (Ebd : List ℤ) : ℕ → List (List ℤ) → Bool
  | _, [] => true
  | ρ, col :: cs => colOK c ℓ B p Ebd ρ col && colsOK c ℓ B p Ebd (ρ + 1) cs

/-- Polynomial evaluation of a coefficient list. -/
def evalL (x : ℤ) : List ℤ → ℤ
  | [] => 0
  | a :: l => a + x * evalL x l

/-- The negative indices: `L X^p ≤ Σ Ebd_j X^j` for `1 ≤ X ≤ B - 4`, and `Ebd_0 ≥ 0`. -/
def negOK (ℓ B p : ℕ) (Ebd : List ℤ) : Bool :=
  decide (0 ≤ Ebd.getD 0 0) && (List.range (B - 4)).all fun i =>
    decide ((((2 * ℓ) ^ p * p.factorial : ℕ) : ℤ) * ((i + 1 : ℕ) : ℤ) ^ p ≤
      ∑ j ∈ range p, Ebd.getD j 0 * ((i + 1 : ℕ) : ℤ) ^ j)

/-- The whole check for height `b`, period `ℓ`, slot width `W`. -/
def ebCheck (b ℓ W : ℕ) (Ebd : List ℤ) : Bool :=
  let p := b - 3
  let B := b * (b + 1) / 2
  let K := (b - 2) * ℓ
  let c := 2 ^ p * b.factorial * p.factorial
  decide (5 ≤ b) && decide (0 < ℓ) && decide (6 ∣ ℓ) &&
    (List.range b).all (fun i => decide (i + 1 ∣ ℓ)) && decide (1 ≤ W) && decide (K ≤ 2 ^ 20) &&
    decide (∏ i ∈ range b, (K / (i + 1) + 1) < 2 ^ W) && negOK ℓ B p Ebd &&
    colsOK c ℓ B p Ebd 0 (transp ℓ (rowsOf ℓ (b - 2) (eAux 0 0 (slots W 20 (pfull W K b) K))))

/-! ### Polynomial lists -/

theorem evalL_pAdd (x : ℤ) : ∀ l m : List ℤ, evalL x (pAdd l m) = evalL x l + evalL x m
  | [], m => by simp [pAdd, evalL]
  | a :: l, [] => by simp [pAdd, evalL]
  | a :: l, b :: m => by simp only [pAdd, evalL, evalL_pAdd x l m]; ring

theorem evalL_pScale (x c : ℤ) : ∀ l : List ℤ, evalL x (pScale c l) = c * evalL x l
  | [] => by simp [pScale, evalL]
  | a :: l => by
    have := evalL_pScale x c l
    simp only [pScale, List.map_cons, evalL] at this ⊢; rw [this]; ring

theorem evalL_pMulLin (x a : ℤ) (l : List ℤ) : evalL x (pMulLin a l) = (x + a) * evalL x l := by
  rw [pMulLin, evalL_pAdd, evalL_pScale, evalL]; ring

theorem evalL_mono_last (x a : ℤ) : ∀ p : ℕ, evalL x (List.replicate p 0 ++ [a]) = a * x ^ p
  | 0 => by simp [evalL]
  | p + 1 => by
    rw [List.replicate_succ, List.cons_append, evalL, evalL_mono_last x a p]; ring

theorem pAdd_length : ∀ l m : List ℤ, (pAdd l m).length = max l.length m.length
  | [], m => by simp [pAdd]
  | a :: l, [] => by simp [pAdd]
  | a :: l, b :: m => by simp [pAdd, pAdd_length l m, Nat.succ_max_succ]

theorem evalL_eq_sum (x : ℤ) : ∀ (l : List ℤ) (n : ℕ), l.length ≤ n →
    evalL x l = ∑ j ∈ range n, l.getD j 0 * x ^ j
  | [], n, _ => by simp [evalL]
  | a :: l, n + 1, h => by
    rw [evalL, evalL_eq_sum x l n (by simp at h; omega), sum_range_succ', mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
    rw [add_comm]; congr 1; exact sum_congr rfl fun j _ => by ring
  | a :: l, 0, h => by simp at h

/-! ### The Newton basis -/

theorem prod_sub_eq_choose (m : ℕ) : ∀ k : ℕ,
    ∏ i ∈ range k, ((m : ℤ) - i) = (k.factorial : ℤ) * (m.choose k : ℤ)
  | 0 => by simp
  | k + 1 => by
    rw [prod_range_succ, prod_sub_eq_choose m k, Nat.factorial_succ]
    rcases Nat.lt_or_ge m k with h | h
    · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]; simp
    · have := Nat.choose_succ_right_eq m k
      have e : ((m.choose (k + 1) : ℕ) : ℤ) * (k + 1) = (m.choose k : ℤ) * ((m : ℤ) - k) := by
        have := congrArg (fun n : ℕ => (n : ℤ)) this
        push_cast [Nat.cast_sub h] at this
        exact this
      push_cast
      linear_combination (k.factorial : ℤ) * e.symm

theorem gammaGo_eval (c ℓ X0 p : ℕ) (col : List ℤ) (x : ℤ) : ∀ (f k : ℕ) (basis acc : List ℤ),
    evalL x basis = ∏ i ∈ range k, (x - X0 - 2 * ℓ * i) →
    evalL x (gammaGo c ℓ X0 p col f k basis acc) = evalL x acc +
      ∑ j ∈ Ico k (k + f), coefK c ℓ p col j * ∏ i ∈ range j, (x - X0 - 2 * ℓ * i)
  | 0, k, basis, acc, _ => by simp [gammaGo]
  | f + 1, k, basis, acc, hb => by
    rw [gammaGo, gammaGo_eval c ℓ X0 p col x f (k + 1) _ _ (by
      rw [evalL_pMulLin, hb, prod_range_succ]; ring), evalL_pAdd, evalL_pScale, hb,
      ← sum_Ico_consecutive _ (show k ≤ k + 1 by omega) (show k + 1 ≤ k + (f + 1) by omega),
      Nat.Ico_succ_singleton, sum_singleton, show k + 1 + f = k + (f + 1) by ring]
    ring

/-- The polynomial `Γ` at `X = X0 + 2ℓm`. -/
theorem evalL_gamma (c ℓ X0 p : ℕ) (col : List ℤ) (m : ℕ) :
    evalL ((X0 : ℤ) + 2 * ℓ * m) (gamma c ℓ X0 p col) =
      (((2 * ℓ) ^ p * p.factorial : ℕ) : ℤ) *
        ((c : ℤ) * ∑ k ∈ range (p + 1), (m.choose k : ℤ) * newton col k) -
      (((2 * ℓ) ^ p * p.factorial : ℕ) : ℤ) * ((X0 : ℤ) + 2 * ℓ * m) ^ p := by
  set x : ℤ := (X0 : ℤ) + 2 * ℓ * m
  rw [gamma, evalL_pAdd, evalL_mono_last, gammaGo_eval c ℓ X0 p col x (p + 1) 0 [1] []
    (by simp [evalL]), Nat.Ico_zero_eq_range]
  simp only [evalL, zero_add, mul_sum]
  rw [show ∀ u v w : ℤ, u + -v * w = u - v * w from fun u v w => by ring]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ p := by simp at hk; omega
  have hprod : ∏ i ∈ range k, (x - X0 - 2 * ℓ * i) = (2 * ℓ : ℤ) ^ k * ∏ i ∈ range k, ((m : ℤ) - i) := by
    rw [show (2 * ℓ : ℤ) ^ k = ∏ _i ∈ range k, (2 * ℓ : ℤ) by simp, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by simp only [x]; ring
  rw [hprod, prod_sub_eq_choose, coefK]
  have hf : ((p.factorial / k.factorial : ℕ) : ℤ) * (k.factorial : ℤ) = p.factorial := by
    exact_mod_cast Nat.div_mul_cancel (Nat.factorial_dvd_factorial hk')
  have hp : (2 * ℓ : ℤ) ^ (p - k) * (2 * ℓ : ℤ) ^ k = (2 * ℓ : ℤ) ^ p := by
    rw [← pow_add, Nat.sub_add_cancel hk']
  generalize ((p.factorial / k.factorial : ℕ) : ℤ) = q at hf ⊢
  push_cast
  linear_combination ((c : ℤ) * newton col k * (m.choose k : ℤ)) *
    ((2 * ℓ : ℤ) ^ (p - k) * (2 * ℓ : ℤ) ^ k * hf + (p.factorial : ℤ) * hp)

theorem colOK_sound {c ℓ B p : ℕ} {Ebd : List ℤ} {ρ : ℕ} {col : List ℤ}
    (h : colOK c ℓ B p Ebd ρ col = true) (m : ℕ) :
    (((2 * ℓ) ^ p * p.factorial : ℕ) : ℤ) *
      |(c : ℤ) * ∑ k ∈ range (p + 1), (m.choose k : ℤ) * newton col k -
        (((2 * ρ + B - 2 : ℕ) : ℤ) + 2 * ℓ * m) ^ p| ≤
      ∑ j ∈ range p, Ebd.getD j 0 * (((2 * ρ + B - 2 : ℕ) : ℤ) + 2 * ℓ * m) ^ j := by
  simp only [colOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hlen, hp⟩, hj⟩ := h
  set x : ℤ := ((2 * ρ + B - 2 : ℕ) : ℤ) + 2 * ℓ * m with hx
  have hx0 : 0 ≤ x := by positivity
  have e := evalL_gamma c ℓ (2 * ρ + B - 2) p col m
  rw [← hx, evalL_eq_sum x _ (p + 1) hlen, sum_range_succ, hp, zero_mul, add_zero] at e
  rw [← abs_of_nonneg (show (0 : ℤ) ≤ (((2 * ℓ) ^ p * p.factorial : ℕ) : ℤ) by positivity), ← abs_mul,
    mul_sub, ← e]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj' => ?_)
  rw [abs_mul, abs_of_nonneg (pow_nonneg hx0 j)]
  exact mul_le_mul_of_nonneg_right (hj j (by simpa using hj')) (pow_nonneg hx0 j)

/-! ### Packed partitions -/

/-- `Σ_{t<n} q^{i t}` with natural coefficients. -/
noncomputable def Sgn (i n : ℕ) : ℕ[X] := ∑ t ∈ range n, X ^ (i * t)

/-- `∏_{i=1}^{b} Σ_{t ≤ K/i} q^{i t}`. -/
noncomputable def Qp (b K : ℕ) : ℕ[X] := ∏ i ∈ range b, Sgn (i + 1) (K / (i + 1) + 1)

theorem pgeom_eq {W i : ℕ} (hW : 1 ≤ W) (hi : 1 ≤ i) (n : ℕ) :
    pgeom W i n = (Sgn i n).eval (2 ^ W) := by
  have h2 : 2 ≤ 2 ^ (W * i) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (W * i) := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_iff_ne_zero.mpr
        (Nat.mul_ne_zero (by omega) (by omega)))
  rw [Sgn, eval_finsetSum]
  simp only [eval_pow, eval_X, ← pow_mul]
  rw [show (fun t => 2 ^ (W * (i * t))) = fun t => (2 ^ (W * i)) ^ t from
    funext fun t => by rw [← pow_mul, mul_assoc], Nat.geomSum_eq h2, ← pow_mul, mul_assoc, pgeom]

theorem pfull_eq {W : ℕ} (hW : 1 ≤ W) (K : ℕ) : ∀ b, pfull W K b = (Qp b K).eval (2 ^ W)
  | 0 => by simp [pfull, Qp]
  | b + 1 => by
    rw [pfull, pfull_eq hW K b, pgeom_eq hW (by omega), Qp, Qp, prod_range_succ, eval_mul]

theorem Qp_eval_one (b K : ℕ) : (Qp b K).eval 1 = ∏ i ∈ range b, (K / (i + 1) + 1) := by
  simp [Qp, Sgn, eval_prod, eval_finsetSum]

/-- Slot extraction. -/
theorem slot_eq {W : ℕ} {P : ℕ[X]} (hc : ∀ i, P.coeff i < 2 ^ W) (i : ℕ) :
    P.eval (2 ^ W) / 2 ^ (W * i) % 2 ^ W = P.coeff i := by
  have hB : 0 < 2 ^ W := by positivity
  rw [eval_eq_V _ P (K := i + (P.natDegree + 1 + 1)) (by omega), V_add, pow_mul,
    Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (V_lt fun j _ => hc j), zero_add,
    V_mod hB (c := fun j => P.coeff (i + j)) (hc _), add_zero]

theorem slots_spec (W : ℕ) : ∀ (f n K : ℕ), 1 ≤ K → K ≤ 2 ^ f →
    (slots W f n K).length = K ∧ ∀ i < K, (slots W f n K).getD i 0 = n / 2 ^ (W * i) % 2 ^ W
  | 0, n, K, hK1, hK => by
    obtain rfl : K = 1 := by simp at hK; omega
    refine ⟨by simp [slots], fun i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    simp [slots]
  | f + 1, n, K, hK1, hK => by
    by_cases h1 : K ≤ 1
    · obtain rfl : K = 1 := by omega
      rw [slots, ite_eq_left h1]
      refine ⟨by simp, fun i hi => ?_⟩
      obtain rfl : i = 0 := by omega
      simp
    · rw [slots, ite_eq_right h1]
      have hh : K / 2 ≤ 2 ^ f := by rw [pow_succ] at hK; omega
      have hh' : K - K / 2 ≤ 2 ^ f := by rw [pow_succ] at hK; omega
      obtain ⟨l1, g1⟩ := slots_spec W f (n % 2 ^ (W * (K / 2))) (K / 2) (by omega) hh
      obtain ⟨l2, g2⟩ := slots_spec W f (n / 2 ^ (W * (K / 2))) (K - K / 2) (by omega) hh'
      refine ⟨by simp [l1, l2]; omega, fun i hi => ?_⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_append]
      by_cases hi' : i < K / 2
      · rw [ite_eq_left (by rw [l1]; exact hi'), ← List.getD_eq_getElem?_getD, g1 i hi']
        obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt hi'
        rw [hr, show W * (i + r + 1) = W * i + W * (r + 1) by ring, pow_add,
          Nat.mod_mul_right_div_self,
          Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by nlinarith : W ≤ W * (r + 1)))]
      · rw [ite_eq_right (by rw [l1]; exact hi'), ← List.getD_eq_getElem?_getD, l1,
          g2 (i - K / 2) (by omega), Nat.div_div_eq_div_mul, ← pow_add, ← mul_add,
          show K / 2 + (i - K / 2) = i by omega]

/-! ### From the packed product to `E` -/

theorem map_Sgn (i n : ℕ) : (Sgn i n).map (Nat.castRingHom ℤ) = Sg i n := by
  simp [Sgn, Sg, Polynomial.map_sum]

/-- `∏_{i=1}^b` truncated geometric series, over `ℤ`. -/
noncomputable def Qz (b K : ℕ) : ℤ[X] := ∏ i ∈ range b, Sg (i + 1) (K / (i + 1) + 1)

theorem map_Qp (b K : ℕ) : (Qp b K).map (Nat.castRingHom ℤ) = Qz b K := by
  simp [Qp, Qz, Polynomial.map_prod, map_Sgn]

theorem geomS_split (i N : ℕ) :
    geomS i = (Sg (i + 1) N : PowerSeries ℤ) + PowerSeries.X ^ ((i + 1) * N) * geomS i := by
  have h1 := one_sub_X_pow_mul_geomS i
  have h2 := @coe_Sg_mul (i + 1) N
  simp only [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X] at h2
  have hne : (1 - PowerSeries.X ^ (i + 1) : PowerSeries ℤ) ≠ 0 := by
    intro h
    have := congrArg (PowerSeries.constantCoeff) h
    simp at this
  refine mul_left_cancel₀ hne ?_
  linear_combination h1 - h2 - PowerSeries.X ^ ((i + 1) * N) * h1

theorem prod_geomS_split (K : ℕ) : ∀ b, ∃ R : PowerSeries ℤ,
    ∏ i ∈ range b, geomS i = (Qz b K : PowerSeries ℤ) + PowerSeries.X ^ K * R
  | 0 => ⟨0, by simp [Qz]⟩
  | b + 1 => by
    obtain ⟨R, hR⟩ := prod_geomS_split K b
    have hs := geomS_split b (K / (b + 1) + 1)
    set N := (b + 1) * (K / (b + 1) + 1)
    have hN : K ≤ N := by
      have := Nat.lt_mul_div_succ K (show 0 < b + 1 by omega)
      simp only [N]; omega
    have hX : (PowerSeries.X : PowerSeries ℤ) ^ N = PowerSeries.X ^ K * PowerSeries.X ^ (N - K) := by
      rw [← pow_add, Nat.add_sub_cancel' hN]
    refine ⟨R * (Sg (b + 1) (K / (b + 1) + 1) : PowerSeries ℤ) +
      (Qz b K : PowerSeries ℤ) * PowerSeries.X ^ (N - K) * geomS b +
      R * PowerSeries.X ^ N * geomS b, ?_⟩
    rw [prod_range_succ, hR, show Qz (b + 1) K = Qz b K * Sg (b + 1) (K / (b + 1) + 1) by
      simp [Qz, prod_range_succ], Polynomial.coe_mul]
    conv_lhs => rw [hs]
    rw [hX]
    ring

theorem coeff_prod_geomS {K n : ℕ} (hn : n < K) (b : ℕ) :
    PowerSeries.coeff n (∏ i ∈ range b, geomS i) = ((Qp b K).coeff n : ℤ) := by
  obtain ⟨R, hR⟩ := prod_geomS_split K b
  rw [hR, map_add, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega), add_zero,
    Polynomial.coeff_coe, ← map_Qp, Polynomial.coeff_map]
  simp

/-- `E` through the coefficients `F` of `∏ geomS`. -/
theorem E_eq (b n : ℕ) : E b n = PowerSeries.coeff n (∏ i ∈ range b, geomS i) -
    2 * (if 1 ≤ n then PowerSeries.coeff (n - 1) (∏ i ∈ range b, geomS i) else 0) +
    (if 2 ≤ n then PowerSeries.coeff (n - 2) (∏ i ∈ range b, geomS i) else 0) := by
  set F := ∏ i ∈ range b, geomS i
  have : Kser b = F - PowerSeries.C 2 * (PowerSeries.X ^ 1 * F) + PowerSeries.X ^ 2 * F := by
    rw [Kser]; simp only [map_ofNat]; ring
  rw [E, this, map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_X_pow_mul']

/-! ### List plumbing -/

theorem eAux_length : ∀ (l : List ℕ) (p1 p2 : ℤ), (eAux p1 p2 l).length = l.length
  | [], _, _ => rfl
  | x :: xs, p1, p2 => by simp [eAux, eAux_length xs]

theorem eAux_spec : ∀ (l : List ℕ) (p1 p2 : ℤ) (n : ℕ), n < l.length →
    (eAux p1 p2 l).getD n 0 = (l.getD n 0 : ℤ) - 2 * (if n = 0 then p1 else (l.getD (n - 1) 0 : ℤ)) +
      (if n = 0 then p2 else if n = 1 then p1 else (l.getD (n - 2) 0 : ℤ))
  | [], _, _, n, h => by simp at h
  | x :: xs, p1, p2, 0, _ => by simp [eAux]
  | x :: xs, p1, p2, n + 1, h => by
    rw [eAux, List.getD_cons_succ, eAux_spec xs x p1 n (by simpa using h)]
    rcases n with _ | _ | n <;> simp

theorem rowsOf_spec (ℓ : ℕ) : ∀ (r : ℕ) (l : List ℤ), (rowsOf ℓ r l).length = r ∧
    ∀ j < r, (rowsOf ℓ r l).getD j [] = (l.drop (j * ℓ)).take ℓ
  | 0, l => by simp [rowsOf]
  | r + 1, l => by
    obtain ⟨h1, h2⟩ := rowsOf_spec ℓ r (l.drop ℓ)
    refine ⟨by simp [rowsOf, h1], fun j hj => ?_⟩
    rcases j with _ | j
    · simp [rowsOf]
    · rw [rowsOf, List.getD_cons_succ, h2 j (by omega), List.drop_drop]
      congr 2; ring

theorem transp_spec (ℓ : ℕ) : ∀ rows : List (List ℤ), (∀ r ∈ rows, r.length = ℓ) →
    (transp ℓ rows).length = ℓ ∧ ∀ ρ < ℓ, (transp ℓ rows).getD ρ [] = rows.map fun r => r.getD ρ 0
  | [], _ => ⟨by simp [transp], fun ρ hρ => by simp [transp, List.getD_eq_getElem?_getD, hρ]⟩
  | r :: rs, h => by
    obtain ⟨h1, h2⟩ := transp_spec ℓ rs fun x hx => h x (by simp [hx])
    have hr : r.length = ℓ := h r (by simp)
    refine ⟨by simp [transp, h1, hr], fun ρ hρ => ?_⟩
    rw [transp, List.map_cons, ← h2 ρ hρ]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_zipWith]
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
    simp

theorem colsOK_spec {c ℓ B p : ℕ} {Ebd : List ℤ} : ∀ (cols : List (List ℤ)) (ρ0 : ℕ),
    colsOK c ℓ B p Ebd ρ0 cols = true →
    ∀ i < cols.length, colOK c ℓ B p Ebd (ρ0 + i) (cols.getD i []) = true
  | [], _, _, i, hi => by simp at hi
  | col :: cs, ρ0, h, i, hi => by
    simp only [colsOK, Bool.and_eq_true] at h
    rcases i with _ | i
    · simpa using h.1
    · have := colsOK_spec cs (ρ0 + 1) h.2 i (by simpa using hi)
      simpa [show ρ0 + 1 + i = ρ0 + (i + 1) by ring] using this

/-! ### Soundness: the bound (3) -/

/-- `X = 2k + B - 2`. -/
def Xk (b : ℕ) (k : ℤ) : ℤ := 2 * k + (b * (b + 1) / 2 : ℕ) - 2

/-- `L = (2ℓ)^p p!`. -/
def LL (b ℓ : ℕ) : ℕ := (2 * ℓ) ^ (b - 3) * (b - 3).factorial

/-- `c_b = 2^p b! p!`. -/
def cb (b : ℕ) : ℕ := 2 ^ (b - 3) * b.factorial * (b - 3).factorial

/-- **(3)**: `L |c_b E(k) - X_+^p| ≤ Σ_{j<p} Ebd_j X_+^j` for every integer `k`. -/
theorem E_bound {b ℓ W : ℕ} {Ebd : List ℤ} (h : ebCheck b ℓ W Ebd = true) (k : ℤ) :
    (LL b ℓ : ℤ) * |(cb b : ℤ) * Ez b k - (max (Xk b k) 0) ^ (b - 3)| ≤
      ∑ j ∈ range (b - 3), Ebd.getD j 0 * (max (Xk b k) 0) ^ j := by
  simp only [ebCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hb5, hl⟩, h6⟩, hd⟩, hW⟩, hK⟩, hQ⟩, hneg⟩, hcols⟩ := h
  have hP : Period b ℓ := ⟨by omega, hl, h6, hd⟩
  set p := b - 3 with hp
  set B := b * (b + 1) / 2 with hBdef
  have hB : 15 ≤ B := by
    rw [hBdef]; exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by nlinarith)
  by_cases hk : k < 0
  · -- negative indices: `E = 0`
    rw [Ez, ite_eq_left hk, mul_zero, zero_sub, abs_neg]
    simp only [negOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hneg
    by_cases hX : Xk b k ≤ 0
    · rw [max_eq_right hX, zero_pow (by omega), abs_zero, mul_zero]
      rw [Finset.sum_eq_single 0 (fun j _ hj => by rw [zero_pow hj, mul_zero])
        (fun h => absurd (mem_range.mpr (by omega)) h), pow_zero, mul_one]
      exact hneg.1
    · rw [max_eq_left (by omega), abs_of_nonneg (pow_nonneg (by omega) _)]
      obtain ⟨i, hi⟩ : ∃ i : ℕ, Xk b k = ((i + 1 : ℕ) : ℤ) := ⟨(Xk b k - 1).toNat, by omega⟩
      have hiB : i < B - 4 := by simp only [Xk] at hi; omega
      rw [hi]
      exact hneg.2 i hiB
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n := ⟨k.toNat, by omega⟩
    set K := (b - 2) * ℓ with hKdef
    have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    -- the packed partitions
    have hcoef : ∀ i, (Qp b K).coeff i < 2 ^ W := fun i =>
      (coeff_le_eval_one _ i).trans_lt (by rw [Qp_eval_one]; exact hQ)
    obtain ⟨hsl, hsg⟩ := slots_spec W 20 (pfull W K b) K hK1 hK
    set Pl := slots W 20 (pfull W K b) K
    have hPl : ∀ j < K, (Pl.getD j 0 : ℤ) = PowerSeries.coeff j (∏ i ∈ range b, geomS i) := fun j hj => by
      rw [hsg j hj, pfull_eq (by omega), slot_eq hcoef, coeff_prod_geomS hj]
    set El := eAux 0 0 Pl
    have hElen : El.length = K := by rw [eAux_length, hsl]
    have hEl : ∀ j < K, El.getD j 0 = E b j := fun j hj => by
      rw [eAux_spec Pl 0 0 j (by rw [hsl]; exact hj), E_eq, hPl j hj]
      rcases j with _ | _ | j
      · simp
      · rw [ite_eq_right (show 0 + 1 ≠ 0 by omega), ite_eq_right (show 0 + 1 ≠ 0 by omega),
          ite_eq_left (show 0 + 1 = 1 by rfl), ite_eq_left (show 1 ≤ 0 + 1 by omega),
          ite_eq_right (show ¬ 2 ≤ 0 + 1 by omega), show 0 + 1 - 1 = 0 by rfl, hPl 0 (by omega)]
      · rw [ite_eq_right (show j + 1 + 1 ≠ 0 by omega), ite_eq_right (show j + 1 + 1 ≠ 0 by omega),
          ite_eq_right (show j + 1 + 1 ≠ 1 by omega), ite_eq_left (show 1 ≤ j + 1 + 1 by omega),
          ite_eq_left (show 2 ≤ j + 1 + 1 by omega), show j + 1 + 1 - 1 = j + 1 by rfl,
          show j + 1 + 1 - 2 = j by omega, hPl (j + 1) (by omega), hPl j (by omega)]
    -- rows and columns
    obtain ⟨hrl, hrg⟩ := rowsOf_spec ℓ (b - 2) El
    set rows := rowsOf ℓ (b - 2) El
    have hrow : ∀ r ∈ rows, r.length = ℓ := by
      intro r hr
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
      rw [← List.getD_eq_getElem _ ([] : List ℤ), hrg j (by omega)]
      simp only [List.length_take, List.length_drop, hElen]
      have : (j + 1) * ℓ ≤ K := Nat.mul_le_mul_right _ (by omega)
      rw [add_mul, one_mul] at this
      omega
    obtain ⟨hcl, hcg⟩ := transp_spec ℓ rows hrow
    set ρ := n % ℓ
    set m := n / ℓ
    have hρ : ρ < ℓ := Nat.mod_lt _ hl
    have hn : n = ρ + m * ℓ := by rw [mul_comm]; exact (Nat.mod_add_div n ℓ).symm
    have hok := colsOK_spec _ 0 hcols ρ (by rw [hcl]; exact hρ)
    rw [zero_add, hcg ρ hρ] at hok
    set col := rows.map fun r => r.getD ρ 0
    have hcol : ∀ i < b - 2, col.getD i 0 = E b (ρ + i * ℓ) := fun i hi => by
      have hi' : i < rows.length := by rw [hrl]; exact hi
      simp only [col, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi']
      simp only [Option.map_some, Option.getD_some]
      rw [← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem _ ([] : List ℤ) hi', hrg i hi,
        List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hρ, List.getElem?_drop,
        ← List.getD_eq_getElem?_getD]
      have : i * ℓ + ρ < K := by
        have : (i + 1) * ℓ ≤ K := Nat.mul_le_mul_right _ (by omega)
        rw [add_mul, one_mul] at this; omega
      rw [hEl _ this, add_comm]
    have hnewton : ∀ k < b - 2, newton col k =
        (fwdDiff 1)^[k] (fun j => E b (ρ + j * ℓ)) 0 := fun k hk => by
      rw [fwdDiff_iter_eq_sum_shift, newton]
      refine sum_congr rfl fun i hi => ?_
      simp only [mem_range] at hi
      rw [hcol i (by omega), zsmul_eq_mul, zero_add, smul_eq_mul, mul_one]
      push_cast; ring
    have hb := colOK_sound hok m
    have hX : Xk b (n : ℤ) = ((2 * ρ + B - 2 : ℕ) : ℤ) + 2 * ℓ * m := by
      rw [Xk, hn, ← hBdef, Nat.cast_sub (show 2 ≤ 2 * ρ + B by omega)]; push_cast; ring
    have hE : Ez b (n : ℤ) = ∑ k ∈ range (p + 1), (m.choose k : ℤ) * newton col k := by
      rw [Ez, ite_eq_right (by omega), Int.toNat_natCast, hn, E_class hP ρ m,
        show b - 2 = p + 1 by omega]
      exact sum_congr rfl fun k hk => by rw [hnewton k (by simp at hk; omega)]
    rw [hX, max_eq_left (by positivity), hE]
    exact hb

end JinNebel.KB
