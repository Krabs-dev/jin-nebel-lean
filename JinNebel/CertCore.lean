import JinNebel.Product

/-!
# §6, core: a verified checker for the finite certificate (kernel-checkable)

Polynomials with natural coefficients are **packed** into one natural number by Kronecker
substitution, `p ↦ p.eval (2^W)`: every coefficient occupies a slot of `W` bits. The second
Pascal rule then costs one shift and one addition of big naturals, and the monotonicity of the
coefficients of `P = (1 + q^d) (1 + q)^σ G(a,b)` on a window is tested on all slots at once by
a subtraction and a bitwise `and` (`winOK`). These are exactly the operations on `Nat` literals
that the Lean kernel performs with GMP, so the certificate is checked by `decide +kernel`
(`CertRun.lean`), without `native_decide`.

Soundness (`winOK_sound`, `chk_sound`, `run_sound`) is proved here.
-/

namespace JinNebel

open Polynomial Finset

/-! ### Base-`B` values of digit sequences -/

/-- `V B c m = ∑_{j<m} c j * B^j`. -/
def V (B : ℕ) (c : ℕ → ℕ) (m : ℕ) : ℕ := ∑ j ∈ range m, c j * B ^ j

theorem V_succ' (B : ℕ) (c : ℕ → ℕ) (m : ℕ) :
    V B c (m + 1) = c 0 + B * V B (fun j => c (j + 1)) m := by
  unfold V
  rw [sum_range_succ', mul_sum, add_comm]
  congr 1
  · simp
  · exact sum_congr rfl fun j _ => by rw [pow_succ]; ring

theorem V_add (B : ℕ) (c : ℕ → ℕ) (m k : ℕ) :
    V B c (m + k) = V B c m + B ^ m * V B (fun j => c (m + j)) k := by
  unfold V
  rw [sum_range_add, mul_sum]
  congr 1
  exact sum_congr rfl fun j _ => by rw [pow_add]; ring

theorem V_one (B : ℕ) (c : ℕ → ℕ) : V B c 1 = c 0 := by simp [V]

theorem V_lt {B : ℕ} {c : ℕ → ℕ} : ∀ {m : ℕ}, (∀ j < m, c j < B) → V B c m < B ^ m
  | 0, _ => by simp [V]
  | m + 1, h => by
    rw [V_add B c m 1, V_one, pow_succ]
    have h1 : V B c m < B ^ m := V_lt fun j hj => h j (by omega)
    have h2 : c (m + 0) + 1 ≤ B := h m (by omega)
    calc V B c m + B ^ m * c (m + 0) < B ^ m + B ^ m * c (m + 0) := by omega
      _ = B ^ m * (c (m + 0) + 1) := by ring
      _ ≤ B ^ m * B := Nat.mul_le_mul_left _ h2

theorem V_add_fun (B : ℕ) (c c' : ℕ → ℕ) (m : ℕ) :
    V B (fun j => c j + c' j) m = V B c m + V B c' m := by
  unfold V; rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring

theorem V_div {B : ℕ} (hB : 0 < B) {c : ℕ → ℕ} (h0 : c 0 < B) (m : ℕ) :
    V B c (m + 1) / B = V B (fun j => c (j + 1)) m := by
  rw [V_succ', Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt h0, zero_add]

theorem V_mod {B : ℕ} (_hB : 0 < B) {c : ℕ → ℕ} (h0 : c 0 < B) (m : ℕ) :
    V B c (m + 1) % B = c 0 := by
  rw [V_succ', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]

theorem V_inj {B : ℕ} (hB : 0 < B) : ∀ {m : ℕ} {c c' : ℕ → ℕ}, (∀ j < m, c j < B) →
    (∀ j < m, c' j < B) → V B c m = V B c' m → ∀ j < m, c j = c' j
  | 0, _, _, _, _, _, j, hj => absurd hj (by omega)
  | m + 1, c, c', h, h', e, j, hj => by
    have e0 : V B c (m + 1) % B = V B c' (m + 1) % B := by rw [e]
    have e1 : V B c (m + 1) / B = V B c' (m + 1) / B := by rw [e]
    rw [V_mod hB (h 0 (by omega)), V_mod hB (h' 0 (by omega))] at e0
    rw [V_div hB (h 0 (by omega)), V_div hB (h' 0 (by omega))] at e1
    cases j with
    | zero => exact e0
    | succ j =>
      exact V_inj hB (c := fun j => c (j + 1)) (c' := fun j => c' (j + 1))
        (fun i hi => h _ (by omega)) (fun i hi => h' _ (by omega)) e1 j (by omega)

theorem land_split {W x y X Y : ℕ} (hx : x < 2 ^ W) (hy : y < 2 ^ W) :
    (2 ^ W * X + x) &&& (2 ^ W * Y + y) = 2 ^ W * (X &&& Y) + (x &&& y) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ hx, Nat.testBit_two_pow_mul_add _ hy,
    Nat.testBit_two_pow_mul_add _ (Nat.and_lt_two_pow _ hy), Nat.testBit_and, Nat.testBit_and]
  split_ifs <;> rfl

theorem V_land {W h : ℕ} (hh : h < 2 ^ W) : ∀ {m : ℕ} {c : ℕ → ℕ}, (∀ j < m, c j < 2 ^ W) →
    V (2 ^ W) c m &&& V (2 ^ W) (fun _ => h) m = V (2 ^ W) (fun j => c j &&& h) m
  | 0, _, _ => by simp [V]
  | m + 1, c, hc => by
    rw [V_succ', V_succ', V_succ', add_comm (c 0), add_comm h, add_comm (c 0 &&& h),
      land_split (hc 0 (by omega)) hh, V_land hh fun j hj => hc _ (by omega)]

/-- The packed constant `∑_{j<L} 2^(W-1) 2^(W j)`, in closed form. -/
def mh (W L : ℕ) : ℕ := (2 ^ (W * L) - 1) / (2 ^ W - 1) * 2 ^ (W - 1)

theorem mh_eq {W : ℕ} (hW : 1 ≤ W) (L : ℕ) : mh W L = V (2 ^ W) (fun _ => 2 ^ (W - 1)) L := by
  have h2 : 2 ≤ 2 ^ W := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
  unfold mh V
  rw [← mul_sum, Nat.geomSum_eq h2, pow_mul, mul_comm]

/-! ### The window test -/

/-- Packed window test: with `n = P(2^W)`, checks `P_{s+j} ≤ P_{s+j+1}` for `j < L`. -/
def winOK (W s L n : ℕ) : Bool :=
  let x := (n >>> (W * s)) % 2 ^ (W * (L + 1))
  let M := mh W L
  ((x >>> W) + M - x % 2 ^ (W * L)) &&& M == M

theorem eval_eq_V (B : ℕ) (P : ℕ[X]) {K : ℕ} (hK : P.natDegree < K) :
    P.eval B = V B P.coeff K := by
  rw [eval_eq_sum_range' hK]; rfl

theorem winOK_sound {W s L : ℕ} {P : ℕ[X]} (hW : 1 ≤ W) (hc : ∀ i, P.coeff i < 2 ^ (W - 1))
    (h : winOK W s L (P.eval (2 ^ W)) = true) : ∀ j < L, P.coeff (s + j) ≤ P.coeff (s + j + 1) := by
  set B := 2 ^ W with hBdef
  set hf := 2 ^ (W - 1) with hfdef
  have hB2 : B = 2 * hf := by
    rw [hBdef, hfdef, ← pow_succ']; congr 1; omega
  have hBpos : 0 < B := by positivity
  have hcB : ∀ i, P.coeff i < B := fun i => by have := hc i; omega
  -- the window `x`
  set c' : ℕ → ℕ := fun j => P.coeff (s + j) with hc'
  have hx : (P.eval B >>> (W * s)) % 2 ^ (W * (L + 1)) = V B c' (L + 1) := by
    rw [eval_eq_V B P (K := s + ((L + 1) + (P.natDegree + 1))) (by omega), V_add, V_add,
      Nat.shiftRight_eq_div_pow, pow_mul, ← hBdef, pow_mul, ← hBdef,
      Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (V_lt fun j _ => hcB j), zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (V_lt fun j _ => hcB _)]
  have hy : V B c' (L + 1) >>> W = V B (fun j => c' (j + 1)) L := by
    rw [Nat.shiftRight_eq_div_pow, ← hBdef, V_div hBpos (c := c') (hcB (s + 0))]
  have hz : V B c' (L + 1) % 2 ^ (W * L) = V B c' L := by
    rw [pow_mul, ← hBdef, V_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (V_lt fun j _ => hcB _)]
  -- the differences, shifted by `hf`
  set e : ℕ → ℕ := fun j => c' (j + 1) + hf - c' j with he
  have heB : ∀ j, e j < B := fun j => by
    have := hc (s + (j + 1)); simp only [he, hc']; omega
  have hsum : V B e L + V B c' L = V B (fun j => c' (j + 1)) L + V B (fun _ => hf) L := by
    rw [← V_add_fun, ← V_add_fun]
    congr 1; funext j
    have := hc (s + j); simp only [he, hc']; omega
  have hsub : V B (fun j => c' (j + 1)) L + mh W L - V B c' L = V B e L := by
    rw [mh_eq hW, ← hfdef, ← hBdef, ← hsum]; omega
  simp only [winOK, hx, hy, hz, hsub, beq_iff_eq] at h
  rw [mh_eq hW, ← hfdef, ← hBdef, V_land (by omega) fun j _ => heB j] at h
  intro j hj
  have hj' := V_inj hBpos (fun i _ => Nat.lt_of_le_of_lt (Nat.and_le_right) (by omega))
    (fun i _ => by omega) h j hj
  have hbit : (e j).testBit (W - 1) = true := by
    have := congrArg (fun n => Nat.testBit n (W - 1)) hj'
    simp only [Nat.testBit_and, hfdef, Nat.testBit_two_pow_self, Bool.and_true] at this
    exact this
  have hge := Nat.ge_two_pow_of_testBit hbit
  have := hc (s + j)
  simp only [he, hc'] at hge this
  rw [show s + j + 1 = s + (j + 1) by ring]
  omega

/-! ### The polynomial `P_{a,b,d}` and the target -/

/-- The polynomial of property (1) is unimodal. -/
def Target (a b d : ℕ) : Prop :=
  Unimodal ((1 + X ^ d) * (1 + X) ^ sigma a b d * gauss (a + b) b)

/-- Monotonicity of `(1+q^d) Q_{a,b,d}` on the band `D < 2k ≤ D + d` gives the target. -/
theorem target_of_steps {a b d : ℕ}
    (h : ∀ k : ℕ, (sigma a b d + a * b) / 2 + 1 ≤ k → k ≤ (sigma a b d + a * b + d) / 2 →
      ((1 + X ^ d) * Qab a b d).coeff (k - 1) ≤ ((1 + X ^ d) * Qab a b d).coeff k) :
    Target a b d := by
  set D := sigma a b d + a * b with hD
  have hQ : CU D (Qab a b d) := Qab_CU a b d
  have hP : Palin (d + D) ((1 + X ^ d) * Qab a b d) := (palin_one_add_X_pow d).mul hQ.palin
  have hM : MonoMid (d + D) ((1 + X ^ d) * Qab a b d) := by
    refine monoMid_of_dl fun k hk1 hk2 => ?_
    by_cases hk : 2 * k ≤ (D : ℤ)
    · have e : dl ((1 + X ^ d) * Qab a b d) k = dl (Qab a b d) k + dl (Qab a b d) (k - d) := by
        unfold dl; rw [cz_one_add_X_pow_mul, cz_one_add_X_pow_mul]; ring_nf
      rw [e]
      exact add_nonneg (hQ.monoMid.dl_nonneg hk) (hQ.monoMid.dl_nonneg (by omega))
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n := ⟨k.toNat, by omega⟩
      have := h n (by omega) (by push_cast at hk2; omega)
      unfold dl
      rw [show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega, cz_nat, cz_nat]
      omega
  have := unimodal_of_palin_monoMid hP hM
  rwa [Qab, ← mul_assoc] at this

/-- Computable `σ`. -/
def sig (a b d : ℕ) : ℕ := if (a * b) % 2 = 0 ∧ d % 2 = 0 then 1 else 0

theorem sig_eq (a b d : ℕ) : sig a b d = sigma a b d := by
  simp only [sig, sigma, Nat.even_iff]

/-- Packed `(1+q)^σ g`. -/
def packQ (W σ g : ℕ) : ℕ := if σ = 1 then g + (g <<< W) else g

/-- Packed `(1+q^d) Q`. -/
def packP (W d Q : ℕ) : ℕ := Q + (Q <<< (W * d))

theorem eval_P (W a b d : ℕ) :
    ((1 + X ^ d) * Qab a b d).eval (2 ^ W) =
      packP W d (packQ W (sig a b d) ((G a b).eval (2 ^ W))) := by
  have hs := sigma_le_one a b d
  rw [sig_eq, Qab]
  simp only [packP, packQ, Nat.shiftLeft_eq, eval_mul, eval_add, eval_one, eval_pow, eval_X]
  rcases Nat.lt_or_ge (sigma a b d) 1 with h | h
  · rw [show sigma a b d = 0 by omega, ite_eq_right (by omega), pow_zero, ← pow_mul]; ring
  · rw [show sigma a b d = 1 by omega, ite_eq_left rfl, pow_one, ← pow_mul]; ring

theorem coeff_le_eval_one (p : ℕ[X]) (i : ℕ) : p.coeff i ≤ p.eval 1 := by
  rcases Nat.lt_or_ge p.natDegree i with h | h
  · rw [coeff_eq_zero_of_natDegree_lt h]; exact Nat.zero_le _
  · rw [eval_eq_sum_range]
    have := Finset.single_le_sum (f := fun j => p.coeff j * 1 ^ j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
    simpa using this

theorem gauss_eval_one : ∀ m k : ℕ, (gauss m k).eval 1 = m.choose k
  | m, 0 => by rw [gauss_zero_right]; simp
  | 0, k + 1 => by rw [gauss_eq_zero_of_lt 0 (k + 1) (by omega)]; simp
  | m + 1, k + 1 => by
    rw [gauss_succ_succ, eval_add, eval_mul, eval_pow, eval_X, one_pow, one_mul,
      gauss_eval_one m k, gauss_eval_one m (k + 1), Nat.choose_succ_succ]

theorem coeff_P_le (a b d i : ℕ) :
    ((1 + X ^ d) * Qab a b d).coeff i ≤ 4 * (a + b).choose b := by
  refine (coeff_le_eval_one _ i).trans ?_
  have hs := sigma_le_one a b d
  rw [Qab, G, eval_mul, eval_mul, gauss_eval_one]
  simp only [eval_add, eval_one, eval_pow, eval_X, one_pow]
  have : (1 + 1 : ℕ) ^ sigma a b d ≤ 2 := by
    rcases Nat.lt_or_ge (sigma a b d) 1 with h | h
    · rw [show sigma a b d = 0 by omega]; norm_num
    · rw [show sigma a b d = 1 by omega]; norm_num
  calc (1 + 1) * ((1 + 1) ^ sigma a b d * (a + b).choose b)
      ≤ 2 * (2 * (a + b).choose b) := by gcongr
    _ = 4 * (a + b).choose b := by ring

/-- `choose` through falling factorials (fast in the kernel). -/
def chooseD (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

theorem chooseD_eq (n k : ℕ) : chooseD n k = n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial n k).symm

/-- The check of one rectangle `(a, b)` and one shift `d`, on `g = G(a,b)(2^W)`. -/
def chk (W a b d g : ℕ) : Bool :=
  decide (1 ≤ W) && decide (4 * chooseD (a + b) b < 2 ^ (W - 1)) &&
    winOK W ((sig a b d + a * b) / 2) ((sig a b d + a * b + d) / 2 - (sig a b d + a * b) / 2)
      (packP W d (packQ W (sig a b d) g))

theorem chk_sound {W a b d : ℕ} (h : chk W a b d ((G a b).eval (2 ^ W)) = true) :
    Target a b d := by
  simp only [chk, Bool.and_eq_true, decide_eq_true_eq, chooseD_eq] at h
  obtain ⟨⟨hW, hb⟩, hw⟩ := h
  rw [← eval_P, sig_eq] at hw
  have := winOK_sound hW (fun i => (coeff_P_le a b d i).trans_lt hb) hw
  refine target_of_steps fun k hk1 hk2 => ?_
  have := this (k - 1 - (sigma a b d + a * b) / 2) (by omega)
  rwa [show (sigma a b d + a * b) / 2 + (k - 1 - (sigma a b d + a * b) / 2) = k - 1 by omega,
    show k - 1 + 1 = k by omega] at this

/-! ### Rows of packed Gaussian binomials -/

/-- Builds `G(a+1, b0+1+i)` from `prev = G(a+1, b0)` and `xs = [G(a, b0+1), …]` (packed). -/
def nextAux (s : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | prev, x :: xs => (x + (prev <<< s)) :: nextAux s (x + (prev <<< s)) xs

/-- Row `a+1` from row `a`. -/
def nextRow (W a : ℕ) (r : List ℕ) : List ℕ := 1 :: nextAux (W * (a + 1)) 1 r.tail

/-- Row invariant: entry `b` is `G(a,b)(2^W)` for `b ≤ B`. -/
def RowOK (W a B : ℕ) (r : List ℕ) : Prop :=
  r.length = B + 1 ∧ ∀ b ≤ B, r.getD b 0 = (G a b).eval (2 ^ W)

theorem nextAux_spec (W a : ℕ) : ∀ (xs : List ℕ) (prev b0 : ℕ),
    prev = (G (a + 1) b0).eval (2 ^ W) →
    (∀ i < xs.length, xs.getD i 0 = (G a (b0 + 1 + i)).eval (2 ^ W)) →
    (nextAux (W * (a + 1)) prev xs).length = xs.length ∧
      ∀ i < xs.length, (nextAux (W * (a + 1)) prev xs).getD i 0 =
        (G (a + 1) (b0 + 1 + i)).eval (2 ^ W)
  | [], _, _, _, _ => by simp [nextAux]
  | x :: xs, prev, b0, hp, hx => by
    have h0 : x + (prev <<< (W * (a + 1))) = (G (a + 1) (b0 + 1)).eval (2 ^ W) := by
      rw [G_pascal', eval_add, eval_mul, eval_pow, eval_X, ← pow_mul, Nat.shiftLeft_eq, hp,
        ← (show x = (G a (b0 + 1)).eval (2 ^ W) by simpa using hx 0 (by simp))]
      ring
    obtain ⟨hl, hi⟩ := nextAux_spec W a xs _ (b0 + 1) h0
      (fun i hi => by
        have := hx (i + 1) (by simp; omega)
        simpa [show b0 + 1 + 1 + i = b0 + 1 + (i + 1) by ring] using this)
    refine ⟨by simp [nextAux, hl], fun i hi' => ?_⟩
    cases i with
    | zero => simpa [nextAux] using h0
    | succ i =>
      have := hi i (by simp at hi'; omega)
      simpa [nextAux, show b0 + 1 + 1 + i = b0 + 1 + (i + 1) by ring] using this

theorem RowOK.next {W a B : ℕ} {r : List ℕ} (h : RowOK W a B r) :
    RowOK W (a + 1) B (nextRow W a r) := by
  obtain ⟨hl, hr⟩ := h
  have htl : ∀ i < r.tail.length, r.tail.getD i 0 = (G a (0 + 1 + i)).eval (2 ^ W) := by
    intro i hi
    have := hr (i + 1) (by simp at hi; omega)
    cases r with
    | nil => simp at hl
    | cons y ys => simpa [add_comm] using this
  have hone : (1 : ℕ) = (G (a + 1) 0).eval (2 ^ W) := by rw [G_zero_right]; simp
  obtain ⟨hl', hi'⟩ := nextAux_spec W a r.tail 1 0 hone htl
  refine ⟨by simp [nextRow, hl', hl], fun b hb => ?_⟩
  cases b with
  | zero => simpa [nextRow] using hone
  | succ b =>
    have := hi' b (by simp; omega)
    simpa [nextRow, add_comm] using this

theorem rowOK_zero (W B : ℕ) : RowOK W 0 B (List.replicate (B + 1) 1) := by
  refine ⟨by simp, fun b hb => ?_⟩
  rw [G_zero_left, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
  simp

/-- Row `a`, computed from row `0`. -/
def rowAt (W : ℕ) : ℕ → List ℕ → List ℕ
  | 0, r => r
  | a + 1, r => nextRow W a (rowAt W a r)

theorem rowAt_ok (W B : ℕ) : ∀ a, RowOK W a B (rowAt W a (List.replicate (B + 1) 1))
  | 0 => rowOK_zero W B
  | a + 1 => (rowAt_ok W B a).next

/-! ### The sweep -/

/-- Width thresholds: `thr 4 = 140` is the bound of `Height4.lean` (§3); the other values are the
thresholds of the analytic regimes (§4 for `5 ≤ b ≤ 10`, §5 for `11 ≤ b ≤ 35`). -/
def thr (b : ℕ) : ℕ :=
  if b = 4 then 140 else if b = 5 then 1394 else if b = 6 then 1998 else if b = 7 then 134
  else if b = 8 then 182 else if b = 9 then 161 else if b = 10 then 237 else if b = 11 then 1089
  else if b = 12 then 756 else if b = 13 then 624 else if b = 14 then 490
  else if b ≤ 17 then 24 * b else 15 * b

/-- Checks the heights `b0, b0+1, …` of one row at width `a`. -/
def checksRow (W a : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, g :: gs =>
    (!(decide (4 ≤ b) && decide (b ≤ a) && decide (a < thr b)) ||
      (chk W a b (b + 1) g && chk W a b (a + 1) g)) && checksRow W a (b + 1) gs

/-- The conclusion of the certificate at width `a`, heights `≤ B`. -/
def CertAt (B a : ℕ) : Prop :=
  ∀ b ≤ B, 4 ≤ b → b ≤ a → a < thr b → Target a b (b + 1) ∧ Target a b (a + 1)

theorem checksRow_sound (W a : ℕ) : ∀ (gs : List ℕ) (b0 : ℕ), checksRow W a b0 gs = true →
    (∀ i < gs.length, gs.getD i 0 = (G a (b0 + i)).eval (2 ^ W)) →
    ∀ b, b0 ≤ b → b < b0 + gs.length → 4 ≤ b → b ≤ a → a < thr b →
      Target a b (b + 1) ∧ Target a b (a + 1)
  | [], _, _, _, b, h1, h2, _, _, _ => by simp at h2; omega
  | g :: gs, b0, h, hg, b, h1, h2, h4, hba, hab => by
    simp only [checksRow, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
    obtain ⟨hc, hrest⟩ := h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · have hg0 : g = (G a b0).eval (2 ^ W) := by simpa using hg 0 (by simp)
      rcases hc with ((hc | hc) | hc) | ⟨hc1, hc2⟩
      · exact absurd h4 hc
      · exact absurd hba hc
      · exact absurd hab hc
      · rw [hg0] at hc1 hc2; exact ⟨chk_sound hc1, chk_sound hc2⟩
    · exact checksRow_sound W a gs (b0 + 1) hrest
        (fun i hi => by
          have := hg (i + 1) (by simp; omega)
          simpa [show b0 + (i + 1) = b0 + 1 + i by ring] using this)
        b (by omega) (by simp at h2; omega) h4 hba hab

/-- The sweep over widths `a, a+1, …, a+n-1`. -/
def run (W : ℕ) : ℕ → ℕ → List ℕ → Bool
  | _, 0, _ => true
  | a, n + 1, r => checksRow W a 0 r && run W (a + 1) n (nextRow W a r)

theorem run_sound (W B : ℕ) : ∀ (n a : ℕ) (r : List ℕ), RowOK W a B r → run W a n r = true →
    ∀ a', a ≤ a' → a' < a + n → CertAt B a'
  | 0, _, _, _, _, _, h1, h2 => absurd h2 (by omega)
  | n + 1, a, r, hr, h, a', h1, h2 => by
    simp only [run, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · intro b hb h4 hba hab
      exact checksRow_sound W a r 0 h.1 (fun i hi => by rw [hr.2 i (by rw [hr.1] at hi; omega)]; simp)
        b (by omega) (by rw [hr.1]; omega) h4 hba hab
    · exact run_sound W B n (a + 1) _ hr.next h.2 a' (by omega) (by omega)

/-- Soundness of one chunk of the certificate. -/
theorem chunk_sound {W B a0 n : ℕ}
    (h : run W a0 n (rowAt W a0 (List.replicate (B + 1) 1)) = true) :
    ∀ a, a0 ≤ a → a < a0 + n → CertAt B a :=
  run_sound W B n a0 _ (rowAt_ok W B a0) h

end JinNebel
