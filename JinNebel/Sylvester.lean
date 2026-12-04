import JinNebel.Centered

/-!
# Sylvester's theorem: `[a+b, b]_q` is unimodal

Proof by the `sl₂` argument, realized with derivations of `MvPolynomial ℕ ℚ`.
Monomials `x^α` with `α` supported on `{0,…,a}`, `|α| = b` and `∑ i α_i = k` are counted
by the coefficient of `q^k` in `G a b`. The derivations
`E = ∑ (i+1)(a-i) x_{i+1} ∂_i`, `F = ∑ x_i ∂_{i+1}`, `H = ∑ (2i-a) x_i ∂_i`
satisfy `[E,F] = H`, `[H,F] = -2F`, and `H` acts on rank `k` by `2k - ab`.
A highest-weight argument shows that `E` is injective on rank `k` when `2k < ab`.
-/

namespace JinNebel.Sylvester

open Finset

/-! ### Counting exponent vectors -/

/-- Sum of the entries of `f` on `{0,…,a}`. -/
def deg (a : ℕ) (f : ℕ →₀ ℕ) : ℕ := ∑ i ∈ range (a + 1), f i

/-- Weight `∑ i f_i` on `{0,…,a}`. -/
def wt (a : ℕ) (f : ℕ →₀ ℕ) : ℕ := ∑ i ∈ range (a + 1), i * f i

/-- Exponent vectors on `{0,…,a}` of total degree `b`. -/
noncomputable def Box (a b : ℕ) : Finset (ℕ →₀ ℕ) := (range (a + 1)).finsuppAntidiag b

/-- Generating polynomial of the weights. -/
noncomputable def cnt (a b : ℕ) : Polynomial ℕ :=
  ∑ f ∈ Box a b, Polynomial.X ^ wt a f

theorem G_succ_left (a n : ℕ) :
    G (a + 1) n = ∑ p ∈ antidiagonal n, Polynomial.X ^ ((a + 1) * p.1) * G a p.2 := by
  induction n with
  | zero => simp [G_zero_right]
  | succ n ih =>
    rw [Nat.sum_antidiagonal_succ, G_pascal', ih, Finset.mul_sum]
    simp only [mul_zero, pow_zero, one_mul]
    congr 1
    refine sum_congr rfl fun p _ => ?_
    rw [mul_add, mul_one, pow_add]; ring

theorem cnt_zero (b : ℕ) : cnt 0 b = 1 := by
  have : Box 0 b = {Finsupp.single 0 b} := by
    ext f
    simp only [Box, mem_finsuppAntidiag, zero_add, range_one, sum_singleton, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      ext i
      by_cases hi : i = 0
      · subst hi; simp [h1]
      · rw [Finsupp.single_apply, ite_eq_right_iff.mpr (fun h => absurd h.symm hi)]
        exact Finsupp.notMem_support_iff.mp fun h => hi (by simpa using h2 h)
    · rintro rfl
      exact ⟨by simp, Finsupp.support_single_subset⟩
  simp [cnt, this, wt]

theorem cnt_succ (a n : ℕ) :
    cnt (a + 1) n = ∑ p ∈ antidiagonal n, Polynomial.X ^ ((a + 1) * p.1) * cnt a p.2 := by
  have hnot : a + 1 ∉ range (a + 1) := by simp
  simp only [cnt, Box]
  rw [range_add_one, finsuppAntidiag_insert hnot, sum_biUnion]
  · refine sum_congr rfl fun p hp => ?_
    rw [sum_map, Finset.mul_sum, ← sum_attach (finsuppAntidiag (range (a + 1)) p.2)]
    refine sum_congr rfl fun g _ => ?_
    have hg := (mem_finsuppAntidiag.mp g.2).2
    have hga : g.1 (a + 1) = 0 :=
      Finsupp.notMem_support_iff.mp fun h => hnot (hg h)
    change Polynomial.X ^ wt (a + 1) (Finsupp.update g.1 (a + 1) p.1) = _
    simp only [wt, ← pow_add]
    congr 1
    rw [sum_range_succ, Finsupp.update_apply, ite_eq_left rfl, add_comm]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [Finsupp.update_apply, ite_eq_right (by simp at hi; omega)]
  · intro p hp0 q hq0 hpq
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro f hfp hfq
    obtain ⟨g, _, rfl⟩ := mem_map.mp hfp
    obtain ⟨g', _, hg'⟩ := mem_map.mp hfq
    have h1 := congrArg (fun f : ℕ →₀ ℕ => f (a + 1)) hg'
    change (Finsupp.update g'.1 (a + 1) q.1) (a + 1) = (Finsupp.update g.1 (a + 1) p.1) (a + 1)
      at h1
    rw [Finsupp.update_apply, Finsupp.update_apply, ite_eq_left rfl, ite_eq_left rfl] at h1
    have hp : p.1 + p.2 = n := mem_antidiagonal.mp hp0
    have hq : q.1 + q.2 = n := mem_antidiagonal.mp hq0
    apply hpq
    have e1 : p.1 = q.1 := h1.symm
    have e2 : p.2 = q.2 := by omega
    exact Prod.ext e1 e2

theorem cnt_eq_G (a b : ℕ) : cnt a b = G a b := by
  induction a generalizing b with
  | zero => rw [cnt_zero, G_zero_left]
  | succ a ih =>
    rw [cnt_succ, G_succ_left]
    exact sum_congr rfl fun p _ => by rw [ih]

/-- Exponent vectors of degree `b` and weight `k`. -/
noncomputable def M (a b k : ℕ) : Finset (ℕ →₀ ℕ) := (Box a b).filter (fun f => wt a f = k)

theorem coeff_G (a b k : ℕ) : (G a b).coeff k = (M a b k).card := by
  rw [← cnt_eq_G, cnt, Polynomial.finsetSum_coeff, M, card_filter]
  refine sum_congr rfl fun f _ => ?_
  rw [Polynomial.coeff_X_pow]
  split_ifs <;> simp_all [eq_comm]

/-! ### The `sl₂` operators -/

open MvPolynomial

abbrev R := MvPolynomial ℕ ℚ

/-- Weights `(i+1)(a-i)` of the raising operator. -/
def wE (a i : ℕ) : ℚ := (i + 1) * ((a : ℚ) - i)

noncomputable def opE (a : ℕ) : Derivation ℚ R R :=
  ∑ i ∈ range a, wE a i • ((X (i + 1) : R) • (pderiv i : Derivation ℚ R R))

noncomputable def opF (a : ℕ) : Derivation ℚ R R :=
  ∑ i ∈ range a, (X i : R) • (pderiv (i + 1) : Derivation ℚ R R)

noncomputable def opH (a : ℕ) : Derivation ℚ R R :=
  ∑ i ∈ range (a + 1), ((2 * i - a : ℚ)) • ((X i : R) • (pderiv i : Derivation ℚ R R))

theorem derivation_sum_apply {ι : Type*} (s : Finset ι) (D : ι → Derivation ℚ R R) (p : R) :
    (∑ i ∈ s, D i) p = ∑ i ∈ s, D i p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, Derivation.add_apply, ih]

theorem opE_X (a j : ℕ) : opE a (X j) = if j < a then wE a j • (X (j + 1) : R) else 0 := by
  rw [opE, derivation_sum_apply]
  simp only [Derivation.smul_apply, pderiv_X, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, smul_ite, smul_zero]
  rw [sum_ite_eq (range a) j]
  simp

theorem opF_X (a j : ℕ) : opF a (X j) = if 1 ≤ j ∧ j ≤ a then (X (j - 1) : R) else 0 := by
  rw [opF, derivation_sum_apply]
  simp only [Derivation.smul_apply, pderiv_X, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    simp only [Nat.add_right_cancel_iff]
    rw [sum_ite_eq (range a) j]
    simp only [mem_range, Nat.add_sub_cancel]
    split_ifs <;> first | rfl | omega

theorem opH_X (a j : ℕ) : opH a (X j) = if j ≤ a then (2 * j - a : ℚ) • (X j : R) else 0 := by
  rw [opH, derivation_sum_apply]
  simp only [Derivation.smul_apply, pderiv_X, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, smul_ite, smul_zero]
  rw [sum_ite_eq (range (a + 1)) j]
  simp only [mem_range]
  split_ifs <;> first | rfl | omega

theorem bracket_EF (a : ℕ) : ⁅opE a, opF a⁆ = opH a := by
  refine derivation_ext fun j => ?_
  rw [Derivation.commutator_apply, opE_X, opF_X, opH_X]
  by_cases hja : j ≤ a
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · -- j = 0
      by_cases ha : 0 < a
      · have h0 : ¬ (1 ≤ 0 ∧ 0 ≤ a) := by omega
        rw [ite_eq_right h0, map_zero, ite_eq_left ha, Derivation.map_smul, opF_X,
          ite_eq_left (show 1 ≤ 0 + 1 ∧ 0 + 1 ≤ a by omega), ite_eq_left hja, zero_sub, ← neg_smul]
        congr 1; simp only [wE]; push_cast; ring
      · obtain rfl : a = 0 := by omega
        simp
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have h1 : 1 ≤ i + 1 ∧ i + 1 ≤ a := ⟨by omega, hja⟩
      simp only [h1, and_self, ite_true, Nat.add_sub_cancel, opE_X, show i < a by omega]
      by_cases hia : i + 1 < a
      · simp only [hia, ite_true, Derivation.map_smul, opF_X,
          show 1 ≤ i + 1 + 1 ∧ i + 1 + 1 ≤ a by omega, and_self, Nat.add_sub_cancel]
        rw [← sub_smul]; congr 1; simp only [wE]; push_cast; ring
      · obtain rfl : a = i + 1 := by omega
        simp only [lt_irrefl, ite_false, map_zero, sub_zero]
        congr 1; simp only [wE]; push_cast; ring
  · have h1 : ¬ (1 ≤ j ∧ j ≤ a) := by omega
    simp [hja, show ¬ j < a by omega]

theorem bracket_HF (a : ℕ) : ⁅opH a, opF a⁆ = (-2 : ℚ) • opF a := by
  refine derivation_ext fun j => ?_
  rw [Derivation.commutator_apply, Derivation.smul_apply, opF_X]
  by_cases h : 1 ≤ j ∧ j ≤ a
  · simp only [h, and_self, ite_true, opH_X, show j - 1 ≤ a by omega,
      Derivation.map_smul, opF_X]
    rw [← sub_smul]; congr 1
    rw [Nat.cast_sub h.1]; push_cast; ring
  · simp only [h, ite_false, map_zero, smul_zero, opH_X]
    split_ifs with hj
    · rw [Derivation.map_smul, opF_X, ite_eq_right h, smul_zero, sub_zero]
    · simp

/-! ### Highest-weight argument -/

theorem EF_apply (a : ℕ) (u : R) : opE a (opF a u) = opF a (opE a u) + opH a u := by
  have := congrArg (fun D : Derivation ℚ R R => D u) (bracket_EF a)
  simp only [Derivation.commutator_apply] at this
  rw [← this]; abel

theorem HF_apply (a : ℕ) (u : R) :
    opH a (opF a u) = opF a (opH a u) - (2 : ℚ) • opF a u := by
  have := congrArg (fun D : Derivation ℚ R R => D u) (bracket_HF a)
  simp only [Derivation.commutator_apply, Derivation.smul_apply] at this
  rw [sub_eq_iff_eq_add.mp this, neg_smul]
  abel

theorem highest_weight (a : ℕ) (v : R) (w : ℚ) (hw : w < 0) (hv : opH a v = w • v)
    (hE : opE a v = 0) (n : ℕ) (hn : (opF a)^[n] v = 0) : v = 0 := by
  have hH : ∀ m : ℕ, opH a ((opF a)^[m] v) = (w - 2 * m) • (opF a)^[m] v := by
    intro m
    induction m with
    | zero => simpa using hv
    | succ m ih =>
      rw [Function.iterate_succ_apply', HF_apply, ih, Derivation.map_smul, ← sub_smul]
      push_cast; congr 1; ring
  have hEF : ∀ m : ℕ, opE a ((opF a)^[m + 1] v) = (((m : ℚ) + 1) * (w - m)) • (opF a)^[m] v := by
    intro m
    induction m with
    | zero => simp [EF_apply, hE, hv]
    | succ m ih =>
      rw [Function.iterate_succ_apply', EF_apply, ih, Derivation.map_smul, hH (m + 1),
        ← Function.iterate_succ_apply' (opF a), ← add_smul]
      congr 1; push_cast; ring
  have step : ∀ m : ℕ, (opF a)^[m + 1] v = 0 → (opF a)^[m] v = 0 := by
    intro m hm
    have h := hEF m
    rw [hm, map_zero] at h
    have hc : ((m : ℚ) + 1) * (w - m) ≠ 0 := by
      have : (0 : ℚ) ≤ m := Nat.cast_nonneg m
      exact mul_ne_zero (by linarith) (by linarith)
    exact (smul_eq_zero.mp h.symm).resolve_left hc
  induction n with
  | zero => simpa using hn
  | succ n ih => exact ih (step n hn)

/-! ### Grading by weight -/

theorem mem_M {a b k : ℕ} {f : ℕ →₀ ℕ} :
    f ∈ M a b k ↔ (∀ i, a < i → f i = 0) ∧ deg a f = b ∧ wt a f = k := by
  simp only [M, Box, mem_filter, mem_finsuppAntidiag, deg]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun i hi => ?_, h1, h3⟩
    by_contra h
    have := h2 (Finsupp.mem_support_iff.mpr h)
    have h4 : i < a + 1 := by simpa using this
    omega
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h2, fun i hi => ?_⟩, h3⟩
    have := Finsupp.mem_support_iff.mp hi
    apply mem_range.mpr
    by_contra h'
    exact this (h1 i (by omega))

theorem deg_add_single (a : ℕ) (g : ℕ →₀ ℕ) {i : ℕ} (hi : i ≤ a) :
    deg a (g + Finsupp.single i 1) = deg a g + 1 := by
  simp only [deg, Finsupp.coe_add, Pi.add_apply, sum_add_distrib]
  congr 1
  rw [sum_eq_single i (fun j _ hj => by simp [Ne.symm hj])
    (fun h => absurd (mem_range.mpr (by omega)) h)]
  simp

theorem wt_add_single (a : ℕ) (g : ℕ →₀ ℕ) {i : ℕ} (hi : i ≤ a) :
    wt a (g + Finsupp.single i 1) = wt a g + i := by
  simp only [wt, Finsupp.coe_add, Pi.add_apply, mul_add, sum_add_distrib]
  congr 1
  rw [sum_eq_single i (fun j _ hj => by simp [Ne.symm hj])
    (fun h => absurd (mem_range.mpr (by omega)) h)]
  simp

theorem X_mul_monomial' (i : ℕ) (β : ℕ →₀ ℕ) (c : ℚ) :
    (X i : R) * monomial β c = monomial (β + Finsupp.single i 1) c := by
  rw [X, monomial_mul_monomial, one_mul, add_comm]

/-- Moving one unit of exponent from `i` to `j` (both `≤ a`). -/
theorem move_mem {a b k : ℕ} {α : ℕ →₀ ℕ} (hα : α ∈ M a b k) {i j : ℕ} (hi : i ≤ a)
    (hj : j ≤ a) (hαi : α i ≠ 0) :
    α - Finsupp.single i 1 + Finsupp.single j 1 ∈ M a b (k + j - i) ∧ i ≤ k := by
  rw [mem_M] at hα ⊢
  obtain ⟨h0, hd, hw⟩ := hα
  set β := α - Finsupp.single i 1 with hβ
  have hαβ : α = β + Finsupp.single i 1 := (Finsupp.sub_add_single_one_cancel hαi).symm
  have hβ0 : ∀ l, a < l → β l = 0 := by
    intro l hl
    have := congrArg (fun f : ℕ →₀ ℕ => f l) hαβ
    simp only [Finsupp.coe_add, Pi.add_apply] at this
    rw [h0 l hl] at this; omega
  have hd' := deg_add_single a β hi
  have hw' := wt_add_single a β hi
  rw [← hαβ] at hd' hw'
  refine ⟨⟨fun l hl => ?_, ?_, ?_⟩, by omega⟩
  · simp only [Finsupp.coe_add, Pi.add_apply, hβ0 l hl, Finsupp.single_apply]
    split_ifs <;> omega
  · rw [deg_add_single a β hj]; omega
  · rw [wt_add_single a β hj]; omega

/-- Graded pieces. -/
noncomputable def W (a b k : ℕ) : Submodule ℚ R := restrictSupport ℚ (↑(M a b k))

theorem maps_of_monomial (D : Derivation ℚ R R) (S : Set (ℕ →₀ ℕ)) (T : Submodule ℚ R)
    (h : ∀ α ∈ S, ∀ r : ℚ, D (monomial α r) ∈ T) :
    ∀ p ∈ restrictSupport ℚ S, D p ∈ T := by
  intro p hp
  rw [← support_sum_monomial_coeff p, map_sum]
  exact Submodule.sum_mem _ fun α hα => h α (hp hα) _

theorem opE_monomial_mem {a b k : ℕ} {α : ℕ →₀ ℕ} (hα : α ∈ M a b k) (r : ℚ) :
    opE a (monomial α r) ∈ W a b (k + 1) := by
  rw [opE, derivation_sum_apply]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [mem_range] at hi
  simp only [Derivation.smul_apply, pderiv_monomial, smul_eq_mul, X_mul_monomial']
  refine Submodule.smul_mem _ _ ?_
  by_cases hαi : α i = 0
  · simp [hαi]
  · have := (move_mem hα (j := i + 1) (by omega) (by omega) hαi).1
    rw [show k + (i + 1) - i = k + 1 by omega] at this
    exact (monomial_mem_restrictSupport ℚ).mpr (Or.inl this)

theorem opF_monomial_mem {a b k : ℕ} {α : ℕ →₀ ℕ} (hα : α ∈ M a b k) (r : ℚ) :
    opF a (monomial α r) ∈ W a b (k - 1) ∧ (k = 0 → opF a (monomial α r) = 0) := by
  rw [opF, derivation_sum_apply]
  have key : ∀ i ∈ range a, (((X i : R) • (pderiv (i + 1) : Derivation ℚ R R)) (monomial α r)
      ∈ W a b (k - 1) ∧ (k = 0 → ((X i : R) • (pderiv (i + 1) : Derivation ℚ R R))
        (monomial α r) = 0)) := by
    intro i hi
    rw [mem_range] at hi
    simp only [Derivation.smul_apply, pderiv_monomial, smul_eq_mul, X_mul_monomial']
    by_cases hαi : α (i + 1) = 0
    · simp [hαi]
    · obtain ⟨h1, h2⟩ := move_mem hα (i := i + 1) (j := i) (by omega) (by omega) hαi
      rw [show k + i - (i + 1) = k - 1 by omega] at h1
      exact ⟨(monomial_mem_restrictSupport ℚ).mpr (Or.inl h1), fun hk => by omega⟩
  exact ⟨Submodule.sum_mem _ fun i hi => (key i hi).1,
    fun hk => sum_eq_zero fun i hi => (key i hi).2 hk⟩

theorem opH_monomial {a b k : ℕ} {α : ℕ →₀ ℕ} (hα : α ∈ M a b k) (r : ℚ) :
    opH a (monomial α r) = ((2 * k - a * b : ℚ)) • monomial α r := by
  obtain ⟨_, hd, hw⟩ := mem_M.mp hα
  rw [opH, derivation_sum_apply]
  simp only [Derivation.smul_apply, smul_eq_mul, X_mul_pderiv_monomial]
  have : ∀ i ∈ range (a + 1), ((2 * i - a : ℚ)) • (α i • monomial α r : R) =
      (((2 * i - a : ℚ)) * α i) • monomial α r := by
    intro i _; rw [← Nat.cast_smul_eq_nsmul ℚ (α i), smul_smul]
  rw [sum_congr rfl this, ← sum_smul]
  congr 1
  rw [← hd, ← hw, deg, wt]
  push_cast
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => by ring

theorem W_opE {a b k : ℕ} {p : R} (hp : p ∈ W a b k) : opE a p ∈ W a b (k + 1) :=
  maps_of_monomial _ _ _ (fun _ hα r => opE_monomial_mem hα r) p hp

theorem W_opF {a b k : ℕ} {p : R} (hp : p ∈ W a b k) : opF a p ∈ W a b (k - 1) :=
  maps_of_monomial _ _ _ (fun _ hα r => (opF_monomial_mem hα r).1) p hp

theorem W_opF_zero {a b : ℕ} {p : R} (hp : p ∈ W a b 0) : opF a p = 0 := by
  rw [← support_sum_monomial_coeff p, map_sum]
  exact sum_eq_zero fun α hα => (opF_monomial_mem (hp hα) _).2 rfl

theorem W_opH {a b k : ℕ} {p : R} (hp : p ∈ W a b k) :
    opH a p = ((2 * k - a * b : ℚ)) • p := by
  conv_lhs => rw [← support_sum_monomial_coeff p]
  conv_rhs => rw [← support_sum_monomial_coeff p]
  rw [map_sum, smul_sum]
  exact sum_congr rfl fun α hα => opH_monomial (hp hα) _

theorem W_iterate_F {a b k : ℕ} {p : R} (hp : p ∈ W a b k) : (opF a)^[k + 1] p = 0 := by
  have : ∀ n, n ≤ k → (opF a)^[n] p ∈ W a b (k - n) := by
    intro n hn
    induction n with
    | zero => simpa using hp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have := W_opF (ih (by omega))
      rwa [show k - n - 1 = k - (n + 1) by omega] at this
  rw [Function.iterate_succ_apply']
  have := this k le_rfl
  rw [Nat.sub_self] at this
  exact W_opF_zero this

theorem opE_injective_on {a b k : ℕ} (hk : 2 * k < a * b) {p : R} (hp : p ∈ W a b k)
    (hE : opE a p = 0) : p = 0 := by
  refine highest_weight a p (2 * k - a * b) ?_ (W_opH hp) hE (k + 1) (W_iterate_F hp)
  have : ((2 * k : ℕ) : ℚ) < ((a * b : ℕ) : ℚ) := by exact_mod_cast hk
  push_cast at this; linarith

instance (a b k : ℕ) : Module.Finite ℚ (W a b k) :=
  Module.Finite.of_basis (basisRestrictSupport ℚ _)

theorem finrank_W (a b k : ℕ) : Module.finrank ℚ (W a b k) = (M a b k).card := by
  unfold W
  rw [Module.finrank_eq_card_basis (basisRestrictSupport ℚ (↑(M a b k) : Set (ℕ →₀ ℕ)))]
  simp

theorem card_M_le {a b k : ℕ} (hk : 2 * k < a * b) : (M a b k).card ≤ (M a b (k + 1)).card := by
  let L : W a b k →ₗ[ℚ] W a b (k + 1) :=
    (opE a : R →ₗ[ℚ] R).restrict (fun x hx => W_opE hx)
  have hL : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    apply Subtype.ext
    exact opE_injective_on hk x.2 (congrArg Subtype.val hx)
  rw [← finrank_W, ← finrank_W]
  exact LinearMap.finrank_le_finrank_of_injective hL

theorem coeff_G_le_succ {a b k : ℕ} (hk : 2 * k < a * b) :
    (G a b).coeff k ≤ (G a b).coeff (k + 1) := by
  rw [coeff_G, coeff_G]; exact card_M_le hk

end JinNebel.Sylvester

namespace JinNebel

/-- **Sylvester's theorem**: `G a b` increases up to the middle. -/
theorem G_monoMid (a b : ℕ) : MonoMid (a * b) (G a b) := by
  intro i j hij hj
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    exact (ih (by omega) (by omega)).trans
      (Sylvester.coeff_G_le_succ (k := i + d) (by omega))

/-- `G a b` is a sum of centred intervals (symmetric unimodal). -/
theorem G_CU (a b : ℕ) : CU (a * b) (G a b) :=
  CU_of_palin_monoMid (palin_G a b) (G_monoMid a b)

/-- **Sylvester's theorem**: Gaussian binomial coefficients are unimodal. -/
theorem gauss_unimodal (m k : ℕ) : Unimodal (gauss m k) := by
  rcases le_or_gt k m with h | h
  · obtain ⟨a, rfl⟩ : ∃ a, m = a + k := ⟨m - k, by omega⟩
    exact (G_CU a k).unimodal
  · rw [gauss_eq_zero_of_lt m k h]
    exact CU.zero.unimodal (D := 0)

end JinNebel
