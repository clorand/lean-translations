/-
Copyright (c) 2026 Cedric Lorand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cedric Lorand
-/

import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!

# Niven's 1947 proof that π is irrational

A translation of Ivan Niven's one-page proof, "A simple proof that π is
irrational", Bull. Amer. Math. Soc. **53** (1947), 509.

Assume `π = a / b` with positive integers `a`, `b`, and follow the paper:

1. `niven_f` — the auxiliary polynomial `f(x) = xⁿ(a − b x)ⁿ / n!`
2. `niven_F` — the auxiliary function `F(x) = Σₖ (−1)ᵏ f⁽²ᵏ⁾(x)`
3. `niven_integral_eq` — `∫₀^π f(x) sin x dx = F(π) + F(0)`
4. `niven_F_add_int` — `F(π) + F(0)` is an integer.
   Step 4 is decomposed into parts, proved in this order:
   - 4.1 `niven_f_eq_sum` — binomial expansion of `f` ✔
   - 4.2 `iteratedDeriv_pow_apply` — `k`-th derivative of a monomial
     (the falling factorial, `m! / (m − k)!` as `C(m,k) · k!`) ✔
   - 4.3 `iteratedDeriv_sum_apply` — iterated differentiation
     distributes over the finite sum  ✔
   - 4.4 `niven_iteratedDeriv_zero_is_int` — `f⁽ᵏ⁾(0)` is an integer
   - 4.5 `niven_iteratedDeriv_pi` — `f⁽ᵏ⁾(π)` is an integer
5. `niven_integral_bounds` — `0 < ∫₀^π f(x) sin x dx < πⁿ aⁿ / n!`
6. `niven_integral_small` — for `a` fixed, `πⁿ aⁿ / n!` becomes smaller
   than 1 for large `n` ✔

Together these contradict `π = a / b` for `n` large, since the integral is
then a positive integer smaller than 1. The roadmap is stated as
`sorry`-ed lemmas; `niven_pi_irrational` is the final theorem, already
assembled from the steps.

## Status (updated Dec 18, 2026)

- Steps 1, 2, 6: done (6 via `FloorSemiring.tendsto_pow_div_factorial_atTop`).
- Step 4: parts 4.1 done, 4.2 in progress, 4.3 and 4b/4c to do.
- Steps 3, 5: untouched.
- `niven_pi_irrational`: assembled, rests on the remaining `sorry`s.
-/

open Real

open Real Filter

noncomputable section

/-- **Step 1.** Niven's auxiliary polynomial, for a putative `π = a / b`:
`f(x) = x ^ n * (a - b * x) ^ n / n!`. -/
def niven_f (a b : ℤ) (n : ℕ) (x : ℝ) : ℝ :=
  x ^ n * ((a : ℝ) - (b : ℝ) * x) ^ n / (n.factorial : ℝ)

/-- **Step 2.** Niven's auxiliary function:
`F(x) = Σ_{k = 0}^n (−1)^k f⁽²ᵏ⁾(x)`. -/
def niven_F (a b : ℤ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * iteratedDeriv (2 * k) (niven_f a b n) x

/-- **Step 3.** The key identity `∫₀^π f(x) sin x dx = F(π) + F(0)`, because
`d/dx [F'(x) sin x − F(x) cos x] = (F''(x) + F(x)) sin x = f(x) sin x`. -/
theorem niven_integral_eq (a b : ℤ) (n : ℕ) :
    ∫ x in (0 : ℝ)..Real.pi, niven_f a b n x * sin x
      = niven_F a b n Real.pi + niven_F a b n 0 := by
  sorry


/-- **4.1** `niven_f_eq_sum` — binomial expansion of `f` -/
private theorem niven_f_eq_sum (a b : ℤ) (n : ℕ) (x : ℝ) :
    niven_f a b n x = ∑ j ∈ Finset.range (n + 1),
      (n.choose j : ℝ) * (a : ℝ) ^ (n - j) * (-(b : ℝ)) ^ j * x ^ (n + j)
      / (n.factorial : ℝ) := by
  have h1 : ((a : ℝ) - (b : ℝ) * x) ^ n
      = ∑ j ∈ Finset.range (n + 1),
          (-(b : ℝ) * x) ^ j * (a : ℝ) ^ (n - j) * (n.choose j : ℝ) := by
    have h2 : ((a : ℝ) - (b : ℝ) * x) = (-(b : ℝ) * x) + (a : ℝ) := by ring
    rw [h2]
    exact add_pow _ _ n
  simp only [niven_f, h1, mul_pow]
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp
  ring

/-- **Part 4.2.** The `k`-th derivative of a monomial `x ^ m` is the falling
factorial `m! / (m - k)!`, written `C(m, k) * k!`, times `x ^ (m - k)`. -/
private theorem iteratedDeriv_pow_apply (k m : ℕ) : ∀ x : ℝ,
    iteratedDeriv k (fun y : ℝ => y ^ m) x =
      if k ≤ m then (m.choose k * k.factorial : ℝ) * x ^ (m - k) else 0 := by
  induction k with
  | zero =>
    intro x
    simp [iteratedDeriv_zero]
  | succ k ih =>
    intro x
    rw [iteratedDeriv_succ]
    by_cases hk : k + 1 ≤ m
    · -- main branch: one more derivative of the falling factorial
      have hkm : k ≤ m := by omega
      have hfun : iteratedDeriv k (fun y : ℝ => y ^ m)
          = fun z : ℝ => (m.choose k * k.factorial : ℝ) * z ^ (m - k) := by
        funext z
        rw [ih z]
        simp only [ite_eq_left hkm]
      rw [hfun]
      have hp : HasDerivAt (fun z : ℝ => z ^ (m - k))
          (((m - k : ℕ) : ℝ) * x ^ (m - k - 1) * 1) x := (hasDerivAt_id x).pow (m - k)
      have hc : HasDerivAt (fun z : ℝ => (m.choose k * k.factorial : ℝ) * z ^ (m - k))
          (0 * x ^ (m - k) + (m.choose k * k.factorial : ℝ) *
            (((m - k : ℕ) : ℝ) * x ^ (m - k - 1) * 1)) x := (hasDerivAt_const x _).mul hp
      rw [hc.deriv, ite_eq_left hk,
        show m - (k + 1) = m - k - 1 from by omega]
      -- coefficient bookkeeping: C(m,k) · k! · (m−k) = C(m,k+1) · (k+1)!
      have hbin : ((m - k : ℕ) : ℝ) * (m.choose k : ℝ)
          = ((k + 1 : ℕ) : ℝ) * (m.choose (k + 1) : ℝ) := by
        have h' : ((m - k) * m.choose k : ℕ) = ((k + 1) * m.choose (k + 1) : ℕ) := by
          rw [Nat.mul_comm (m - k) (m.choose k),
              Nat.mul_comm (k + 1) (m.choose (k + 1))]
          exact (Nat.choose_succ_right_eq m k).symm
        exact_mod_cast h'
      rw [Nat.factorial_succ]
      simp only [Nat.cast_mul]
      linear_combination (k.factorial : ℝ) * x ^ (m - k - 1) * hbin
    · -- terminal branches: `m ≤ k`, nothing left to differentiate
      rcases Nat.lt_or_eq_of_le (by omega : m ≤ k) with hm | hm
      · -- `m < k`: the derivative is already identically zero
        have hfun : iteratedDeriv k (fun y : ℝ => y ^ m)
            = fun _ : ℝ => (0 : ℝ) := by
          funext z
          rw [ih z]
          simp only [ite_eq_right (show ¬ k ≤ m by omega)]
        rw [hfun, ite_eq_right (show ¬ k + 1 ≤ m by omega)]
        exact deriv_const x 0
      · -- `m = k`: the derivative is the constant `m!`
        subst hm
        have hfun : iteratedDeriv m (fun y : ℝ => y ^ m)
            = fun _ : ℝ => (m.factorial : ℝ) := by
          funext z
          rw [ih z]
          simp only [ite_eq_left (le_refl m), Nat.choose_self]
          simp
        rw [hfun, ite_eq_right (show ¬ m + 1 ≤ m by omega)]
        exact deriv_const x _

/-- **Part 4.2 rider.** Iterated derivatives of monomials are differentiable
everywhere — a corollary of the closed form in 4.2, not an induction. -/
private theorem differentiable_iteratedDeriv_pow (k m : ℕ) (x : ℝ) :
    DifferentiableAt ℝ (fun z => iteratedDeriv k (fun y : ℝ => y ^ m) z) x := by
  have hfun : (fun z => iteratedDeriv k (fun y : ℝ => y ^ m) z)
      = fun z => if k ≤ m then (m.choose k * k.factorial : ℝ) * z ^ (m - k) else 0 := by
    funext z
    exact iteratedDeriv_pow_apply k m z
  rw [hfun]
  by_cases hk : k ≤ m
  · simp only [ite_eq_left hk]
    exact (((hasDerivAt_id x).differentiableAt).pow (m - k)).const_mul _
  · simp only [ite_eq_right (show ¬ k ≤ m by omega)]
    exact (differentiable_const 0).differentiableAt


#check @deriv_sum
#check @deriv_add
#check @DifferentiableAt.pow
#check @DifferentiableAt.mul_const

#check @DifferentiableAt.const_mul   -- coefficient · function, differentiability
#check @differentiable_const          -- or @differentiableAt_const, pick what resolves
#check @deriv_const_mul               -- deriv (fun y => c * f y) x = c * deriv f x
#check @Nat.factorial_dvd_factorial
#check @Finset.sum_eq_single
#check @Finset.sum_eq_zero
#check @zero_pow


/-- **Part 4.3.** Iterated differentiation distributes over the finite sum. -/
private theorem iteratedDeriv_sum_apply (k n : ℕ) (c : ℕ → ℝ) : ∀ x : ℝ,
    iteratedDeriv k (fun y => ∑ j ∈ Finset.range (n + 1), c j * y ^ (n + j)) x
      = ∑ j ∈ Finset.range (n + 1), c j * iteratedDeriv k (fun y => y ^ (n + j)) x := by
  induction k with
  | zero =>
    intro x
    simp [iteratedDeriv_zero]
  | succ k ih =>
    intro x
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun y => ∑ j ∈ Finset.range (n + 1), c j * y ^ (n + j))
        = ∑ j ∈ Finset.range (n + 1),
            (fun z : ℝ => c j * iteratedDeriv k (fun y : ℝ => y ^ (n + j)) z) := by
      funext z
      simp only [Finset.sum_apply]
      exact ih z
    rw [hfun]
    rw [deriv_sum (fun j _ =>
      (differentiable_iteratedDeriv_pow k (n + j) x).const_mul _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [iteratedDeriv_succ]
    exact deriv_const_mul (c j) (differentiable_iteratedDeriv_pow k (n + j) x)


/-- **Part 4.4.** `f⁽ᵏ⁾(0)` is an integer: the `k!` from the falling factorial
cancels the `n!` in the denominator of `f`. -/
private theorem niven_iteratedDeriv_zero_is_int (a b : ℤ) (n k : ℕ) :
    ∃ m : ℤ, iteratedDeriv k (niven_f a b n) 0 = (m : ℝ) := by
  -- Phase 1: lift 4.1 to a function equality, in the shape 4.3 consumes
  have hf : niven_f a b n = fun y => ∑ j ∈ Finset.range (n + 1),
      ((n.choose j : ℝ) * (a : ℝ) ^ (n - j) * (-(b : ℝ)) ^ j
        / (n.factorial : ℝ)) * y ^ (n + j) := by
    funext y
    rw [niven_f_eq_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hf, iteratedDeriv_sum_apply k n _ 0]
  -- Phase 2: monomials at 0: only the `j` with `n + j = k` survives
  have hmono : ∀ j ∈ Finset.range (n + 1),
      iteratedDeriv k (fun y : ℝ => y ^ (n + j)) 0
        = if k = n + j then (k.factorial : ℝ) else 0 := by
    intro j _
    rw [iteratedDeriv_pow_apply k (n + j) 0]
    by_cases hk : k = n + j
    · rw [ite_eq_left hk, ite_eq_left (by omega : k ≤ n + j)]
      rw [show n + j - k = 0 from by omega, pow_zero, hk, Nat.choose_self]
      ring
    · rw [ite_eq_right hk]
      by_cases h : k ≤ n + j
      · rw [ite_eq_left h, zero_pow (show (n + j - k : ℕ) ≠ 0 from by omega)]
        ring
      · rw [ite_eq_right h]
  rw [Finset.sum_congr rfl fun j hj => by rw [hmono j hj]]
  -- Phase 3: three regimes for `k`
  rcases Nat.lt_or_ge k n with hkn | hkn
  · -- `k < n`: no term survives, the derivative is 0
    refine ⟨0, ?_⟩
    rw [Finset.sum_eq_zero (fun j hj => by
      simp only [Finset.mem_range] at hj
      rw [ite_eq_right (by omega : ¬ k = n + j)]
      ring)]
    norm_num
  rcases Nat.lt_or_ge (2 * n) k with hk2 | hk2
  · -- `k > 2n`: no term survives either, the derivative is 0
    refine ⟨0, ?_⟩
    rw [Finset.sum_eq_zero (fun j hj => by
      simp only [Finset.mem_range] at hj
      rw [ite_eq_right (by omega : ¬ k = n + j)]
      ring)]
    norm_num
  · -- `n ≤ k ≤ 2n`: single surviving term `j = k - n`
    obtain ⟨d, hd⟩ := Nat.factorial_dvd_factorial hkn
    refine ⟨n.choose (k - n) * a ^ (2 * n - k) * (-b) ^ (k - n) * d, ?_⟩
    have hj0 : k - n ∈ Finset.range (n + 1) := by
      simp only [Finset.mem_range]
      omega
    rw [Finset.sum_eq_single (k - n) ?_ ?_]
    · -- main term: the n! cancels against k! = n! · d
      rw [ite_eq_left (by omega : k = n + (k - n))]
      rw [show n - (k - n) = 2 * n - k from by omega]
      have hd' : (k.factorial : ℝ) = (n.factorial : ℝ) * (d : ℝ) := by
        exact_mod_cast hd
      have hn0 : (n.factorial : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.factorial_pos n).ne'
      rw [hd']
      field_simp
      push_cast
      ring
    · -- every other `j` gives zero
      intro j hj hjne
      simp only [Finset.mem_range] at hj
      rw [ite_eq_right (by omega : ¬ k = n + j)]
      ring
    · -- `k - n ∉ range` is impossible: it is in the range
      intro hcon
      exact absurd hj0 hcon


/-- **4.5** `niven_iteratedDeriv_pi` — `f⁽ᵏ⁾(π)` is an integer

    **Step 4.** `F(π) + F(0)` is an integer: each `f⁽ᵏ⁾(0)` and `f⁽ᵏ⁾(π)` is an
integer, since the `n!` in the denominator of `f` cancels against the
derivatives. -/
theorem niven_F_add_int (a b : ℤ) (n : ℕ) (hπ : (a : ℝ) = (b : ℝ) * Real.pi) :
    ∃ m : ℤ, niven_F a b n Real.pi + niven_F a b n 0 = (m : ℝ) := by
  sorry

/-- **Step 5.** The integral is strictly positive and bounded above:
`0 < ∫₀^π f(x) sin x dx < πⁿ aⁿ / n!`. -/
theorem niven_integral_bounds (a b : ℤ) (n : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hπ : (a : ℝ) = (b : ℝ) * Real.pi) (hn : 0 < n) :
    0 < ∫ x in (0 : ℝ)..Real.pi, niven_f a b n x * sin x ∧
      ∫ x in (0 : ℝ)..Real.pi, niven_f a b n x * sin x
        < (Real.pi * (a : ℝ)) ^ n / (n.factorial : ℝ) := by
  sorry

/-- **Step 6.** For `a` fixed, `πⁿaⁿ/n!` becomes smaller than 1: the
factorial eventually beats the exponential. -/
theorem niven_integral_small (a : ℤ) :
    ∃ n : ℕ, 0 < n ∧ (Real.pi * (a : ℝ)) ^ n / (n.factorial : ℝ) < 1 := by
  have hlim := FloorSemiring.tendsto_pow_div_factorial_atTop (Real.pi * (a : ℝ))
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 (by norm_num : (0 : ℝ) < 1)
  refine ⟨N + 1, Nat.succ_pos N, ?_⟩
  have h1 := hN (N + 1) (by omega)
  simp only [Real.dist_eq, sub_zero, abs_lt] at h1
  exact h1.2

/-- **Niven's theorem (1947).** π is irrational. -/
theorem niven_pi_irrational : Irrational Real.pi := by
  by_contra h
  unfold Irrational at h
  push Not at h
  obtain ⟨q, hq⟩ := h
  have hqpos : 0 < (q : ℝ) := by rw [hq]; exact Real.pi_pos
  set a : ℤ := q.num with ha'
  set b : ℤ := (q.den : ℤ) with hb'
  have hb : 0 < b := by
    rw [hb']
    exact_mod_cast Rat.den_pos q
  have hq' : 0 < q := Rat.cast_pos.mp hqpos
  have ha : 0 < a := by
    rw [ha']
    exact Rat.num_pos.mpr hq'
  have hqnd : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by
    exact_mod_cast (Rat.num_div_den q).symm
  have hπ : (a : ℝ) = (b : ℝ) * Real.pi := by
    rw [ha', hb']
    rw [ ← hq]
    rw [hqnd]
    push_cast
    field_simp
  obtain ⟨n, hnpos, hsmall⟩ := niven_integral_small a
  have ⟨hintpos, hintub⟩ := niven_integral_bounds a b n ha hb hπ hnpos
  obtain ⟨m, hintint⟩ := niven_F_add_int a b n hπ
  rw [niven_integral_eq a b n] at hintpos hintub
  rw [hintint] at hintpos hintub
  have h1 : (m : ℝ) < 1 := hintub.trans hsmall
  have h2 : (m : ℤ) < 1 := by exact_mod_cast h1
  have h4 : (0 : ℤ) < m := by exact_mod_cast hintpos
  omega
