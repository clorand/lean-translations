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
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.Order.Group.Unbundled.Basic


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
   - 4.4 `niven_iteratedDeriv_zero_is_int` — `f⁽ᵏ⁾(0)` is an integer ✔
   - 4.5 `niven_iteratedDeriv_pi` — `f⁽ᵏ⁾(π)` is an integer ✔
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

#check @Real.deriv_sin
#check @Real.deriv_cos
#check @differentiable_sin
#check @differentiable_cos
#check @intervalIntegral.integral_deriv_eq_sub
#check @DifferentiableAt.sum
#check @Finset.sum_range_succ'
#check @Continuous.intervalIntegrable
#check @HasDerivAt.differentiableAt


#check @intervalIntegral.integral_mono_on
#check @intervalIntegral.integral_const
#check @intervalIntegral.integral_mono

#check @intervalIntegral.integral_add_adjacent_intervals
#check @Real.pi_lt_four
#check @Real.sin_pos_of_pos_of_lt_pi

#check @Real.sin_le_sin_of_le_of_le_pi_div_two
#check @pow_le_pow_left₀
#check @sq_nonneg
#check @Real.cos_nonneg_of_mem_Icc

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
    simp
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

/-- **Part 4.3 generalization.** Iterated differentiation distributes over
finite sums of *arbitrary* summands, given a differentiability rider that
holds at every order. -/
private theorem iteratedDeriv_sum_gen (k : ℕ) {ι : Type} (s : Finset ι)
    (c : ι → ℝ) (g : ι → ℝ → ℝ)
    (hd : ∀ k' : ℕ, ∀ j : ι, ∀ x : ℝ,
      DifferentiableAt ℝ (fun z => iteratedDeriv k' (g j) z) x) :
    ∀ x : ℝ, iteratedDeriv k (fun y => ∑ j ∈ s, c j * g j y) x
      = ∑ j ∈ s, c j * iteratedDeriv k (g j) x := by
  induction k with
  | zero =>
    intro x
    simp [iteratedDeriv_zero]
  | succ k ih =>
    intro x
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun y => ∑ j ∈ s, c j * g j y)
        = ∑ j ∈ s, (fun z : ℝ => c j * iteratedDeriv k (g j) z) := by
      funext z
      simp only [Finset.sum_apply]
      exact ih z
    rw [hfun, deriv_sum (fun j _ => (hd k j x).const_mul (c j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [iteratedDeriv_succ]
    exact deriv_const_mul (c j) (hd k j x)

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


/-- **Part 4.5 tool.** Shifting the argument commutes with iterated
differentiation of monomials. -/
private theorem iteratedDeriv_pow_shift (k m : ℕ) (c x : ℝ) :
    iteratedDeriv k (fun x : ℝ => (x + c) ^ m) x
      = iteratedDeriv k (fun y : ℝ => y ^ m) (x + c) := by
  induction k generalizing x with
  | zero =>
    simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun x : ℝ => (x + c) ^ m)
        = fun z => iteratedDeriv k (fun y : ℝ => y ^ m) (z + c) := by
      funext z
      exact ih z
    rw [hfun]
    have hcomp : (fun z => iteratedDeriv k (fun y : ℝ => y ^ m) (z + c))
        = (fun z ↦ iteratedDeriv k (fun y : ℝ => y ^ m) z) ∘ (fun z : ℝ => z + c) := rfl
    have hd1 : deriv (fun z : ℝ => z + c) x = 1 :=
      ((hasDerivAt_id x).add_const c).deriv
    rw [hcomp,
      deriv_comp x (differentiable_iteratedDeriv_pow k m (x + c))
        (by exact ((hasDerivAt_id x).add_const c).differentiableAt :
          DifferentiableAt ℝ (fun z : ℝ => z + c) x),
    hd1, mul_one]

/-- **Part 4.5.** `f⁽ᵏ⁾(π)` is an integer, by the mirror symmetry of `f`
through `a = bπ`. -/
private theorem niven_iteratedDeriv_pi (a b : ℤ) (n k : ℕ)
    (hπ : (a : ℝ) = (b : ℝ) * Real.pi) :
    ∃ m : ℤ, iteratedDeriv k (niven_f a b n) Real.pi = (m : ℝ) := by
  -- Phase 1: the π-centered expansion with integer coefficients
  have hf2 : niven_f a b n = fun x => ∑ j ∈ Finset.range (n + 1),
      ((n.choose j : ℝ) * (-(b:ℝ))^j * (-(a:ℝ))^(n - j) / (n.factorial : ℝ))
        * (x - Real.pi) ^ (n + j) := by
    funext x
    have hsub : (a:ℝ) - (b:ℝ) * x = -(b:ℝ) * (x - Real.pi) := by
      rw [hπ]; ring
    have hb : (-(b:ℝ)) * Real.pi = -((a:ℝ)) := by rw [hπ]; ring
    have hx : ((x - Real.pi) + Real.pi) ^ n
        = ∑ j ∈ Finset.range (n + 1),
            (x - Real.pi) ^ j * Real.pi ^ (n - j) * (n.choose j : ℝ) :=
      add_pow _ _ n
    have hcoef : ∀ j ∈ Finset.range (n + 1),
        (-(b:ℝ))^j * (-(a:ℝ))^(n - j)
          = (-(b:ℝ))^n * Real.pi ^ (n - j) := by
      intro j hj
      simp only [Finset.mem_range] at hj
      have hjn : j + (n - j) = n := by omega
      calc (-(b:ℝ))^j * (-(a:ℝ))^(n - j)
          = (-(b:ℝ))^j * ((-(b:ℝ)) * Real.pi)^(n - j) := by rw [hb]
        _ = (-(b:ℝ))^j * ((-(b:ℝ))^(n - j) * Real.pi^(n - j)) := by rw [mul_pow]
        _ = ((-(b:ℝ))^j * (-(b:ℝ))^(n - j)) * Real.pi^(n - j) := by ring
        _ = (-(b:ℝ))^(j + (n - j)) * Real.pi^(n - j) := by rw [pow_add]
        _ = (-(b:ℝ))^n * Real.pi^(n - j) := by rw [hjn]
    rw [niven_f, hsub, mul_pow,
      show x ^ n = ((x - Real.pi) + Real.pi) ^ n from by ring, hx,
      Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    linear_combination
      ((n.choose j : ℝ) * (x - Real.pi) ^ (n + j) / (n.factorial : ℝ))
        * (hcoef j hj).symm
  -- Phase 2: the shifted differentiability rider
  have hdiff : ∀ (k' : ℕ) (j : ℕ) (x : ℝ),
      DifferentiableAt ℝ (fun z => iteratedDeriv k'
        (fun y : ℝ => (y - Real.pi) ^ (n + j)) z) x := by
    intro k' j x
    have hfe : (fun z => iteratedDeriv k' (fun y : ℝ => (y - Real.pi) ^ (n + j)) z)
        = fun z => iteratedDeriv k' (fun y : ℝ => y ^ (n + j)) (z - Real.pi) := by
      funext z
      simp only [sub_eq_add_neg]
      exact iteratedDeriv_pow_shift k' (n + j) (-Real.pi) z
    rw [hfe]
    have hcomp : (fun z => iteratedDeriv k' (fun y : ℝ => y ^ (n + j)) (z - Real.pi))
        = (iteratedDeriv k' (fun y : ℝ => y ^ (n + j))
            ∘ (fun z : ℝ => z - Real.pi)) := rfl
    rw [hcomp]
    exact DifferentiableAt.comp x
      (differentiable_iteratedDeriv_pow k' (n + j) (x - Real.pi))
      (by exact ((hasDerivAt_id x).add_const (-Real.pi)).differentiableAt :
        DifferentiableAt ℝ (fun z : ℝ => z - Real.pi) x)
  -- Phase 3: distribute over the sum of shifted monomials
  rw [hf2, iteratedDeriv_sum_gen k (Finset.range (n + 1))
    (fun j => (n.choose j : ℝ) * (-(b:ℝ))^j * (-(a:ℝ))^(n - j)
      / (n.factorial : ℝ))
    (fun j y => (y - Real.pi) ^ (n + j)) hdiff Real.pi]
  -- Phase 4: shift the evaluation from π back to 0
  have hshift : ∀ j ∈ Finset.range (n + 1),
      iteratedDeriv k (fun x : ℝ => (x - Real.pi) ^ (n + j)) Real.pi
        = iteratedDeriv k (fun y : ℝ => y ^ (n + j)) 0 := by
    intro j _
    have h := iteratedDeriv_pow_shift k (n + j) (-Real.pi) Real.pi
    rw [show Real.pi + (-Real.pi) = 0 from by ring] at h
    simp only [sub_eq_add_neg]
    exact h
  -- Phase 5: monomials at 0 (4.4's hmono, verbatim)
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
  rw [Finset.sum_congr rfl fun j hj => by rw [hshift j hj],
      Finset.sum_congr rfl fun j hj => by rw [hmono j hj]]
  -- Phase 6: three regimes for `k` (4.4's Phase 3 with the mirrored witness)
  rcases Nat.lt_or_ge k n with hkn | hkn
  · refine ⟨0, ?_⟩
    rw [Finset.sum_eq_zero (fun j hj => by
      simp only [Finset.mem_range] at hj
      rw [ite_eq_right (by omega : ¬ k = n + j)]
      ring)]
    norm_num
  rcases Nat.lt_or_ge (2 * n) k with hk2 | hk2
  · refine ⟨0, ?_⟩
    rw [Finset.sum_eq_zero (fun j hj => by
      simp only [Finset.mem_range] at hj
      rw [ite_eq_right (by omega : ¬ k = n + j)]
      ring)]
    norm_num
  · obtain ⟨d, hdvd⟩ := Nat.factorial_dvd_factorial hkn
    refine ⟨n.choose (k - n) * (-b)^(k - n) * (-a)^(2 * n - k) * d, ?_⟩
    have hj0 : k - n ∈ Finset.range (n + 1) := by
      simp only [Finset.mem_range]
      omega
    rw [Finset.sum_eq_single (k - n) ?_ ?_]
    · rw [ite_eq_left (by omega : k = n + (k - n))]
      rw [show n - (k - n) = 2 * n - k from by omega]
      have hd' : (k.factorial : ℝ) = (n.factorial : ℝ) * (d : ℝ) := by
        exact_mod_cast hdvd
      have hn0 : (n.factorial : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.factorial_pos n).ne'
      rw [hd']
      field_simp
      push_cast
      ring
    · intro j hj hjne
      simp only [Finset.mem_range] at hj
      rw [ite_eq_right (by omega : ¬ k = n + j)]
      ring
    · intro hcon
      exact absurd hj0 hcon


/-- **Part 4.** `F(π) + F(0)` is an integer: a finite sum of the integers
from 4.4 and 4.5. -/
private theorem niven_F_add_int (a b : ℤ) (n : ℕ)
    (hπ : (a : ℝ) = (b : ℝ) * Real.pi) :
    ∃ m : ℤ, niven_F a b n Real.pi + niven_F a b n 0 = (m : ℝ) := by
  have hex0 : ∀ k : ℕ, ∃ m : ℤ,
      iteratedDeriv (2 * k) (niven_f a b n) 0 = (m : ℝ) :=
    fun k => niven_iteratedDeriv_zero_is_int a b n (2 * k)
  choose g hg0 using hex0
  have hexπ : ∀ k : ℕ, ∃ m : ℤ,
      iteratedDeriv (2 * k) (niven_f a b n) Real.pi = (m : ℝ) :=
    fun k => niven_iteratedDeriv_pi a b n (2 * k) hπ
  choose gπ hgπ using hexπ
  refine ⟨∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (g k + gπ k), ?_⟩
  simp only [niven_F]
  rw [← Finset.sum_add_distrib]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hg0 k, hgπ k]
  ring

/-- **Step 3.** The key identity `∫₀^π f(x) sin x dx = F(π) + F(0)`, because
`d/dx [F'(x) sin x − F(x) cos x] = (F''(x) + F(x)) sin x = f(x) sin x`. -/
theorem niven_integral_eq (a b : ℤ) (n : ℕ) :
∫ x in (0 : ℝ)..Real.pi, niven_f a b n x * sin x
= niven_F a b n Real.pi + niven_F a b n 0 := by
  have hbr : ∀ (g : ℕ → ℝ → ℝ), (fun x : ℝ => ∑ k ∈ Finset.range (n + 1), g k x)
      = ∑ k ∈ Finset.range (n + 1), (fun x : ℝ => g k x) := by
    intro g
    funext x
    simp only [Finset.sum_apply]
  have hunf : niven_F a b n = fun x => ∑ k ∈ Finset.range (n + 1),
    (-1:ℝ)^k * iteratedDeriv (2 * k) (niven_f a b n) x := rfl
  have hmono_diff : ∀ (k' : ℕ) (j : ℕ) (x : ℝ),
      DifferentiableAt ℝ (fun z => iteratedDeriv k' (fun y : ℝ => y ^ (n + j)) z) x :=
    fun k' j x => differentiable_iteratedDeriv_pow k' (n + j) x
  -- FIX 1: your `niven_f_eq_sum` is pointwise; bridge to function level first
  have hfe : niven_f a b n = fun x => ∑ i ∈ Finset.range (n + 1),
      ((n.choose i : ℝ) * (a:ℝ)^(n - i) * (-(b:ℝ))^i / (n.factorial : ℝ)) * x ^ (n + i) := by
    funext x
    rw [niven_f_eq_sum a b n x]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hopen : ∀ (j : ℕ), iteratedDeriv j (niven_f a b n)
      = fun z => ∑ i ∈ Finset.range (n + 1),
        ((n.choose i : ℝ) * (a:ℝ)^(n - i) * (-(b:ℝ))^i / (n.factorial : ℝ))
          * iteratedDeriv j (fun y : ℝ => y ^ (n + i)) z := by
    intro j
    funext z
    rw [hfe, iteratedDeriv_sum_gen j (Finset.range (n + 1))
      (fun i => (n.choose i : ℝ) * (a:ℝ)^(n - i) * (-(b:ℝ))^i / (n.factorial : ℝ))
      (fun i y => y ^ (n + i)) hmono_diff z]
  -- FIX 2: bridge the costume with `hbr`, then plain `exact` (no ascription)
  have hdiff_all : ∀ (j : ℕ) (x : ℝ),
      DifferentiableAt ℝ (fun z => iteratedDeriv j (niven_f a b n) z) x := by
    intro j x
    rw [hopen j, hbr (fun i z => ((n.choose i : ℝ) * (a:ℝ)^(n - i) * (-(b:ℝ))^i
      / (n.factorial : ℝ)) * iteratedDeriv j (fun y : ℝ => y ^ (n + i)) z)]
    exact DifferentiableAt.sum (fun i _ =>
      ((differentiable_iteratedDeriv_pow j (n + i) x).const_mul
        ((n.choose i : ℝ) * (a:ℝ)^(n - i) * (-(b:ℝ))^i / (n.factorial : ℝ)) :
      DifferentiableAt ℝ (fun z =>
        ((n.choose i : ℝ) * (a:ℝ)^(n - i) * (-(b:ℝ))^i / (n.factorial : ℝ))
          * iteratedDeriv j (fun y : ℝ => y ^ (n + i)) z) x))
  -- FIX 3: riders with explicit constant + ascription (no `_`)
  have hF1 : deriv (niven_F a b n)
      = ∑ k ∈ Finset.range (n + 1),
        (fun x : ℝ => (-1:ℝ)^k * iteratedDeriv (2 * k + 1) (niven_f a b n) x) := by
    funext x
    rw [hunf]
    rw [hbr (fun k x => (-1:ℝ)^k * iteratedDeriv (2 * k) (niven_f a b n) x),
      deriv_sum (fun k _ => ((hdiff_all (2 * k) x).const_mul ((-1:ℝ)^k) :
        DifferentiableAt ℝ (fun z => (-1:ℝ)^k
          * iteratedDeriv (2 * k) (niven_f a b n) z) x))]
    simp only [Finset.sum_apply]
    refine Finset.sum_congr (M := ℝ) rfl fun k _ => ?_
    rw [deriv_const_mul, ← iteratedDeriv_succ]
    exact hdiff_all (2 * k) x
  have hF'' : ∀ x : ℝ, deriv (deriv (niven_F a b n)) x
      = ∑ k ∈ Finset.range (n + 1),
        (-1:ℝ)^k * iteratedDeriv (2 * k + 2) (niven_f a b n) x := by
    intro x
    rw [hF1, deriv_sum (fun k _ => ((hdiff_all (2 * k + 1) x).const_mul ((-1:ℝ)^k) :
      DifferentiableAt ℝ (fun z => (-1:ℝ)^k
        * iteratedDeriv (2 * k + 1) (niven_f a b n) z) x))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [deriv_const_mul, ← iteratedDeriv_succ]
    exact hdiff_all (2 * k + 1) x
  -- FIX 4: keep the membership hypothesis for omega
  have hvanish : ∀ x : ℝ, iteratedDeriv (2 * n + 2) (niven_f a b n) x = 0 := by
    intro x
    rw [hopen (2 * n + 2)]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' : i < n + 1 := Finset.mem_range.mp hi
    rw [iteratedDeriv_pow_apply (2 * n + 2) (n + i) x,
      ite_eq_right (by omega : ¬ 2 * n + 2 ≤ n + i)]
    ring
  -- FIX 5: `norm_num` already reduced the peeled term to `f x`; drop iteratedDeriv_zero
  have htele : ∀ x : ℝ,
      (∑ k ∈ Finset.range (n + 1), (-1:ℝ)^k * iteratedDeriv (2 * k + 2) (niven_f a b n) x)
        + ∑ k ∈ Finset.range (n + 1), (-1:ℝ)^k * iteratedDeriv (2 * k) (niven_f a b n) x
      = niven_f a b n x := by
    intro x
    rw [Finset.sum_range_succ, hvanish x, mul_zero, add_zero, Finset.sum_range_succ']
    norm_num
    rw [← add_assoc, ← Finset.sum_add_distrib,
      Finset.sum_eq_zero (fun k _ => by
        rw [show 2 * (k + 1) = 2 * k + 2 from by ring, pow_succ]
        ring), zero_add]
  have hdF' : ∀ x : ℝ, DifferentiableAt ℝ (deriv (niven_F a b n)) x := by
    intro x
    rw [hF1]
    exact DifferentiableAt.sum (fun k _ =>
      ((hdiff_all (2 * k + 1) x).const_mul ((-1:ℝ)^k) :
      DifferentiableAt ℝ (fun z => (-1:ℝ)^k
        * iteratedDeriv (2 * k + 1) (niven_f a b n) z) x))
  have hdF : ∀ x : ℝ, DifferentiableAt ℝ (niven_F a b n) x := by
    intro x
    rw [hunf]
    rw [hbr (fun k x => (-1:ℝ)^k * iteratedDeriv (2 * k) (niven_f a b n) x)]
    exact DifferentiableAt.sum (fun k _ =>
      ((hdiff_all (2 * k) x).const_mul ((-1:ℝ)^k) :
      DifferentiableAt ℝ (fun z => (-1:ℝ)^k
        * iteratedDeriv (2 * k) (niven_f a b n) z) x))
  have hfd : Differentiable ℝ (niven_f a b n) := by
    intro x
    exact (hdiff_all 0 x : DifferentiableAt ℝ (niven_f a b n) x)
  have hcont : Continuous (fun y => niven_f a b n y * Real.sin y) :=
    hfd.continuous.mul continuous_sin
  have hg : ∀ x : ℝ, HasDerivAt
      (fun y => deriv (niven_F a b n) y * Real.sin y - niven_F a b n y * Real.cos y)
      (niven_f a b n x * Real.sin x) x := by
    intro x
    have h1 := (hdF' x).hasDerivAt
    have h2 := (hdF x).hasDerivAt
    have hsin : HasDerivAt Real.sin (Real.cos x) x := by
      have h := (differentiable_sin x).hasDerivAt
      rwa [Real.deriv_sin] at h
    have hcos : HasDerivAt Real.cos (-Real.sin x) x := by
      have h := (differentiable_cos x).hasDerivAt
      rwa [Real.deriv_cos] at h
    have hprod := (h1.mul hsin).sub (h2.mul hcos)
    have hval : deriv (deriv (niven_F a b n)) x * Real.sin x
        + deriv (niven_F a b n) x * Real.cos x
        - (deriv (niven_F a b n) x * Real.cos x
            + niven_F a b n x * (- Real.sin x))
        = niven_f a b n x * Real.sin x := by
      rw [hF'' x]
      simp only [niven_F]
      linear_combination (Real.sin x) * (htele x)
    rw [hval] at hprod
    exact hprod
  have hfef : deriv (fun z => deriv (niven_F a b n) z * Real.sin z
        - niven_F a b n z * Real.cos z)
      = (fun x => niven_f a b n x * Real.sin x) := funext fun y => (hg y).deriv
  have hint : IntervalIntegrable
      (deriv (fun z => deriv (niven_F a b n) z * Real.sin z
        - niven_F a b n z * Real.cos z))
      MeasureTheory.volume 0 Real.pi := by
    rw [hfef]
    exact hcont.intervalIntegrable _ _
  rw [← hfef]
  rw [intervalIntegral.integral_deriv_eq_sub
    (fun x _ => (hg x).differentiableAt) hint]
  -- FIX 6: no `dsimp only` needed; the goal is already beta-reduced
  rw [Real.sin_pi, Real.cos_pi, Real.sin_zero, Real.cos_zero]
  ring


/-- **Step 5.** The integral is strictly positive and bounded by `(π a)^n / n!`. -/
theorem niven_integral_bounds (a b : ℤ) (n : ℕ) (ha : 0 < a) (hb : 0 < b)
(hπ : (a : ℝ) = (b : ℝ) * Real.pi) (hn : 0 < n) :
0 < ∫ x in (0 : ℝ)..Real.pi, niven_f a b n x * Real.sin x ∧
∫ x in (0 : ℝ)..Real.pi, niven_f a b n x * Real.sin x
< (Real.pi * (a : ℝ)) ^ n / (n.factorial : ℝ) := by
  -- bridges and basic facts
  have hfunf : niven_f a b n = fun x => x ^ n * ((a : ℝ) - (b : ℝ) * x) ^ n / (n.factorial : ℝ) := rfl
  have hbR : (0:ℝ) < (b:ℝ) := by exact_mod_cast hb
  have hnf : (0:ℝ) < (n.factorial : ℝ) := by exact_mod_cast (Nat.factorial_pos n)
  have hsubf : ∀ x : ℝ, (a : ℝ) - (b : ℝ) * x = (b : ℝ) * (Real.pi - x) := by
    intro x
    rw [hπ]
    ring
  have hcont : Continuous (fun y => niven_f a b n y * Real.sin y) := by
    rw [hfunf]
    continuity
  have hint : ∀ x y : ℝ, IntervalIntegrable (fun y => niven_f a b n y * Real.sin y)
      MeasureTheory.volume x y := fun x y => hcont.intervalIntegrable x y
  have hconstI : ∀ (c : ℝ) (x y : ℝ), IntervalIntegrable (fun _ : ℝ => c) MeasureTheory.volume x y :=
    fun c x y => continuous_const.intervalIntegrable x y
  -- pointwise nonnegativity riders on [0, π]
  have hsinnn : ∀ x ∈ Set.Icc (0 : ℝ) Real.pi, (0:ℝ) ≤ Real.sin x := by
    intro x hx
    by_cases h0 : x = 0
    · rw [h0, Real.sin_zero]
    · by_cases hπ' : x = Real.pi
      · rw [hπ', Real.sin_pi]
      · exact le_of_lt (sin_pos_of_pos_of_lt_pi
          (lt_of_le_of_ne hx.1 (fun h => h0 h.symm)) (lt_of_le_of_ne hx.2 hπ'))
  have hfnn : ∀ x ∈ Set.Icc (0 : ℝ) Real.pi, (0:ℝ) ≤ niven_f a b n x := by
    intro x hx
    rw [hfunf]
    simp
    rw [hsubf x]
    have h1 : (0:ℝ) ≤ x ^ n := pow_nonneg hx.1 n
    have h2 : (0:ℝ) ≤ ((b:ℝ) * (Real.pi - x)) ^ n :=
      pow_nonneg (by nlinarith [Real.pi_pos, hbR, hx.2]) n
    exact div_nonneg (mul_nonneg h1 h2) (by positivity)
  -- Phase 1: positivity via the three-piece split
  have hq : (0:ℝ) < Real.pi/4 := div_pos Real.pi_pos (by norm_num)
  have hp2 : (0:ℝ) < Real.pi/2 := div_pos Real.pi_pos (by norm_num)
  have hcpos : 0 < (b:ℝ)^n * ((Real.pi/4)^n * (Real.pi/2)^n) * Real.sin (Real.pi/4)
      / (n.factorial : ℝ) := by
    have h4 : 0 < Real.sin (Real.pi/4) :=
      sin_pos_of_pos_of_lt_pi hq (by nlinarith [Real.pi_pos])
    exact div_pos (mul_pos (mul_pos (pow_pos hbR n)
      (mul_pos (pow_pos hq n) (pow_pos hp2 n))) h4) hnf
  have hdivmono : ∀ a₀ b₀ : ℝ, a₀ ≤ b₀ →
       a₀ / (n.factorial : ℝ) ≤ b₀ / (n.factorial : ℝ) := by
     intro a₀ b₀ hle
     rw [div_eq_mul_inv, div_eq_mul_inv]
     exact mul_le_mul_of_nonneg_right hle (le_of_lt (inv_pos.2 hnf))
  have hmid : ∀ x ∈ Set.Icc (Real.pi/4) (Real.pi/2),
      (b:ℝ)^n * ((Real.pi/4)^n * (Real.pi/2)^n) * Real.sin (Real.pi/4) / (n.factorial : ℝ)
        ≤ niven_f a b n x * Real.sin x := by
    intro x hx
    have hx1 : Real.pi/4 ≤ x := hx.1
    have hx2 : x ≤ Real.pi/2 := hx.2
    have hpx : Real.pi/2 ≤ Real.pi - x := by nlinarith [Real.pi_pos, hx2]
    have hxn : (Real.pi/4)^n ≤ x ^ n := pow_le_pow_left₀ (le_of_lt hq) hx1 n
    have hpxn : (Real.pi/2)^n ≤ (Real.pi - x)^n := pow_le_pow_left₀ (le_of_lt hp2) hpx n
    have hsin : Real.sin (Real.pi/4) ≤ Real.sin x :=
      sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [hq, Real.pi_pos]) hx2 hx1
    have hx0 : (0:ℝ) ≤ x := le_trans (le_of_lt hq) hx1
    have hpx0 : (0:ℝ) ≤ Real.pi - x := by nlinarith [Real.pi_pos, hx2]
    have hbn : (0:ℝ) ≤ (b:ℝ)^n := pow_nonneg (le_of_lt hbR) n
    have hs4 : (0:ℝ) ≤ Real.sin (Real.pi/4) :=
      le_of_lt (sin_pos_of_pos_of_lt_pi hq (by nlinarith [Real.pi_pos]))
    have hpr : (Real.pi/4)^n * (Real.pi/2)^n ≤ x^n * (Real.pi - x)^n :=
      mul_le_mul hxn hpxn (pow_nonneg (le_of_lt hp2) n) (pow_nonneg hx0 n)
    have hring : (b:ℝ)^n * (x^n * (Real.pi - x)^n)
        = x^n * ((b:ℝ)^n * (Real.pi - x)^n) := by ring
    rw [hfunf]
    simp only []
    rw [hsubf x, mul_pow, div_mul_eq_mul_div]
    refine hdivmono _ _ ?_
    calc (b:ℝ)^n * ((Real.pi/4)^n * (Real.pi/2)^n) * Real.sin (Real.pi/4)
       ≤ (b:ℝ)^n * (x^n * (Real.pi - x)^n) * Real.sin (Real.pi/4) :=
         mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpr hbn) hs4
     _ ≤ x^n * ((b:ℝ)^n * (Real.pi - x)^n) * Real.sin x := by
         rw [hring]
         exact mul_le_mul_of_nonneg_left hsin
           (mul_nonneg (pow_nonneg hx0 n)
             (mul_nonneg hbn (pow_nonneg hpx0 n)))
  have hsplit : ∫ y in (0:ℝ)..Real.pi, niven_f a b n y * Real.sin y
      = (∫ y in (0:ℝ)..Real.pi/4, niven_f a b n y * Real.sin y)
        + (∫ y in Real.pi/4..Real.pi/2, niven_f a b n y * Real.sin y)
        + ∫ y in Real.pi/2..Real.pi, niven_f a b n y * Real.sin y := by
    rw [(intervalIntegral.integral_add_adjacent_intervals
        (hint 0 (Real.pi/2)) (hint (Real.pi/2) Real.pi)).symm,
      (intervalIntegral.integral_add_adjacent_intervals
        (hint 0 (Real.pi/4)) (hint (Real.pi/4) (Real.pi/2))).symm]
  have hmidint : (Real.pi/4) * ((b:ℝ)^n * ((Real.pi/4)^n * (Real.pi/2)^n)
      * Real.sin (Real.pi/4) / (n.factorial : ℝ))
      ≤ ∫ y in Real.pi/4..Real.pi/2, niven_f a b n y * Real.sin y := by
    have h1 : ∫ y in Real.pi/4..Real.pi/2, (fun _ : ℝ => (b:ℝ)^n
        * ((Real.pi/4)^n * (Real.pi/2)^n) * Real.sin (Real.pi/4) / (n.factorial : ℝ)) y
        ≤ ∫ y in Real.pi/4..Real.pi/2, niven_f a b n y * Real.sin y :=
      intervalIntegral.integral_mono_on (le_of_lt (by nlinarith [Real.pi_pos] :
        Real.pi/4 < Real.pi/2)) (hconstI _ (Real.pi/4) (Real.pi/2))
        (hint (Real.pi/4) (Real.pi/2)) (fun x hx => hmid x hx)
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show Real.pi/2 - Real.pi/4 = Real.pi/4 from by ring] at h1
    exact h1
  have hfl1 : (0:ℝ) ≤ ∫ y in (0:ℝ)..Real.pi/4, niven_f a b n y * Real.sin y := by
    have h1 : ∫ y in (0:ℝ)..Real.pi/4, (fun _ : ℝ => (0:ℝ)) y
        ≤ ∫ y in (0:ℝ)..Real.pi/4, niven_f a b n y * Real.sin y :=
      intervalIntegral.integral_mono_on (le_of_lt hq)
        (hconstI 0 0 (Real.pi/4)) (hint 0 (Real.pi/4))
        (fun x hx => mul_nonneg (hfnn x ⟨hx.1, by nlinarith [Real.pi_pos, le_of_lt hq, hx.2]⟩)
          (hsinnn x ⟨hx.1, by nlinarith [Real.pi_pos, le_of_lt hq, hx.2]⟩))
    simpa using h1
  have hfl3 : (0:ℝ) ≤ ∫ y in Real.pi/2..Real.pi, niven_f a b n y * Real.sin y := by
    have h1 : ∫ y in Real.pi/2..Real.pi, (fun _ : ℝ => (0:ℝ)) y
        ≤ ∫ y in Real.pi/2..Real.pi, niven_f a b n y * Real.sin y :=
      intervalIntegral.integral_mono_on (le_of_lt (by nlinarith [Real.pi_pos] :
        Real.pi/2 < Real.pi)) (hconstI 0 (Real.pi/2) Real.pi)
        (hint (Real.pi/2) Real.pi)
        (fun x hx => mul_nonneg (hfnn x ⟨by nlinarith [Real.pi_pos, le_of_lt hp2, hx.1], hx.2⟩)
          (hsinnn x ⟨by nlinarith [Real.pi_pos, le_of_lt hp2, hx.1], hx.2⟩))
    simpa using h1
  constructor
  · have hs : (0:ℝ) < (Real.pi/4) * ((b:ℝ)^n * ((Real.pi/4)^n * (Real.pi/2)^n)
        * Real.sin (Real.pi/4) / (n.factorial : ℝ)) := mul_pos hq hcpos
    calc (0:ℝ)
        < (Real.pi/4) * ((b:ℝ)^n * ((Real.pi/4)^n * (Real.pi/2)^n)
            * Real.sin (Real.pi/4) / (n.factorial : ℝ)) := hs
      _ ≤ (∫ y in (0:ℝ)..Real.pi/4, niven_f a b n y * Real.sin y)
          + (∫ y in Real.pi/4..Real.pi/2, niven_f a b n y * Real.sin y)
          + ∫ y in Real.pi/2..Real.pi, niven_f a b n y * Real.sin y := by
          have h2 := add_le_add (add_le_add hfl1 hmidint) hfl3
          simpa only [zero_add, add_zero] using h2
      _ = ∫ y in (0:ℝ)..Real.pi, niven_f a b n y * Real.sin y := hsplit.symm
  · -- Phase 2: upper bound
    have hfub : ∀ x ∈ Set.Icc (0 : ℝ) Real.pi, niven_f a b n x * Real.sin x
        ≤ (b:ℝ)^n * (Real.pi^2/4)^n / (n.factorial : ℝ) := by
      intro x hx
      have hx1 : (0:ℝ) ≤ x := hx.1
      have hx2 : x ≤ Real.pi := hx.2
      have hpx : (0:ℝ) ≤ Real.pi - x := by nlinarith [Real.pi_pos, hx2]
      have hpxx : (0:ℝ) ≤ x * (Real.pi - x) := mul_nonneg hx1 hpx
      have hparab : x * (Real.pi - x) ≤ Real.pi^2/4 := by
        nlinarith [sq_nonneg (x - Real.pi/2), Real.pi_pos]
      have hpp : (x * (Real.pi - x))^n ≤ (Real.pi^2/4)^n :=
        pow_le_pow_left₀ hpxx hparab n
      have hbn : (0:ℝ) ≤ (b:ℝ)^n := pow_nonneg (le_of_lt hbR) n
      have hsin1 : Real.sin x ≤ 1 := sin_le_one x
      rw [hfunf]
      simp only []
      rw [hsubf x]
      have heq : x ^ n * ((b:ℝ) * (Real.pi - x))^n / (n.factorial : ℝ) * Real.sin x
          = (b:ℝ)^n * (x * (Real.pi - x))^n / (n.factorial : ℝ) * Real.sin x := by
          rw [mul_pow, mul_pow, mul_left_comm]
      rw [heq]
      have h1 : (b:ℝ)^n * (x * (Real.pi - x))^n / (n.factorial : ℝ) * Real.sin x
          ≤ (b:ℝ)^n * (x * (Real.pi - x))^n / (n.factorial : ℝ) :=by
        have h1' := mul_le_mul_of_nonneg_left hsin1
          (div_nonneg (mul_nonneg hbn (pow_nonneg hpxx n)) (le_of_lt hnf))
        rwa [mul_one] at h1'
      have h2 : (b:ℝ)^n * (x * (Real.pi - x))^n / (n.factorial : ℝ)
          ≤ (b:ℝ)^n * (Real.pi^2/4)^n / (n.factorial : ℝ) :=
        hdivmono _ _ (mul_le_mul_of_nonneg_left hpp hbn)
      exact le_trans h1 h2
    have hintub : ∫ y in (0:ℝ)..Real.pi, niven_f a b n y * Real.sin y
        ≤ Real.pi * ((b:ℝ)^n * (Real.pi^2/4)^n / (n.factorial : ℝ)) := by
      have h1 := intervalIntegral.integral_mono_on Real.pi_pos.le
        (hint 0 Real.pi) (hconstI _ 0 Real.pi) hfub
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
      exact h1
    have h4n : Real.pi < (4:ℝ)^n := by
     have h4 : (4:ℝ) ≤ (4:ℝ)^n := by
       have h := Nat.pow_le_pow_right (by omega : (1:ℕ) ≤ 4) (by omega : (1:ℕ) ≤ n)
       exact_mod_cast h
     exact lt_of_lt_of_le Real.pi_lt_four h4
    have hfin : Real.pi * ((b:ℝ)^n * (Real.pi^2/4)^n / (n.factorial : ℝ))
        < (Real.pi * (a:ℝ))^n / (n.factorial : ℝ) := by
      have hb : (0:ℝ) < (b:ℝ)^n := pow_pos hbR n
      have hP : (0:ℝ) < Real.pi^(2*n) := by positivity
      have hQ : (0:ℝ) < (4:ℝ)^n := by positivity
      have hR : (Real.pi * (a:ℝ))^n = (b:ℝ)^n * Real.pi^(2*n) := by
        rw [hπ, mul_pow, mul_pow, ← Nat.mul_comm, pow_mul]
        ring
      have hL : Real.pi * ((b:ℝ)^n * (Real.pi^2/4)^n / (n.factorial : ℝ))
          = (b:ℝ)^n * Real.pi^(2*n) * Real.pi / ((4:ℝ)^n * (n.factorial : ℝ)) := by
        rw [div_pow, ← pow_mul]
        field_simp
      rw [hL, hR, div_lt_iff₀ (mul_pos hQ hnf), div_mul_eq_mul_div,
        lt_div_iff₀ hnf, mul_assoc]
      exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right h4n hnf)
        (mul_pos hb hP)
    exact lt_of_le_of_lt hintub hfin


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
