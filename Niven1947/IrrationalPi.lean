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

/-!
# Niven's 1947 proof that π is irrational

A translation of Ivan Niven's one-page proof, "A simple proof that π is
irrational", Bull. Amer. Math. Soc. **53** (1947), 509.

Assume `π = a / b` with positive integers `a`, `b`, and follow the paper:

1. `niven_f` — the auxiliary polynomial `f(x) = xⁿ(a − b x)ⁿ / n!`
2. `niven_F` — the auxiliary function `F(x) = Σₖ (−1)ᵏ f⁽²ᵏ⁾(x)`
3. `niven_integral_eq` — `∫₀^π f(x) sin x dx = F(π) + F(0)`
4. `niven_F_add_int` — `F(π) + F(0)` is an integer
5. `niven_integral_bounds` — `0 < ∫₀^π f(x) sin x dx < πⁿ aⁿ / n!`
6. `niven_integral_small` — for `a` fixed, `πⁿ aⁿ / n!` becomes smaller than 1 for large `n`.


Together these contradict `π = a / b` for `n` large, since the integral is
then a positive integer smaller than 1. The roadmap below is stated as
`sorry`-ed lemmas; `niven_pi_irrational` is the final theorem.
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

#check @add_pow
#check @mul_pow
#check @iteratedDeriv
#check @iteratedDeriv_zero
#check @iteratedDeriv_succ

/-- **Step 4a.** Binomial expansion of `f`. -/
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

/-- **Step 4b.** Every `f⁽ᵏ⁾(0)` is an integer. -/
private theorem niven_iteratedDeriv_zero_is_int (a b : ℤ) (n k : ℕ) :
    ∃ m : ℤ, iteratedDeriv k (niven_f a b n) 0 = (m : ℝ) := by
  sorry

/-- **Step 4c.** Symmetry: `f⁽ᵏ⁾(π) = (−1)ᵏ f⁽ᵏ⁾(0)`. -/
private theorem niven_iteratedDeriv_pi (a b : ℤ) (n k : ℕ)
    (hπ : (a : ℝ) = (b : ℝ) * Real.pi) :
    ∃ m : ℤ, iteratedDeriv k (niven_f a b n) Real.pi = (m : ℝ) := by
  sorry

/-- **Step 4.** `F(π) + F(0)` is an integer: each `f⁽ᵏ⁾(0)` and `f⁽ᵏ⁾(π)` is an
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
