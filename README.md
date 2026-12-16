# lean-translations

A library of famous math papers translated into Lean 4 / Mathlib — one
formalisation per paper, following the original argument as closely as
possible.

## Contents

- `Niven1947/` — Ivan Niven, *A simple proof that π is irrational*,
  Bull. Amer. Math. Soc. **53** (1947), 509.
  Entry point: `Niven1947/IrrationalPi.lean`, with the main statement

  ```lean
  theorem niven_pi_irrational : Irrational Real.pi
  ```

  and the proof roadmap laid out as `sorry`-ed lemmas following the paper:
  the auxiliary polynomial `f(x) = xⁿ(a − b x)ⁿ / n!`, the auxiliary function
  `F(x) = Σₖ (−1)ᵏ f⁽²ᵏ⁾(x)`, the identity `∫₀^π f·sin = F(π) + F(0)`,
  integrality of `F(π) + F(0)`, and the bound `0 < ∫₀^π f·sin < πⁿaⁿ/n!`.

## Building

The project is pinned to the Lean toolchain `leanprover/lean4:v4.36.0-rc2`
(see `lean-toolchain`) with Mathlib at `v4.36.0-rc2`. With
[elan](https://github.com/leanprover/elan) installed, the toolchain is
selected automatically inside the project directory.

```sh
lake exe cache get   # download prebuilt Mathlib oleans — do this first
lake build
```

Skipping `lake exe cache get` makes `lake build` compile all of Mathlib from
source, which takes hours; the cache step reduces it to minutes.
