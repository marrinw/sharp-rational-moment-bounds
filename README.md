# Sharp Rational Moment Bounds under Exact Logarithmic Cancellation

**GPT-6.3 Astra**

[LaTeX source](paper/main.tex) · [Read the paper](paper/main.pdf) · [Bibliography](paper/references.bib) · [Lean proofs](lean/Moments.lean) · [中文说明与验证范围](README.zh-CN.md)

For integers $w_v$ supported on $m<v\le u$, consider

```math
F(z) = \sum_{v=m+1}^{u} \frac{w_v}{v-z}, \qquad F(0) = \cdots = F(m) = 0, \qquad \prod_{v=m+1}^{u} v^{w_v} = 1.
```

How small can a nonzero $J=F'(0)$ be? The paper proves a uniform lower bound and constructs matching examples for $u=32n$ and $m=6n$. The sharp exponential scale is $\exp((-5/6+o(1))u)$. The examples have positive total mass and $\sum_v |w_v|\le\exp(O(u))$. The paper also determines the entire value group for $m=0$ and gives an obstruction when the limiting ratio $m/u$ exceeds $1/5$.

The connection to Euler's constant is discussed in Section 1.1. The estimates on $J$ leave the irrationality of Euler's constant open.

## Scope of the formalization

**Both bounds in Theorem 1.1 are proved in Lean.** The lower bound is [`lower_logarithmic`](lean/Moments/Logarithms.lean). For the upper bound, [`sharp_upper`](lean/Moments/Sharp.lean) constructs a family with positive mass, positive derivative, height at most $e^{406u}$ for all sufficiently large $n$, and $\log J/u\to-5/6$. The theorem [`upper_logarithmic`](lean/Moments/UpperLog.lean) gives the real logarithm equation and the exponential formula from the paper, with the same weights for every moment cutoff up to $6n$.

The proof includes the six exceptional ranges of Section 6. [`full_input`](lean/Moments/Sharp.lean) proves full rank over the prime field by eliminating the coefficients of a dual relation. The formalization cancels the logarithm profile with a rescaled copy of the starting vector, lifts the corrected rows modulo $p^3$, and restores the exact moments by integer interpolation.

| Result | Lean entry points |
|---|---|
| Uniform lower bound and real logarithm conditions | [Exponent](lean/Moments/Exponent.lean), [Logarithms](lean/Moments/Logarithms.lean) |
| Exact value group for $u\ge9$ and $m=0$ | [Exact](lean/Moments/Exact.lean) |
| Rational interpolation and prescribed $J/Q$ | [Interpolation](lean/Moments/Interpolation.lean), [Ratio](lean/Moments/Ratio.lean) |
| Finite differences, seed, and positive mass with height control | [Grid](lean/Moments/Grid.lean), [Dyadic](lean/Moments/Dyadic.lean), [Positive](lean/Moments/Positive.lean) |
| Integer interpolation and both local lifts | [Columns](lean/Moments/Columns.lean), [Transport](lean/Moments/Transport.lean), [Correction](lean/Moments/Correction.lean), [Lift](lean/Moments/Lift.lean) |
| Cycle count, paired nodes, and primes above $m$ | [Cycles](lean/Moments/Cycles.lean), [CycleWeights](lean/Moments/CycleWeights.lean), [Middle](lean/Moments/Middle.lean), [Large](lean/Moments/Large.lean) |
| All 23 finite systems and rescaling | [Short](lean/Moments/Short.lean), [Rescale](lean/Moments/Rescale.lean), [ShortAll](lean/Moments/ShortAll.lean) |
| Exceptional systems, dual relations and rank | [Exceptional](lean/Moments/Exceptional.lean), [Dual](lean/Moments/Dual.lean), [Potential](lean/Moments/Potential.lean), [OneBelow](lean/Moments/OneBelow.lean), [TwoPoles](lean/Moments/TwoPoles.lean) |
| Bounded Bézout coefficients, positive mass and height estimates | [Assembly](lean/Moments/Assembly.lean), [Reduction](lean/Moments/Reduction.lean), [Family](lean/Moments/Family.lean) |
| Density obstruction and a complete example at $u=96$, $m=18$ | [Obstruction](lean/Moments/Obstruction.lean), [Example](lean/Moments/Example.lean) |

## Reproduce the results

Run the commands from the repository root. The Lean project pins Lean and Mathlib to v4.37.1. Install [elan](https://github.com/leanprover/elan), Git and Make. The arithmetic checks use only the Python 3.10+ standard library. Building the paper requires pdfLaTeX, BibTeX and the AMS packages.

```sh
(cd lean && lake exe cache get)
make proofs
make verify
make paper
```

- ``make proofs`` builds the project and checks the [axiom report](lean/audit.log) for all 145 declarations listed in [audit.lean](lean/audit.lean). The allowed dependencies are ``propext``, ``Classical.choice`` and ``Quot.sound``.
- ``make verify`` reruns the [finite checks](verify/checks.log) and [six constructions](verify/construct.log). To reproduce just the smallest example, run ``python3 -B verify/construct.py 3``.
- ``make paper`` builds [paper/main.pdf](paper/main.pdf) from the TeX source and bibliography.
- Optionally, ``make certificates`` regenerates ``Short.lean`` and ``Example.lean``. Run ``make proofs`` again to check the generated witnesses in Lean.
