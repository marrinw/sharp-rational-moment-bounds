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

**The Lean proof of the upper bound in Theorem 1.1 is conditional.** The [final reduction](lean/Moments/Omitted.lean) proves the result from the hypotheses in ``LocalTasks`` and a sublinear cutoff tending to infinity. Sections 3–6 give the paper proofs of the remaining inputs, including interpolation height and valuation estimates, cycle counting, the general finite difference construction, the rank argument and the local lifts. Section 9 details the correspondence between the paper and Lean.

| Result | Lean entry points |
|---|---|
| Uniform lower bound and real logarithm conditions | [Exponent](lean/Moments/Exponent.lean), [Logarithms](lean/Moments/Logarithms.lean) |
| Exact value group for $u\ge9$ and $m=0$ | [Exact](lean/Moments/Exact.lean) |
| Rational interpolation and prescribed $J/Q$ | [Interpolation](lean/Moments/Interpolation.lean), [Ratio](lean/Moments/Ratio.lean) |
| All 23 finite systems and rescaling | [Short](lean/Moments/Short.lean), [Rescale](lean/Moments/Rescale.lean) |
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

- ``make proofs`` builds the project and checks the [axiom report](lean/audit.log) for all 66 declarations listed in [audit.lean](lean/audit.lean). The allowed dependencies are ``propext``, ``Classical.choice`` and ``Quot.sound``.
- ``make verify`` reruns the [finite checks](verify/checks.log) and [six constructions](verify/construct.log). To reproduce just the smallest example, run ``python3 -B verify/construct.py 3``.
- ``make paper`` builds [paper/main.pdf](paper/main.pdf) from the TeX source and bibliography.
- Optionally, ``make certificates`` regenerates ``Short.lean`` and ``Example.lean``. Run ``make proofs`` again to check the generated witnesses in Lean.
