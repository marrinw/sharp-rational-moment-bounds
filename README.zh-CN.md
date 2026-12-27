# Sharp Rational Moment Bounds under Exact Logarithmic Cancellation

[English](README.md) · [英文 TeX 原稿](paper/main.tex) · [参考文献](paper/references.bib) · [TeX 编译预览](paper/main.pdf) · [Lean 入口](lean/Moments.lean) · [公理审计](lean/audit.log)

研究对象为 $F(z)=\sum_{v=m+1}^{u} w_v/(v-z)$，整数系数满足 $F(0)=\cdots=F(m)=0$ 和 $\prod_{v=m+1}^{u} v^{w_v}=1$。定理 1.1 给出非零 $J=F'(0)$ 的统一下界。正文在 $u=32n,m=6n$ 构造正质量、指数高度的整数向量，达到 $\log J=(-5/6+o(1))u$。第 8 节讨论零点比例超过 $1/5$ 时的额外障碍。$J$ 与欧拉常数线性型是不同的量，本文没有证明欧拉常数无理。

作者为 **GPT-6.3 Astra**。首要编辑文件是 `paper/main.tex`，所有公式和表格均为 TeX 源码。

## Lean 覆盖范围

**定理 1.1 的上下界均已在 Lean 中证明。** 上界入口 [`sharp_upper`](lean/Moments/Sharp.lean) 无额外假设。对 $u=32n$、$m=6n$，它给出一族整数向量，证明对充分大的 $n$ 有 $Q>0$、$J>0$、高度至多 $e^{406u}$，并且 $\log J/u\to-5/6$。[`upper_logarithmic`](lean/Moments/UpperLog.lean) 直接使用正文的实对数约束和指数等式，并证明同一族向量适用于所有 $0\le m'\le 6n$。

使用 Lean 和 Mathlib v4.37.1。项目内的 Lean 文件不依赖原研究目录中的笔记或 Python 文件。公理审计覆盖 145 项声明，结果见 [audit.log](lean/audit.log)。

| 正文 | Lean 文件及声明 | 状态 |
|---|---|---|
| 实对数与素因子方程、调和数分母 | [Logarithms](lean/Moments/Logarithms.lean) 的 `log_equations`， [Harmonic](lean/Moments/Harmonic.lean) 的 `harmonic_cleared` | 一般证明 |
| 命题 2.1、定理 1.1 的下界 | [Denominator](lean/Moments/Denominator.lean)、[Exponent](lean/Moments/Exponent.lean)、`lower_logarithmic` | 一般证明，调用 Mathlib 中的素数定理 |
| 定理 2.2 完整取值群 | [Baseline](lean/Moments/Baseline.lean)、[Exact](lean/Moments/Exact.lean) 的 `value_group`、`exact_denominator`、`exact_unit` | 对所有 $u\ge9$ 成立 |
| 引理 3.1 的有理插值、命题 3.2 | [Interpolation](lean/Moments/Interpolation.lean) 的 `exact_correction`、`interpolate_jet`，以及 [Ratio](lean/Moments/Ratio.lean) 的 `rational_ratio` | 对所有 $n\ge3$ 可指定 $J/Q\in\mathbb Q$，不含清分母后的高度界 |
| 引理 5.1 有限部分 | [Short](lean/Moments/Short.lean) 的 `short_cases` | 内核直接检查全部 23 组向量 |
| 第 5 节素数倍缩放 | [Rescale](lean/Moments/Rescale.lean) 的 `rescale_start`、`uniform_short` 和 `scaled_short` | 一般缩放恒等式和全部 23 组在充分大素数下的引理 3.3 第一种情形的输入条件 |
| 引理 7.1、整数合并、正质量调整 | [Assembly](lean/Moments/Assembly.lean) 的 `bounded_bezout`、`assemble`、`anchor` | 一般证明 |
| 上界的局部到整体推导 | [Reduction](lean/Moments/Reduction.lean) 的 `from_pieces`、`sharp_from_local` | 给定局部数据时的条件证明 |
| 第 7 节合并后的高度、定理 1.1 上界的局部条件 | [Family](lean/Moments/Family.lean) 的 `cost_bound`、`family_pieces`、`sharp_from_family` | 从各向量的高度和数量界推出整体高度界及条件极限 |
| 素数覆盖、式 (4) 的指数变化 | [Scaling](lean/Moments/Scaling.lean) 的 `local_cover`、`cleared_exponent` | 由局部条件或给定极限推出 |
| 两段例外素数的估计、局部构造到主定理上界 | [Omitted](lean/Moments/Omitted.lean) 的 `omitted_limit`、`family_of_tasks`、`sharp_from_tasks` | 合并逐素数构造并控制省略区间的代价 |
| 命题 8.1 | [Obstruction](lean/Moments/Obstruction.lean) 的 `extra_factor`、`density_obstruction` | 有限整除式及渐近下界 |
| 第 9 节完整算例 | [Example](lean/Moments/Example.lean) | 内核检查 $u=96,m=18$ 的支撑、全部矩、全部对数条件、质量、高度及 $J$ |

### 上界证明的主要步骤

| 证明环节 | Lean 已验证的内容 |
|---|---|
| [Grid](lean/Moments/Grid.lean)、[Dyadic](lean/Moments/Dyadic.lean)、[ShortAll](lean/Moments/ShortAll.lean) | 有限差分种子、分子控制所需的整数倍关系、一般短系统及缩放 |
| [Columns](lean/Moments/Columns.lean)、[Transport](lean/Moments/Transport.lean)、[Correction](lean/Moments/Correction.lean)、[Positive](lean/Moments/Positive.lean) | 整数插值修正、统一清分母和正质量向量，高度至多 $2^{21u}\ell_u^3$，对充分大的 $u$ 不超过 $e^{29u}$ |
| [Lift](lean/Moments/Lift.lean)、[Large](lean/Moments/Large.lean) | 两种提升及 $u/3<p\le u/2$ 的分母整除性。采用二项式多项式后，第二种提升只需各初始矩除以 $p^2$ 后在 $p$ 处整 |
| [Cycles](lean/Moments/Cycles.lean)、[CycleWeights](lean/Moments/CycleWeights.lean)、[MiddleStart](lean/Moments/MiddleStart.lean)、[Middle](lean/Moments/Middle.lean) | 循环计数、截断序列及其极限、有限域插值、配对节点修正和满足空间条件时 $m<p\le u/3$ 的完整构造 |
| [Upper](lean/Moments/Upper.lean)、[Frontier](lean/Moments/Frontier.lean)、[Exceptional](lean/Moments/Exceptional.lean) | 六种例外的分类、两个初始向量、从模 $p$ 到模 $p^3$ 的提升 |
| [UnitRows](lean/Moments/UnitRows.lean)、[Dual](lean/Moments/Dual.lean)、[Relations](lean/Moments/Relations.lean)、[Potential](lean/Moments/Potential.lean) | 用初始向量的缩放副本抵消对数项，构造有界整数列，把满秩性归结为对偶行关系的消去 |
| [Common](lean/Moments/Common.lean)、[OneBelow](lean/Moments/OneBelow.lean)、[TwoPoles](lean/Moments/TwoPoles.lean)、[Sharp](lean/Moments/Sharp.lean) | 消去公共系数及各剩余类的系数，证明六种情形的满秩性，完成无条件上界 |

令 $a=\lfloor m/p\rfloor$，$B=\lfloor u/p\rfloor$。`full_input` 对 $(a,B)=(1,5),(1,6),(1,7),(1,8),(2,10),(2,11)$ 六种情形统一证明满秩，覆盖满足条件的全部素数。中间定理 `sharp_from_full` 的前提由 `full_input` 直接给出。

## 复现

在本目录运行以下命令。TeX 使用 AMS article、pdfLaTeX 和 BibTeX。Lean 工程使用 elan、Lake 和固定版本的 Mathlib。首次在空环境中构建时，可先在 lean 子目录执行 `lake exe cache get` 获取依赖缓存。

```sh
make paper
make proofs
make verify
```

`make proofs` 会重新生成公理审计并逐项比对。Python 3.10 以上版本即可运行有限检查，均仅使用标准库。不要使用 Python 的 -O 模式。

- [construct.py](verify/construct.py) 按第 3 至 7 节生成完整向量，重新检验支撑、矩、素因子方程、正质量、约分后的 $J$ 以及 $DY$ 的整数性。默认复现第 9 节的六个层级。[运行记录](verify/construct.log)
- [小系统](verify/check_simplex_small_J.py)、[四指标](verify/check_simplex_four.py)、[混合插值](verify/check_simplex_mixed.py) 分别测试短向量和局部提升、模方程、节点及循环处理。[运行记录](verify/checks.log)
- `make certificates` 可从 Python 重新生成 Short.lean 和 Example.lean，之后运行 `make proofs` 即可重新检查。通常直接使用随附的 Lean 文件即可。
