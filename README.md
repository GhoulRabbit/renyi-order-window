# The exact Rényi-order window for phase-invariant light

Zirun Nie · Qiuzhen College, Tsinghua University · v2.0 · 19 December 2026

[Article page](https://ghoulrabbit.github.io/renyi-order-window/) · [Paper, 19 pages](paper.pdf) · [TeX source](paper.tex) · [How to cite](CITATION.cff)

## Admissible Rényi orders at low photon number

How does a small mean photon number change the admissible Rényi orders?

A source can be arbitrarily close to vacuum in trace norm while its absolute Wigner mass diverges. A small mean photon number changes the answer. For any fixed order a, the bound holds for every phase-invariant state of sufficiently small mean exactly when 0 < a ≤ 2/3.

## Husimi entropy bounds for Wigner negativity

When does Husimi entropy bound Wigner negativity for all phase-invariant single-mode states?

Without an energy restriction the exact order interval is [a∗, 1/2]. Its lower endpoint a∗ = 0.288703377115638… comes from one photon. The theorem allows unbounded photon number and classifies equality whenever the comparator is finite.

[Christos N. Gagatsos, Conjecture 1 and Section VII, question (iv)](https://arxiv.org/abs/2611.30969) asks about Wigner negativity and the vacuum-subtracted heterodyne entropy. The global result answers the order question in the phase-invariant class. The order-1/2 conjecture for arbitrary single-mode states remains outside its scope.

## Sharp photon costs in several modes

What is the sharp photon cost in several modes?

Let 1/2 < a < 1. In d modes, a nondecreasing photon cost gives a local bound if and only if it eventually dominates a positive multiple of n raised to the critical exponent. At the threshold even the weak tail budget suffices. If the growth condition fails, rank-two states violate the bound at arbitrarily small strong cost.

| Symmetry or restriction | Critical exponent |
| --- | --- |
| Common phase rotation, or any fixed vector of positive frequencies | ad / (2(1−a)) |
| No coherence between vacuum and its orthogonal complement | ad / (1−a) |

[Theorems 1.1 and 1.2](paper.pdf#page=2) · [Sharp costs](paper.pdf#page=8) · [Rank-two witnesses](paper.pdf#page=13) · [Phase subgroups](paper.pdf#page=16)

## 单模相位不变态的 Rényi 熵与 Wigner 负性

单模相位不变态的 Husimi Rényi 熵在哪些阶数控制 Wigner 负性？

允许光子数无界时，全局区间为 [a∗, 1/2]，下端点由单光子态决定，约为 0.288703。若要求平均光子数充分小，精确区间变为 (0, 2/3]。在多模情形，保留共同相位对称性和仅消除真空与激发态间的相干性，对光子数尾部的要求相差一倍指数。

## Checks and scope

Run both scripts in this directory with Python 3 and NumPy. The first encloses all comparisons for levels 2 through 63 and checks the constants for the infinite tail. The second encloses the single-photon root.

```sh
python verify_orders.py
python verify_threshold.py
```

[Finite comparison code](verify_orders.py) · [Root enclosure](verify_threshold.py) · [Recorded output](verification.txt)

The [Lean library](lean/README.md) verifies 38 statements, including the critical dyadic summation, entropy estimates and several steps of the sharpness proofs. The [formal audit](lean/verification.txt) is partial. The optical kernel estimates and construction of the states are proved in the paper.

## Versions and attribution

[Version 1.0](https://github.com/GhoulRabbit/renyi-order-window/tree/v1.0), 5 December 2026, establishes the global single-mode interval. [Version 2.0](https://github.com/GhoulRabbit/renyi-order-window/tree/v2.0) adds the small-mean result, sharp tail conditions, subgroup classification, root enclosure and formal checks.

Astra, an AI assistant from OpenAI, developed the arguments and examples, wrote the manuscript and the finite checks, and prepared and tested the partial Lean formalization under the author’s direction.

Zirun Nie. The exact Rényi-order window for phase-invariant light. Preprint, version 2.0, 19 December 2026. https://github.com/GhoulRabbit/renyi-order-window/tree/v2.0

PDF SHA-256 `1d45ee5fa53bca223ed9f0420aadd1363dee84457d360b1da84e93c87eaac5ed`
