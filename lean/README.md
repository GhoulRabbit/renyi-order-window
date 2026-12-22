# Wigner mass and the cost of a photon tail

This is a partial formalization of the [paper](../paper.pdf), in Lean 4.19.0. From this directory, with Python 3.10 or later and a working Lean toolchain, run

```sh
lake update
lake exe cache get
lake env python verify.py
```

[verify.py](verify.py) builds the seven proof modules and their aggregate in a fresh directory using the dependencies on the Lake path. It treats warnings as errors, checks that every named theorem is present and audits the output of `#print axioms` for each one. The only accepted axioms are `propext`, `Classical.choice` and `Quot.sound`. The [recorded run](verification.txt) lists source hashes and the dependencies of all 38 theorems. The mathlib revision is pinned in [lakefile.toml](lakefile.toml).

## Formal statements and hypotheses

* [Moments](OrderWindow/Moments.lean) starts from the recurrence in Lemma 3.1. It proves monotonicity after normalization, computes the integer certificate at photon number 64 and bounds the moment ratio uniformly from there on. [HighLevels](OrderWindow/HighLevels.lean) proves the trigonometric and Stirling constant comparisons and combines the two analytic bounds of Lemma 3.2 to obtain strict separation. The Laguerre recurrence and the two analytic bounds themselves are inputs.
* [Entropy](OrderWindow/Entropy.lean) proves the two inequalities for the power increment and their finite integral version. A quantitative lemma absorbs the lost vacuum mass once the normalized cost has the gap supplied by the gamma mixture in Lemma 7.1.
* [Dyadic](OrderWindow/Dyadic.lean) proves summability and the bound in (9.4) for an infinite sequence controlled by two geometric envelopes. [Threshold](OrderWindow/Threshold.lean) specializes this result to (9.2) and (9.3) after taking out constants. It also checks the comparable-shell power bound in (9.1), the factor of two between the critical exponents and the one-mode cutoff at 2/3. The estimates on the coherent kernel are analytic inputs.
* [AbsMass](OrderWindow/AbsMass.lean) bounds the excess absolute integral outside the positive region, proves the zero-integral gain on an annulus, turns the second and fourth moments into a first-moment bound and checks the displaced-photon cutoffs given Chebyshev's inequality. [Witness](OrderWindow/Witness.lean) proves the identities for both gain-to-cost ratios, the negative exponent of the entropy cost and the inequality controlling the capped high-energy cost. The parameter `m` there is half the mode count for the product witness and the mode count for the excited pair.

The optical identities, kernel estimates, shell-vector construction, limit arguments for physical states and subgroup classification are proved in the text. This library does not formalize the full physical theorems. The [finite comparisons](../verify_orders.py) and [one-photon enclosure](../verify_threshold.py) use Python separately.
