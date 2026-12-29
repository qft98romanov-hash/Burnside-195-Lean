# Infinite Free Burnside Groups of Exponent 195

*This research is dedicated to the cherished memory of Eliyahu Rips.*

This research was conducted by Alexey Yakovlevich Kanel-Belov, Anton Beletsky, Valeria Kirova, and Ivan Dorofeev.

**Theorem.** For every integer $m \geq 2$, the free Burnside group

$$
B(m,195) = F_m \big/ \langle\!\langle x^{195} \mid x \in F_m \rangle\!\rangle
$$

is infinite. Here $F_m$ is the free group on $m$ generators, and the denominator is the normal closure of all 195th powers.

This repository contains a formal proof in Lean 4. The proof also covers any free basis with at least two elements and every positive multiple of 195. Indeed, for $195 \mid n$, the group $B(m,n)$ maps onto $B(2,195)$.

## Main declarations

The final results appear in [Final195.lean](Burnside253/Final195.lean). The namespace `Burnside253` is retained from an earlier version of the project.

| Lean declaration | Result |
| --- | --- |
| `Burnside253.infinite195` | Infinitude of $B(2,195)$ |
| `Burnside253.infinite_all_bases195` | Exponent 195 for any basis with at least two elements |
| `Burnside253.infinite_multiples195` | Extension to multiples of 195 |
| `Burnside253.Binary.ball195` | For each $r$, an explicit family of $2^r$ distinct group elements represented by reduced words of length $2r$ |

[CheckResult.lean](CheckResult.lean) states the quotient directly in terms of Mathlib's `FreeGroup` and `Subgroup.normalClosure` and prints the axioms used by the main theorems.

## Verification

The project uses Lean 4.35.0 and Mathlib v4.35.0. On Linux or Windows with WSL, install Git and [elan](https://github.com/leanprover/elan), then run these commands in Bash from the repository root.

```bash
sha256sum -c SHA256SUMS
bash verify.sh
```

The script builds the project, checks the theorem statements and dependencies, audits the axioms and replays the project declarations in the Lean kernel. It writes new logs to `local-check/`. If the toolchain, dependencies and Mathlib cache are already installed, `bash verify.sh --offline` skips the cache download.

The [recorded audit](verification/audit.txt) lists only `propext`, `Classical.choice` and `Quot.sound`. The [kernel replay](verification/kernel.txt) covers 21,803 declarations across 806 modules. See [CHANGES.md](CHANGES.md) for the proof structure and the optional external check.

## Acknowledgments and license

The proof builds on the method of Agatha Atkarskaya, Eliyahu Rips, and Katrin Tent in [*The Burnside problem for odd exponents*](https://arxiv.org/abs/2303.15997). The Lean development adapts Mariia Matveeva's [BurnsideOdd formalization](upstream/README.md) and the earlier Burnside201 project.

The project is licensed under [GPL-3.0-only](LICENSE). The portions of [Replay.lean](Replay.lean) adapted from LeanChecker by Kim Morrison and Sebastian Ullrich are covered by the [Apache License 2.0](LICENSE-LeanChecker.txt).
