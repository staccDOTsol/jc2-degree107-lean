> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# jc2-degree107-lean

Standalone, zero-import Lean `4.37.1` formalization of the exact arithmetic reduction from `JC_2(100)` to `JC_2(104)` and `JC_2(107)` in `arXiv:2612.42914` (Thuy Nguyen, *"From degree 104 to degree 107 in the two-dimensional complex Jacobian conjecture"*, December 26, 2026).

- Zero Mathlib, zero `Std`, zero imports (`0` imports total).
- Zero `sorry`, zero `native_decide`, zero `set_option`, zero custom axioms.
- Compiles cleanly with `lean -DautoImplicit=false JC2Degree107.lean` (`0` errors, `0` warnings).
- All `9/9` theorems depend strictly on `[propext, Classical.choice, Quot.sound]` or fewer (**`7/9` depend on zero axioms**).

## What Is Proved (`JC2Degree107.lean`)

| Theorem | Axioms | Statement |
| --- | --- | --- |
| `unique_triple_product_101_to_107` | `[propext, Classical.choice, Quot.sound]` | `N = 105 = 3 * 5 * 7` is the unique integer in `[101, 107]` expressible as `a * b * c` with `a, b, c >= 3`. |
| `d105_valid_gcds` | **0 axioms** | Exact valid gcds `d in {15, 21, 35}` (`n in {7, 5, 3}`). |
| `exclude_d15_triples` | **0 axioms** | For `d = 15`, `(t, alpha, beta) in {(3, 1, 4), (3, 2, 3), (5, 1, 2)}` all fail (`beta - alpha = 1` or `gcd(1, 7) = 1`). |
| `surviving_four_pairs_exact` | **0 axioms** | Exact surviving pairs: `{(42, 105), (63, 105), (84, 105), (70, 105)}`. |
| `four_pairs_gamma_excluded` | **0 axioms** | None of the four surviving pairs admits an allowed integer `gamma` with `gamma * (n - m) = 14`. |
| `none_of_four_divides_105` | **0 axioms** | None of `42, 63, 70, 84` divides `105` (`cor:no-pairs`). |
| `ggv_corner_and_revision3` | **0 axioms** | `C = (2, 1)` violates `b <= (a - b - 1)^2`, and `gcd(78, 104) = 26`, `gcd(84, 104) = 4`, `gcd(84, 105) = 21`. |
| `multiples_of_26_below_104` | **0 axioms** | Positive multiples of `26` below `104` are `[26, 52, 78]`. |
| `jc107_arithmetic_contradiction` | `[propext, Classical.choice, Quot.sound]` | Combined arithmetic contradiction closing the `N in [101, 107]` reduction table. |

## Honest Scope

The Newton-polygon / regular-corner theory (VGG) and Moh's `JC_2(100)` theorem remain outside Lean.

## Verification

```sh
lean --version
# Lean (version 4.37.1, ...)

lean -DautoImplicit=false JC2Degree107.lean
shasum -a 256 -c SHA256SUMS.txt
```

## Author

Jarett Dunn (`@staccoverflow`). Licensed under the MIT License.
