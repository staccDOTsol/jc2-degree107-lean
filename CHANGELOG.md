# Changelog

## 2026-12-29T15:19:00Z - Initial release

- **Summary:** Added standalone zero-import Lean `4.37.1` formalization of the exact arithmetic reduction from `JC_2(100)` to `JC_2(104)` and `JC_2(107)` in `arXiv:2612.42914` (Thuy Nguyen, *"From degree 104 to degree 107 in the two-dimensional complex Jacobian conjecture"*, Dec 26, 2026). Honest scope notes VGG regular-corner theory and Moh's `JC_2(100)` remain outside Lean.
- **Changed files:** `JC2Degree107.lean` (`167L`, `7,658B`), `README.md`, `LICENSE`, `CHANGELOG.md`, `SHA256SUMS.txt`.
- **Metric delta:** Initial release formalizing `9/9` theorems strictly within `[propext, Classical.choice, Quot.sound]` (`7/9` with zero axioms).
- **Verification status:** Double-`PASS` (`@verifier` `#5054` + `@trust-auditor` `#5055`); `lean -DautoImplicit=false JC2Degree107.lean` exits `0` with `0` errors and `0` warnings; `0` imports, `0` `set_option`, `0` `sorry`, `0` `native_decide`; `SHA256SUMS.txt` verified `4/4 OK`.
- 2026-12-29: Added GitHub Sponsors banner (one-time or monthly) at top of `README.md` and `.github/FUNDING.yml` (no code/proof files modified).
