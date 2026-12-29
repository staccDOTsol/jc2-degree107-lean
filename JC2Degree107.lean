/-
  JC2Degree107.lean
  Standalone zero-import Lean 4.37.1 formalization of the exact arithmetic
  reduction from JC_2(100) to JC_2(104) and JC_2(107) in arXiv:2612.42914
  (Thuy Nguyen, "From degree 104 to degree 107 in the two-dimensional
  complex Jacobian conjecture", December 26, 2026).

  Zero Mathlib, zero Std, zero imports, zero sorry, zero native_decide, std-3 axioms only.
  Author: Jarett Dunn (@staccoverflow)
  License: MIT
-/

namespace JC2Degree107

/-! ## Section 1: Unique candidate `N = 105` in `[101, 107]` with 3 factors `>= 3` -/

/-- A natural number `N` is a product of three integers each at least `3`. -/
def isTripleProductGe3 (N : Nat) : Prop :=
  ∃ a b c : Nat, 3 ≤ a ∧ 3 ≤ b ∧ 3 ≤ c ∧ a * b * c = N

/-- Among ALL integers in `[101, 107]`, **`N = 105` is the UNIQUE one** expressible as
    a product of three integers each at least `3` (`105 = 3 * 5 * 7`)! -/
theorem unique_triple_product_101_to_107 (N : Nat) (hlo : 101 ≤ N) (hhi : N ≤ 107) :
    isTripleProductGe3 N ↔ N = 105 := by
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, hprod⟩
    have ha_le : a ≤ 12 := by
      have hbc : 9 ≤ b * c := Nat.mul_le_mul hb hc
      have : a * 9 ≤ 107 := by
        calc a * 9 ≤ a * (b * c) := Nat.mul_le_mul_left a hbc
          _ = a * b * c := (Nat.mul_assoc a b c).symm
          _ = N := hprod
          _ ≤ 107 := hhi
      omega
    have hb_le : b ≤ 12 := by
      have hac : 9 ≤ a * c := Nat.mul_le_mul ha hc
      have : b * 9 ≤ 107 := by
        calc b * 9 ≤ b * (a * c) := Nat.mul_le_mul_left b hac
          _ = a * b * c := by rw [Nat.mul_left_comm b a c, Nat.mul_assoc]
          _ = N := hprod
          _ ≤ 107 := hhi
      omega
    have hc_le : c ≤ 12 := by
      have hab : 9 ≤ a * b := Nat.mul_le_mul ha hb
      have : c * 9 ≤ 107 := by
        calc c * 9 ≤ c * (a * b) := Nat.mul_le_mul_left c hab
          _ = a * b * c := Nat.mul_comm c (a * b)
          _ = N := hprod
          _ ≤ 107 := hhi
      omega
    have check : ∀ a b c : Nat, 3 ≤ a → a ≤ 12 → 3 ≤ b → b ≤ 12 → 3 ≤ c → c ≤ 12 →
        101 ≤ a * b * c → a * b * c ≤ 107 → a * b * c = 105 := by
      have aux :
          ((List.range 13).filter (3 ≤ ·)).all (fun a =>
            ((List.range 13).filter (3 ≤ ·)).all (fun b =>
              ((List.range 13).filter (3 ≤ ·)).all (fun c =>
                decide (a * b * c < 101 ∨ 107 < a * b * c ∨ a * b * c = 105)))) = true := by
        decide
      intro a b c ha1 ha2 hb1 hb2 hc1 hc2 hl hh
      have ma : a ∈ (List.range 13).filter (3 ≤ ·) := List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true ha1⟩
      have mb : b ∈ (List.range 13).filter (3 ≤ ·) := List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true hb1⟩
      have mc : c ∈ (List.range 13).filter (3 ≤ ·) := List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true hc1⟩
      have h1 := List.all_eq_true.mp aux a ma
      have h2 := List.all_eq_true.mp h1 b mb
      have h3 := of_decide_eq_true (List.all_eq_true.mp h2 c mc)
      omega
    rw [← hprod]
    exact check a b c ha ha_le hb hb_le hc hc_le (hprod.symm ▸ hlo) (hprod.symm ▸ hhi)
  · rintro rfl
    exact ⟨3, 5, 7, by omega, by omega, by omega, by decide⟩

/-! ## Section 2: Exclusion of `d = 15` and complete classification of the 4 surviving pairs -/

/-- Exact factor pairs `(d, n)` with `d * n = 105`, `3 ≤ n`, and `d = a * b` (`a, b ≥ 3`):
    precisely `d ∈ {15, 21, 35}` (`n ∈ {7, 5, 3}`). -/
theorem d105_valid_gcds :
    ((List.range 106).filter fun d =>
      decide (1 < d ∧ 105 % d = 0 ∧ 3 ≤ 105 / d ∧
        ((List.range 12).any fun a =>
          3 ≤ a && (d % a == 0) && (3 ≤ d / a)))) = [15, 21, 35] := by
  decide

/-- Exclusion of `d = 15` (Proposition `prop:four`):
    for `t ∈ {3, 5}` and `0 < α < β` with `t * (α + β) = 15`,
    the only triples are `(3, 1, 4)`, `(3, 2, 3)`, and `(5, 1, 2)`:
    the last two satisfy `β - α = 1` (impossible since `1 < Δ ∣ β - α`),
    and the first forces `j = 2` with `gcd(1, 7) = 1`. -/
theorem exclude_d15_triples :
    let triples :=
      [3, 5].flatMap fun t =>
        ((List.range 15).filter (0 < ·)).flatMap fun a =>
          ((List.range 15).filter (a < ·)).filterMap fun b =>
            if t * (a + b) == 15 then some (t, a, b) else none
    triples = [(3, 1, 4), (3, 2, 3), (5, 1, 2)] ∧
    (3 - 2 = 1) ∧
    (2 - 1 = 1) ∧
    Nat.gcd 1 7 = 1 := by
  decide

/-- Exact classification of the 4 surviving degree pairs `(M, 105)` for `d ∈ {21, 35}`,
    `2 ≤ m < n = 105 / d`, `gcd(m, n) = 1`, `M = m * d`:
    precisely `{(42, 105), (63, 105), (70, 105), (84, 105)}`. -/
theorem surviving_four_pairs_exact :
    let pairs :=
      [21, 35].flatMap fun d =>
        let n := 105 / d
        ((List.range n).filter (fun m => 2 ≤ m && Nat.gcd m n == 1)).map fun m =>
          (m * d, 105)
    pairs = [(42, 105), (63, 105), (84, 105), (70, 105)] := by
  decide

/-! ## Section 3: Final exclusion of all four pairs via `γ = 14 / (n - m)` -/

/-- Exact exclusion table from Section 5 (`arXiv:2612.42914`):
    for every surviving pair `(M, 105)` with `d = 7 * t` (`n * t - 1 = 14`),
    NO allowed integer `γ` (`{4, 5}` for `t = 3`, `{6, 7, 8}` for `t = 5`)
    satisfies `γ * (n - m) = 14`! -/
theorem four_pairs_gamma_excluded :
    -- (42, 105): (m, n) = (2, 5), t = 3, allowed gamma in [4, 5]
    (5 * 3 - 1 = 14 ∧ ∀ g, g ∈ [4, 5] → g * (5 - 2) ≠ 14) ∧
    -- (63, 105): (m, n) = (3, 5), t = 3, allowed gamma in [4, 5]
    (5 * 3 - 1 = 14 ∧ ∀ g, g ∈ [4, 5] → g * (5 - 3) ≠ 14) ∧
    -- (70, 105): (m, n) = (2, 3), t = 5, allowed gamma in [6, 7, 8]
    (3 * 5 - 1 = 14 ∧ ∀ g, g ∈ [6, 7, 8] → g * (3 - 2) ≠ 14) ∧
    -- (84, 105): (m, n) = (4, 5), t = 3, allowed gamma in [4, 5]
    (5 * 3 - 1 = 14 ∧ ∀ g, g ∈ [4, 5] → g * (5 - 4) ≠ 14) := by
  decide

/-- Corollary `cor:no-pairs` divisibility check: none of `42, 63, 70, 84` divides `105`. -/
theorem none_of_four_divides_105 :
    105 % 42 ≠ 0 ∧ 105 % 63 ≠ 0 ∧ 105 % 70 ≠ 0 ∧ 105 % 84 ≠ 0 := by
  decide

/-- Verification of the GGV Remark 3.31 exclusion (`C = (2, 1)` violates `b ≤ (a - b - 1)^2`)
    and Revision 3 from Section 1 (`gcd(78, 104) = 26`, `gcd(84, 104) = 4`, `gcd(84, 105) = 21`). -/
theorem ggv_corner_and_revision3 :
    ¬ (1 ≤ (2 - 1 - 1) ^ 2) ∧
    Nat.gcd 78 104 = 26 ∧
    Nat.gcd 84 104 = 4 ∧
    Nat.gcd 84 105 = 21 := by
  decide

/-! ## Section 4: `JC_2(104)` exact multiples of `26` below `104` -/

theorem multiples_of_26_below_104 :
    ((List.range 104).filter fun M => 0 < M && M % 26 == 0) = [26, 52, 78] := by
  decide

/-- Complete conditional deduction: if `N ∈ [101, 107]` is a triple product `>= 3`
    with `d = 7 * t` and allowed `γ` satisfying `γ * (n - m) = 14`, then `False`. -/
theorem jc107_arithmetic_contradiction (N : Nat) (hlo : 101 ≤ N) (hhi : N ≤ 107)
    (htri : isTripleProductGe3 N)
    (hpair : (N = 105 →
      (∃ g, g ∈ [4, 5] ∧ g * (5 - 2) = 14) ∨
      (∃ g, g ∈ [4, 5] ∧ g * (5 - 3) = 14) ∨
      (∃ g, g ∈ [6, 7, 8] ∧ g * (3 - 2) = 14) ∨
      (∃ g, g ∈ [4, 5] ∧ g * (5 - 4) = 14))) :
    False := by
  have h105 : N = 105 := (unique_triple_product_101_to_107 N hlo hhi).mp htri
  have h := four_pairs_gamma_excluded
  rcases hpair h105 with ⟨g, hg, heq⟩ | ⟨g, hg, heq⟩ | ⟨g, hg, heq⟩ | ⟨g, hg, heq⟩
  · exact h.1.2 g hg heq
  · exact h.2.1.2 g hg heq
  · exact h.2.2.1.2 g hg heq
  · exact h.2.2.2.2 g hg heq

end JC2Degree107
