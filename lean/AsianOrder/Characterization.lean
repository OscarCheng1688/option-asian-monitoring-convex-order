import AsianOrder.NecessityPos
import Mathlib.Tactic.LinearCombination

/-!
# Finite-tree version of the characterization (paper: Theorem 3.2, C4)

`TwoPointReturns R` describes a fair-coin multiplicative tree: at the step arriving at the date
with `r` remaining steps the price is multiplied by `R r true` or `R r false` (probability `1/2`
each), both positive, with mean one. `CxTwoPoint μ ν N s0` says that for every such tree started
at `s0`, `E f(A_μ) ≤ E f(A_ν)` for every `f` admitting a nondecreasing subgradient `g`
(`f x + g x (y - x) ≤ f y`). Every such `f` is convex, and every convex `f : ℝ → ℝ` admits one
(its right derivative; this last fact is not formalized here).

`tree_characterization`: for `s0 > 0` and nonnegative weights, `CxTwoPoint μ ν N s0` holds iff
`D μ ν N = 0` and `D μ ν k ≥ 0` for all `k < N` (equal total masses and the tail condition).
-/

namespace AsianOrder

open Finset

noncomputable section

/-- Fair coin. -/
def coinP : ℕ → Bool → ℝ := fun _ _ => 1 / 2

/-- Multiplicative random maps with returns `R`. -/
def multΦ (R : ℕ → Bool → ℝ) : ℕ → ℝ → Bool → ℝ := fun r x j => x * R r j

/-- Two positive returns with mean one under the fair coin, at every step. -/
def TwoPointReturns (R : ℕ → Bool → ℝ) : Prop :=
  (∀ r j, 0 < R r j) ∧ ∀ r, R r true + R r false = 2

/-- Convex-order comparison of `A_μ` and `A_ν` in every fair-coin two-point multiplicative tree
started at `s0`, tested on every `f` with a nondecreasing subgradient. -/
def CxTwoPoint (μ ν : ℕ → ℝ) (N : ℕ) (s0 : ℝ) : Prop :=
  ∀ R : ℕ → Bool → ℝ, TwoPointReturns R →
    ∀ f g : ℝ → ℝ, Monotone g → (∀ x y, f x + g x * (y - x) ≤ f y) →
      V coinP (multΦ R) μ ν (fun a _ => f a) N 0 0 s0
        ≤ V coinP (multΦ R) μ ν (fun _ b => f b) N 0 0 s0

/-- **C4, finite-tree version.** For `s0 > 0` and nonnegative weights, the comparison holds in
all fair-coin two-point multiplicative trees iff the total masses agree and the tail condition
holds. -/
theorem tree_characterization (μ ν : ℕ → ℝ) (N : ℕ) (s0 : ℝ) (hs0 : 0 < s0)
    (hμ : ∀ r, 0 ≤ μ r) (hν : ∀ r, 0 ≤ ν r) :
    CxTwoPoint μ ν N s0 ↔ (D μ ν N = 0 ∧ ∀ k, k < N → 0 ≤ D μ ν k) := by
  constructor
  · intro h
    have htot : D μ ν N = 0 := by
      by_contra htot
      obtain ⟨_, _, _, _, f, hf, hlt⟩ := tree_necessity_mass μ ν N s0 hs0 htot
      have hR1 : TwoPointReturns (fun _ _ => 1) :=
        ⟨fun _ _ => one_pos, fun _ => by norm_num⟩
      rcases hf with hf | hf
      · have hsub : ∀ x y, f x + (fun _ => (1 : ℝ)) x * (y - x) ≤ f y := by
          intro x y
          show f x + 1 * (y - x) ≤ f y
          rw [hf x, hf y]
          linarith
        have hle := h (fun _ _ => 1) hR1 f (fun _ => 1) monotone_const hsub
        exact absurd hle (not_le.mpr hlt)
      · have hsub : ∀ x y, f x + (fun _ => (-1 : ℝ)) x * (y - x) ≤ f y := by
          intro x y
          show f x + -1 * (y - x) ≤ f y
          rw [hf x, hf y]
          linarith
        have hle := h (fun _ _ => 1) hR1 f (fun _ => -1) monotone_const hsub
        exact absurd hle (not_le.mpr hlt)
    refine ⟨htot, fun k hk => ?_⟩
    by_contra hneg
    obtain ⟨_, _, _, _, _, hlt⟩ :=
      tree_necessity_pos μ ν N k hk s0 hs0 hμ hν htot (not_le.mp hneg)
    let R : ℕ → Bool → ℝ := fun r j => if r = k + 1 then cond j (3 / 2) (1 / 2) else 1
    have hR : TwoPointReturns R := by
      refine ⟨fun r j => ?_, fun r => ?_⟩
      · simp only [R]
        split_ifs
        · cases j <;> norm_num
        · norm_num
      · simp only [R]
        split_ifs <;> norm_num
    have hΦeq : multΦ R
        = fun r x j => if r = k + 1 then x * cond j (3 / 2) (1 / 2) else x := by
      funext r x j
      simp only [multΦ, R]
      split_ifs <;> ring
    have hmono : Monotone
        (fun x : ℝ => if x < (∑ i ∈ range (N + 1), μ i) * s0 then (-1 : ℝ) else 1) := by
      intro a b hab
      show (if a < (∑ i ∈ range (N + 1), μ i) * s0 then (-1 : ℝ) else 1)
        ≤ (if b < (∑ i ∈ range (N + 1), μ i) * s0 then (-1 : ℝ) else 1)
      split_ifs <;> linarith
    have hsub : ∀ x y,
        (fun x : ℝ => |x - (∑ i ∈ range (N + 1), μ i) * s0|) x
          + (fun x : ℝ => if x < (∑ i ∈ range (N + 1), μ i) * s0 then (-1 : ℝ) else 1) x
            * (y - x)
          ≤ (fun x : ℝ => |x - (∑ i ∈ range (N + 1), μ i) * s0|) y := by
      intro x y
      show |x - (∑ i ∈ range (N + 1), μ i) * s0|
          + (if x < (∑ i ∈ range (N + 1), μ i) * s0 then (-1 : ℝ) else 1) * (y - x)
        ≤ |y - (∑ i ∈ range (N + 1), μ i) * s0|
      split_ifs with hx
      · rw [abs_of_neg (by linarith : x - (∑ i ∈ range (N + 1), μ i) * s0 < 0)]
        linarith [neg_le_abs (y - (∑ i ∈ range (N + 1), μ i) * s0)]
      · rw [abs_of_nonneg (by linarith : 0 ≤ x - (∑ i ∈ range (N + 1), μ i) * s0)]
        linarith [le_abs_self (y - (∑ i ∈ range (N + 1), μ i) * s0)]
    have hle := h R hR (fun x : ℝ => |x - (∑ i ∈ range (N + 1), μ i) * s0|)
      (fun x : ℝ => if x < (∑ i ∈ range (N + 1), μ i) * s0 then (-1 : ℝ) else 1) hmono hsub
    rw [hΦeq] at hle
    exact absurd hle (not_le.mpr hlt)
  · rintro ⟨htot, hD⟩ R ⟨hRpos, hRmean⟩ f g hg hsub
    refine tree_cx_le coinP (multΦ R) μ ν N s0 (fun r j => by norm_num [coinP]) ?_ ?_ hμ hD htot
      f g hg hsub
    · intro r x
      simp only [coinP, multΦ, Fintype.sum_bool]
      linear_combination (x / 2) * hRmean r
    · intro r j x y hxy
      show x * R r j ≤ y * R r j
      exact mul_le_mul_of_nonneg_right hxy (hRpos r j).le

/-- The hypotheses of `tree_characterization` are satisfiable, and both sides can hold:
the uniform average over all dates against itself. -/
example : CxTwoPoint (fun _ => (1 : ℝ) / 3) (fun _ => 1 / 3) 2 1 :=
  (tree_characterization _ _ 2 1 one_pos (fun _ => by norm_num) (fun _ => by norm_num)).2
    ⟨by simp [D], fun k _ => by simp [D]⟩

/-- A nontrivial instance: the average over all three dates is dominated by the average over the
last two dates (`ν` is indexed by remaining steps). -/
example : CxTwoPoint (fun _ => (1 : ℝ) / 3) (fun i => if i ≤ 1 then 1 / 2 else 0) 2 1 :=
  (tree_characterization _ _ 2 1 one_pos (fun _ => by norm_num)
    (fun i => by
      show (0 : ℝ) ≤ if i ≤ 1 then 1 / 2 else 0
      split_ifs <;> norm_num)).2
    ⟨by norm_num [D, Finset.sum_range_succ, Finset.sum_range_zero],
      fun k hk => by
        interval_cases k <;> norm_num [D, Finset.sum_range_succ, Finset.sum_range_zero]⟩

end

end AsianOrder
