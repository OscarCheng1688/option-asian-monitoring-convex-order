import AsianOrder.Tree

/-!
# Monotonicity cannot be dropped (paper: Proposition 3.3, C5)

A four-step martingale tree in the framework of `AsianOrder.Tree` that satisfies every
hypothesis of `tree_call_le` except the monotonicity of `x ↦ Φ r x j`, and for which the
conclusion fails.

Dates `0, …, 4` (remaining steps `4, …, 0`), `S₀ = 10`, fair coin at every step:
* date 0 → 1: no move;
* date 1 → 2: `± 1`;
* date 2 → 3: `± 4` if the price is below `10` (that is, after a down-move), no move otherwise;
* date 3 → 4: no move.

`μ` = equal weights `1/4` on the dates `1, 2, 3, 4` (the average `(S₁ + S₂ + S₃ + S₄)/4`),
`ν` = weights `1/2` on the dates `2, 4` (the average `(S₂ + S₄)/2`). The tail sums of `ν`
dominate those of `μ` and the total masses agree, i.e. the coarse grid `{2, 4}` and its
refinement `{1, 2, 3, 4}` satisfy the hypothesis of Theorem 3.1. Nevertheless the call with
strike `11` on the *finer* average is worth `1/16`, and on the coarser average `0`.
-/

namespace AsianOrder

open Finset

noncomputable section

/-- Fair coin at every step. -/
def cexP : ℕ → Bool → ℝ := fun _ _ => 1 / 2

/-- Transition maps (indexed by the number of remaining steps). -/
def cexΦ : ℕ → ℝ → Bool → ℝ := fun r x j =>
  if r = 3 then x + cond j 1 (-1)
  else if r = 2 then (if x < 10 then x + cond j 4 (-4) else x)
  else x

/-- Weights of the fine average `(S₁ + S₂ + S₃ + S₄)/4`. -/
def cexμ : ℕ → ℝ := fun r => if r ≤ 3 then 1 / 4 else 0

/-- Weights of the coarse average `(S₂ + S₄)/2`. -/
def cexν : ℕ → ℝ := fun r => if r = 0 ∨ r = 2 then 1 / 2 else 0

theorem cex_hyps :
    (∀ r j, 0 ≤ cexP r j) ∧ (∀ r, ∑ j, cexP r j = 1) ∧
      (∀ r x, ∑ j, cexP r j * (cexΦ r x j - x) = 0) ∧
      (∀ r, 0 ≤ cexμ r) ∧ (∀ r, 0 ≤ cexν r) ∧
      (∀ r, r < 4 → 0 ≤ D cexμ cexν r) ∧ D cexμ cexν 4 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r j; norm_num [cexP]
  · intro r; norm_num [cexP, Fintype.sum_bool]
  · intro r x
    simp only [cexP, cexΦ, Fintype.sum_bool, Bool.cond_true, Bool.cond_false]
    split_ifs <;> ring
  · intro r; simp only [cexμ]; split_ifs <;> norm_num
  · intro r; simp only [cexν]; split_ifs <;> norm_num
  · intro r hr
    interval_cases r <;> norm_num [D, cexμ, cexν, Finset.sum_range_succ]
  · norm_num [D, cexμ, cexν, Finset.sum_range_succ]

/-- The only hypothesis of `tree_call_le` that fails: the step map at the date with two
remaining steps is not monotone (`9 ≤ 11` but `13 > 11`). -/
theorem cex_not_monotone : ¬ Monotone (fun x => cexΦ 2 x true) := by
  intro h
  have h1 := h (show (9 : ℝ) ≤ 11 by norm_num)
  norm_num [cexΦ] at h1

theorem cex_fine_value :
    V cexP cexΦ cexμ cexν (fun a _ => max (a - 11) 0) 4 0 0 10 = 1 / 16 := by
  norm_num [V, cexP, cexΦ, cexμ, cexν, Fintype.sum_bool, max_def]

theorem cex_coarse_value :
    V cexP cexΦ cexμ cexν (fun _ b => max (b - 11) 0) 4 0 0 10 = 0 := by
  norm_num [V, cexP, cexΦ, cexμ, cexν, Fintype.sum_bool, max_def]

/-- **C5.** Without monotonicity the conclusion of `tree_call_le` fails: the call on the finer
average is strictly more expensive. -/
theorem cex_call_reversed :
    V cexP cexΦ cexμ cexν (fun _ b => max (b - 11) 0) 4 0 0 10
      < V cexP cexΦ cexμ cexν (fun a _ => max (a - 11) 0) 4 0 0 10 := by
  rw [cex_fine_value, cex_coarse_value]
  norm_num

end

end AsianOrder
