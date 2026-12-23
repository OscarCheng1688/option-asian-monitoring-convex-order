import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Two elementary lemmas (paper: Lemma 2.3 = C1, Lemma 2.4 = C2)

* `abel_identity` (C1): for weights `μ` and prices `S` on the dates `0, …, N`,
  `∑_{i=0}^{N} μ_i S_i = (∑_{i=0}^{N} μ_i) S_0 + ∑_{k=0}^{N-1} (∑_{i=k+1}^{N} μ_i) (S_{k+1} - S_k)`.
  In the paper the increment `S_{k+1} - S_k` is `ΔS_{k+1}` and the inner sum is the tail sum
  `T_μ(k+1)`.
* `chebyshev_step` (C2): if `h` is nondecreasing, `p ≥ 0` and `∑_j p_j (y_j - x) = 0`
  (that is, `x` is the `p`-mean of `y`), then `∑_j p_j h(y_j) (y_j - x) ≥ 0`.
  This is the one-variable Chebyshev (covariance) inequality for finitely supported laws.
-/

namespace AsianOrder

open Finset

/-- **C1.** Abel summation for weighted averages. -/
theorem abel_identity (μ S : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ range (N + 1), μ i * S i
      = (∑ i ∈ range (N + 1), μ i) * S 0
        + ∑ k ∈ range N, (∑ i ∈ Ico (k + 1) (N + 1), μ i) * (S (k + 1) - S k) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hsplit : ∀ k ∈ range (n + 1),
        (∑ i ∈ Ico (k + 1) (n + 1 + 1), μ i) * (S (k + 1) - S k)
          = (∑ i ∈ Ico (k + 1) (n + 1), μ i) * (S (k + 1) - S k)
            + μ (n + 1) * (S (k + 1) - S k) := by
      intro k hk
      have hk' : k + 1 ≤ n + 1 := by
        have := Finset.mem_range.mp hk
        omega
      rw [Finset.sum_Ico_succ_top hk']
      ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_range_sub S (n + 1)]
    rw [Finset.sum_range_succ _ n]
    rw [Finset.Ico_self, Finset.sum_empty, zero_mul, add_zero]
    rw [Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ _ (n + 1), ih]
    ring

/-- **C2.** One-step Chebyshev inequality: a nondecreasing function of a finitely supported
random variable is nonnegatively correlated with the centred variable. -/
theorem chebyshev_step {ι : Type*} (s : Finset ι) (p y : ι → ℝ) (h : ℝ → ℝ) (x : ℝ)
    (hh : Monotone h) (hp : ∀ j ∈ s, 0 ≤ p j) (hmean : ∑ j ∈ s, p j * (y j - x) = 0) :
    0 ≤ ∑ j ∈ s, p j * h (y j) * (y j - x) := by
  have key : ∀ j ∈ s, 0 ≤ p j * ((h (y j) - h x) * (y j - x)) := by
    intro j hj
    apply mul_nonneg (hp j hj)
    rcases le_total (y j) x with hyx | hxy
    · have h1 := hh hyx
      have e : (h (y j) - h x) * (y j - x) = (h x - h (y j)) * (x - y j) := by ring
      rw [e]
      exact mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hyx)
    · have h1 := hh hxy
      exact mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hxy)
  have hsplit : ∑ j ∈ s, p j * h (y j) * (y j - x)
      = ∑ j ∈ s, p j * ((h (y j) - h x) * (y j - x)) + h x * ∑ j ∈ s, p j * (y j - x) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsplit, hmean, mul_zero, add_zero]
  exact Finset.sum_nonneg key

end AsianOrder
