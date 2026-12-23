import AsianOrder.Tree

/-!
# Pieces of Theorem 3.5 (C12): all martingales, hazard rate order of the weights

The paper's Theorem 3.5 is proved only in the paper. This file formalizes two ingredients.

* `scale_step` — the scaling lemma (3) of the proof of Theorem 3.5, for a finitely supported
  conditional law. Fix the value `w` of the `𝓕_{j-1}`-measurable part `W` and let the
  conditional law of the suffix `V = Σ_{k ≥ j} γ_k ΔS_k` given `𝓕_{j-1}` put mass `q j ≥ 0` on
  the value `v j`, with conditional mean `Σ_j q j * v j = 0` (martingale property). Then for every
  `f` with a nondecreasing subgradient `g` (every convex `f : ℝ → ℝ` has one; not formalized here)
  and `0 ≤ λ ≤ λ'`,
  `Σ_j q j * f (w + λ * v j) ≤ Σ_j q j * f (w + λ' * v j)`,
  i.e. `E[f(W + λV) | 𝓕_{j-1}] ≤ E[f(W + λ'V) | 𝓕_{j-1}]`. Taking expectations gives (3).
  The paper proves (3) by conditional Jensen and convexity in `λ`; the proof here is the
  equivalent Chebyshev-type argument with the subgradient.
* `uniform_tail_ratio` — the arithmetic behind Remark 3.6(c): for the uniform weights on
  `{1,…,n}` and on `{1,…,n+1}` the tails are `T_μ(k) = (n+1-k)/n`, `T_ν(k) = (n+2-k)/(n+1)`
  (`1 ≤ k ≤ n`), and the cross-multiplied condition (iii) of Theorem 3.5,
  `T_ν(k) T_μ(l) ≤ T_ν(l) T_μ(k)` for `k ≤ l`, holds. (Stated for real `k ≤ l`; the paper needs
  `1 ≤ k < l ≤ n`. The cases involving `k = 0` or `l = n+1` are immediate and not formalized.)
* `scale_step_example` — the hypotheses of `scale_step` are satisfiable (fair ±1 increment, call
  payoff), and the conclusion is strict there (`0 < 1/2`).
-/

namespace AsianOrder

open Finset

/-- **C12, scaling lemma (finite conditional law).** Scaling a conditionally centred increment
`v` by a larger factor `λ' ≥ λ ≥ 0` does not decrease `Σ q f(w + λ v)` when `f` has a
nondecreasing subgradient `g`. -/
theorem scale_step {ι : Type*} (s : Finset ι) (q v : ι → ℝ) (w : ℝ) (f g : ℝ → ℝ)
    (hsub : ∀ x y, f x + g x * (y - x) ≤ f y) (hg : Monotone g)
    (hq : ∀ j ∈ s, 0 ≤ q j) (hmean : ∑ j ∈ s, q j * v j = 0)
    {l l' : ℝ} (hl : 0 ≤ l) (hll : l ≤ l') :
    ∑ j ∈ s, q j * f (w + l * v j) ≤ ∑ j ∈ s, q j * f (w + l' * v j) := by
  have hcov : 0 ≤ ∑ j ∈ s, q j * (g (w + l * v j) * v j) := by
    have h1 : ∀ j ∈ s, 0 ≤ q j * ((g (w + l * v j) - g w) * v j) := by
      intro j hj
      apply mul_nonneg (hq j hj)
      rcases le_total 0 (v j) with hv | hv
      · have hlv : 0 ≤ l * v j := mul_nonneg hl hv
        have hw : w ≤ w + l * v j := by linarith
        exact mul_nonneg (sub_nonneg.2 (hg hw)) hv
      · have hlv : l * v j ≤ 0 := by nlinarith
        have hw : w + l * v j ≤ w := by linarith
        have h3 : g (w + l * v j) - g w ≤ 0 := sub_nonpos.2 (hg hw)
        nlinarith
    have h2 : ∑ j ∈ s, q j * (g (w + l * v j) * v j)
        = ∑ j ∈ s, q j * ((g (w + l * v j) - g w) * v j) + g w * ∑ j ∈ s, q j * v j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [h2, hmean, mul_zero, add_zero]
    exact Finset.sum_nonneg h1
  have hpt : ∀ j ∈ s, q j * f (w + l * v j) + (l' - l) * (q j * (g (w + l * v j) * v j))
      ≤ q j * f (w + l' * v j) := by
    intro j hj
    have h := hsub (w + l * v j) (w + l' * v j)
    have e : (w + l' * v j) - (w + l * v j) = (l' - l) * v j := by ring
    rw [e] at h
    have h4 := mul_le_mul_of_nonneg_left h (hq j hj)
    have e2 : q j * (f (w + l * v j) + g (w + l * v j) * ((l' - l) * v j))
        = q j * f (w + l * v j) + (l' - l) * (q j * (g (w + l * v j) * v j)) := by ring
    rw [e2] at h4
    exact h4
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib] at hsum
  have h6 : ∑ j ∈ s, (l' - l) * (q j * (g (w + l * v j) * v j))
      = (l' - l) * ∑ j ∈ s, q j * (g (w + l * v j) * v j) := by
    rw [Finset.mul_sum]
  have h5 : 0 ≤ (l' - l) * ∑ j ∈ s, q j * (g (w + l * v j) * v j) :=
    mul_nonneg (sub_nonneg.2 hll) hcov
  linarith

/-- **C12, Remark 3.6(c), arithmetic.** Uniform weights over growing horizons satisfy the
cross-multiplied hazard-rate condition (iii) of Theorem 3.5. -/
theorem uniform_tail_ratio (n k l : ℝ) (hn : 0 < n) (hkl : k ≤ l) :
    (n + 2 - k) / (n + 1) * ((n + 1 - l) / n) ≤ (n + 2 - l) / (n + 1) * ((n + 1 - k) / n) := by
  have key : (n + 2 - k) * (n + 1 - l) ≤ (n + 2 - l) * (n + 1 - k) := by nlinarith
  have hpos : 0 < (n + 1) * n := by positivity
  rw [div_mul_div_comm, div_mul_div_comm, div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right key (inv_nonneg.2 hpos.le)

/-- Satisfiability and non-triviality of `scale_step`: a fair ±1 increment, the call payoff with
strike `0`, `w = 0`, `λ = 0`, `λ' = 1`; the two sides are `0` and `1/2`. -/
theorem scale_step_example :
    (∑ b : Bool, (1 / 2 : ℝ) * max ((0 + 0 * (if b then (1 : ℝ) else -1)) - 0) 0
      ≤ ∑ b : Bool, (1 / 2 : ℝ) * max ((0 + 1 * (if b then (1 : ℝ) else -1)) - 0) 0) ∧
    (∑ b : Bool, (1 / 2 : ℝ) * max ((0 + 0 * (if b then (1 : ℝ) else -1)) - 0) 0 = 0) ∧
    (∑ b : Bool, (1 / 2 : ℝ) * max ((0 + 1 * (if b then (1 : ℝ) else -1)) - 0) 0 = 1 / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := scale_step (s := Finset.univ) (q := fun _ : Bool => (1 / 2 : ℝ))
      (v := fun b : Bool => if b then (1 : ℝ) else -1) (w := 0)
      (f := fun x => max (x - 0) 0) (g := fun x : ℝ => if (0 : ℝ) < x then (1 : ℝ) else 0)
      (fun x y => call_subgrad 0 x y) (call_g_mono 0) (fun _ _ => by norm_num)
      (by norm_num [Fintype.sum_bool]) (l := 0) (l' := 1) le_rfl zero_le_one
    exact h
  · norm_num [Fintype.sum_bool, max_def]
  · norm_num [Fintype.sum_bool, max_def]

end AsianOrder
