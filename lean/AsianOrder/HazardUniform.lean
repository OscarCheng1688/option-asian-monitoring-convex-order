import AsianOrder.HazardTree2

/-!
# Remark 3.6(c) (C12): uniform averages over growing horizons

Dates `0, …, n+1`, so `N = n + 1` steps; weights in the remaining-steps indexing of
`AsianOrder.HazardTree` (index `r` = date `N - r`):

* `unifμ n`: weight `1/n` on the dates `1, …, n` (remaining steps `1, …, n`);
* `unifν n`: weight `1/(n+1)` on the dates `1, …, n+1` (remaining steps `0, …, n`).

`unif_weights_hr` shows that these weights satisfy every weight hypothesis of
`tree_hr_cx_le_gen` (`μ ≥ 0`, `hD0`, `hiii`, `htot`) for every `n ≥ 1`, and `tree_unif_growing_cx`
applies `tree_hr_cx_le_gen`: in the finite random-map trees, `(1/n) ∑_{i=1}^n S_i` is dominated by
`(1/(n+1)) ∑_{i=1}^{n+1} S_i` for every `f` with a nondecreasing subgradient.
-/

namespace AsianOrder

open Finset

noncomputable section

/-- `μ` of Remark 3.6(c): uniform on the dates `1, …, n` (remaining steps `1, …, n`). -/
def unifμ (n r : ℕ) : ℝ := if 1 ≤ r ∧ r ≤ n then 1 / (n : ℝ) else 0

/-- `ν` of Remark 3.6(c): uniform on the dates `1, …, n+1` (remaining steps `0, …, n`). -/
def unifν (n r : ℕ) : ℝ := if r ≤ n then 1 / ((n : ℝ) + 1) else 0

theorem D_eq_P (μ ν : ℕ → ℝ) (r : ℕ) : D μ ν r = P ν r - P μ r := by
  unfold D P
  first
    | exact Finset.sum_sub_distrib ..
    | rw [Finset.sum_sub_distrib]
    | simp [Finset.sum_sub_distrib]

theorem P_unifμ (n : ℕ) : ∀ r, r ≤ n → P (unifμ n) r = (r : ℝ) / n := by
  intro r
  induction r with
  | zero =>
    intro _
    have h0 : unifμ n 0 = 0 := by
      unfold unifμ
      exact if_neg (fun h => absurd h.1 (by omega))
    first
      | simp only [P, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, Nat.cast_zero,
          zero_div]
      | simp [P, h0]
  | succ r ih =>
    intro hr
    rw [P_succ, ih (by omega)]
    have h1 : unifμ n (r + 1) = 1 / (n : ℝ) := by
      unfold unifμ
      exact if_pos ⟨by omega, hr⟩
    rw [h1]
    push_cast
    ring

theorem P_unifν (n : ℕ) : ∀ r, r ≤ n → P (unifν n) r = ((r : ℝ) + 1) / ((n : ℝ) + 1) := by
  intro r
  induction r with
  | zero =>
    intro _
    have h0 : unifν n 0 = 1 / ((n : ℝ) + 1) := by
      unfold unifν
      exact if_pos (Nat.zero_le n)
    first
      | simp only [P, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, Nat.cast_zero]
      | simp [P, h0]
  | succ r ih =>
    intro hr
    rw [P_succ, ih (by omega)]
    have h1 : unifν n (r + 1) = 1 / ((n : ℝ) + 1) := by
      unfold unifν
      exact if_pos hr
    rw [h1]
    push_cast
    ring

theorem D_unif (n : ℕ) (hn : 1 ≤ n) (r : ℕ) (hr : r ≤ n) :
    D (unifμ n) (unifν n) r = ((n : ℝ) - r) * (1 / ((n : ℝ) * ((n : ℝ) + 1))) := by
  rw [D_eq_P, P_unifν n r hr, P_unifμ n r hr]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [div_sub_div _ _ hn1 hn0, mul_one_div]
  congr 1 <;> ring

theorem D_unif_top (n : ℕ) (hn : 1 ≤ n) : D (unifμ n) (unifν n) (n + 1) = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hμ : unifμ n (n + 1) = 0 := by
    unfold unifμ
    exact if_neg (fun h => absurd h.2 (by omega))
  have hν : unifν n (n + 1) = 0 := by
    unfold unifν
    exact if_neg (by omega)
  rw [D_eq_P, P_succ, P_succ, hμ, hν, P_unifν n n le_rfl, P_unifμ n n le_rfl,
    div_self hn0, div_self hn1]
  ring

/-- **C12, Remark 3.6(c), weights.** For every `n ≥ 1` the uniform weights on the dates
`1, …, n` and `1, …, n+1` satisfy all weight hypotheses of `tree_hr_cx_le_gen` with
`N = n + 1`. -/
theorem unif_weights_hr (n : ℕ) (hn : 1 ≤ n) :
    (∀ r, 0 ≤ unifμ n r) ∧
    (∀ i, i < n + 1 → 0 ≤ D (unifμ n) (unifν n) i) ∧
    (∀ i r, i < r → r < n + 1 →
      D (unifμ n) (unifν n) r * P (unifμ n) i ≤ D (unifμ n) (unifν n) i * P (unifμ n) r) ∧
    D (unifμ n) (unifν n) (n + 1) = 0 := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hc : (0 : ℝ) ≤ 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by positivity
  refine ⟨?_, ?_, ?_, D_unif_top n hn⟩
  · intro r
    unfold unifμ
    split_ifs
    · positivity
    · exact le_rfl
  · intro i hi
    rw [D_unif n hn i (by omega)]
    have hin : (i : ℝ) ≤ n := by exact_mod_cast (show i ≤ n by omega)
    exact mul_nonneg (by linarith) hc
  · intro i r hir hr
    rw [D_unif n hn i (by omega), D_unif n hn r (by omega), P_unifμ n i (by omega),
      P_unifμ n r (by omega)]
    have hir' : (i : ℝ) ≤ r := by exact_mod_cast hir.le
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have key : ((n : ℝ) - r) * i ≤ ((n : ℝ) - i) * r := by
      nlinarith [mul_le_mul_of_nonneg_left hir' hnpos.le]
    have hL : ((n : ℝ) - r) * (1 / ((n : ℝ) * ((n : ℝ) + 1))) * ((i : ℝ) / n)
        = (((n : ℝ) - r) * i) * (1 / ((n : ℝ) * ((n : ℝ) + 1)) / n) := by ring
    have hR : ((n : ℝ) - i) * (1 / ((n : ℝ) * ((n : ℝ) + 1))) * ((r : ℝ) / n)
        = (((n : ℝ) - i) * r) * (1 / ((n : ℝ) * ((n : ℝ) + 1)) / n) := by ring
    rw [hL, hR]
    exact mul_le_mul_of_nonneg_right key (div_nonneg hc hnpos.le)

variable {ι : Type*} [Fintype ι]
variable (p : ℕ → ι → ℝ) (Φ : ℕ → ℝ → ι → ℝ)

/-- **C12, Remark 3.6(c), finite trees.** In the finite random-map trees of `tree_hr_cx_le_gen`
(no monotonicity), with `N = n + 1` steps and `n ≥ 1`, the average of the prices at the dates
`1, …, n` is dominated by the average at the dates `1, …, n+1` for every `f` with a nondecreasing
subgradient `g`. -/
theorem tree_unif_growing_cx (n : ℕ) (hn : 1 ≤ n) (S0 : ℝ) (hp : ∀ r j, 0 ≤ p r j)
    (hp1 : ∀ r, ∑ j, p r j = 1) (hmart : ∀ r x, ∑ j, p r j * (Φ r x j - x) = 0)
    (f g : ℝ → ℝ) (hg : Monotone g) (hsub : ∀ x y, f x + g x * (y - x) ≤ f y) :
    V p Φ (unifμ n) (unifν n) (fun a _ => f a) (n + 1) 0 0 S0
      ≤ V p Φ (unifμ n) (unifν n) (fun _ b => f b) (n + 1) 0 0 S0 := by
  obtain ⟨h1, h2, h3, h4⟩ := unif_weights_hr n hn
  exact tree_hr_cx_le_gen p Φ (unifμ n) (unifν n) (n + 1) S0 hp hp1 hmart h1 h2 h3 h4 f g hg hsub

end

end AsianOrder
