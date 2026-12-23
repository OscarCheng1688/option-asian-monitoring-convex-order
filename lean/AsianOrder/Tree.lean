import AsianOrder.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Monotone.Basic

/-!
# Convex order of weighted averages in a finite monotone tree (paper: Theorem 3.1, C3)

## The model ("monotone random-map tree")

The noise takes values in a finite type `ι`. The horizon is `N` steps. Dates are indexed by the
number `r` of *remaining* steps: the initial date `0` of the paper has `r = N`, the final date
`N` has `r = 0`; the date with `r` remaining steps is the paper's date `N - r`.

* `p r j ≥ 0`, `∑ j, p r j = 1`: law of the noise used on the step that leaves the date with
  `r` remaining steps (`1 ≤ r ≤ N`); the noises of different steps are independent.
* `Φ r x j`: the price at the next date if the current price is `x` and the noise is `j`.
* martingale property: `∑ j, p r j * (Φ r x j - x) = 0` for all `x`.
* monotonicity: `x ↦ Φ r x j` is nondecreasing for each `r, j`.

Independent-return models (`Φ r x j = x * R r j`, `R ≥ 0`; e.g. the CRR tree with zero interest
rate) and independent-increment models (`Φ r x j = x + c r j`) are of this form.

The weights are `μ r, ν r ≥ 0` (weight of the date with `r` remaining steps), and
`A_μ = ∑_{r=0}^{N} μ r * S(date with r remaining steps)`.

## Expectations by backward recursion

`V F r a b x` is the expectation of `F (a + Σ μ·S) (b + Σ ν·S)`, where the sums run over the
dates with `r, r-1, …, 0` remaining steps, given that the price at the date with `r` remaining
steps is `x`. Hence `V F N 0 0 S₀ = E[F(A_μ, A_ν)]`; in particular
`V (fun a _ => f a) N 0 0 S₀ = E f(A_μ)` and `V (fun _ b => f b) N 0 0 S₀ = E f(A_ν)`.
When `∑ j, p r j = 1` for every `r`, this recursion *is* the expectation in the product-noise
tree (tower property), and we take it as the definition. The normalisation `∑ j, p r j = 1` is
not needed as a hypothesis of the theorems below (they hold for any nonnegative `p`), but only
under it is `V` an expectation.

## Hypothesis on the weights

`D r = ∑_{i=0}^{r} (ν i - μ i)` is the difference of the tail sums `T_ν - T_μ` at the date with
`r` remaining steps (`T_μ(k) = ∑_{i ≥ k} μ_i` in the paper's date indexing).
The paper's hypothesis `T_μ(k) ≤ T_ν(k)` for `1 ≤ k ≤ N` is `0 ≤ D r` for `r < N`;
equal total mass is `D N = 0`.

## Results

* `tree_cx_le` (C3(a)): for every `f` with a nondecreasing subgradient `g`
  (`f x + g x * (y - x) ≤ f y`; every convex `f : ℝ → ℝ` has one, e.g. its right derivative),
  `E f(A_μ) ≤ E f(A_ν)`.
* `tree_icx_le` (C3(b)): if `0 ≤ D N`, `S₀ ≥ 0` and `g ≥ 0` (nondecreasing `f`), the same.
* `call_subgrad`, `call_g_mono`, `tree_call_le`: the call payoff `max (x - K) 0` with
  `g x = 1_{K < x}`.
* `example_hyps`: the hypotheses are satisfiable (a two-step CRR-type tree).
-/

namespace AsianOrder

open Finset

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Backward recursion computing `E[F(A_μ, A_ν)]` in the tree (see module docstring). -/
def V (p : ℕ → ι → ℝ) (Φ : ℕ → ℝ → ι → ℝ) (μ ν : ℕ → ℝ) (F : ℝ → ℝ → ℝ) :
    ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, a, b, x => F (a + μ 0 * x) (b + ν 0 * x)
  | r + 1, a, b, x =>
      ∑ j, p (r + 1) j * V p Φ μ ν F r (a + μ (r + 1) * x) (b + ν (r + 1) * x) (Φ (r + 1) x j)

/-- Difference of tail sums at the date with `r` remaining steps. -/
def D (μ ν : ℕ → ℝ) (r : ℕ) : ℝ := ∑ i ∈ range (r + 1), (ν i - μ i)

variable (p : ℕ → ι → ℝ) (Φ : ℕ → ℝ → ι → ℝ) (μ ν : ℕ → ℝ)

theorem V_mono (hp : ∀ r j, 0 ≤ p r j) (F G : ℝ → ℝ → ℝ) (hFG : ∀ a b, F a b ≤ G a b) :
    ∀ r a b x, V p Φ μ ν F r a b x ≤ V p Φ μ ν G r a b x := by
  intro r
  induction r with
  | zero => intro a b x; exact hFG _ _
  | succ r ih =>
    intro a b x
    simp only [V]
    apply Finset.sum_le_sum
    intro j _
    exact mul_le_mul_of_nonneg_left (ih _ _ _) (hp _ _)

theorem V_sub (F G : ℝ → ℝ → ℝ) :
    ∀ r a b x, V p Φ μ ν (fun a b => F a b - G a b) r a b x
      = V p Φ μ ν F r a b x - V p Φ μ ν G r a b x := by
  intro r
  induction r with
  | zero => intro a b x; rfl
  | succ r ih =>
    intro a b x
    simp only [V]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [ih]
    ring

theorem V_zero : ∀ r a b x, V p Φ μ ν (fun _ _ => (0 : ℝ)) r a b x = 0 := by
  intro r
  induction r with
  | zero => intro a b x; rfl
  | succ r ih =>
    intro a b x
    simp only [V, ih, mul_zero, Finset.sum_const_zero]

/-- The conditional expectation of `g(A_μ)` is nondecreasing in the accumulated value and in
the current price. -/
theorem H_mono (hp : ∀ r j, 0 ≤ p r j) (hΦ : ∀ r j, Monotone (fun x => Φ r x j))
    (hμ : ∀ r, 0 ≤ μ r) (g : ℝ → ℝ) (hg : Monotone g) :
    ∀ r a a' b b' x x', a ≤ a' → x ≤ x' →
      V p Φ μ ν (fun a _ => g a) r a b x ≤ V p Φ μ ν (fun a _ => g a) r a' b' x' := by
  intro r
  induction r with
  | zero =>
    intro a a' b b' x x' ha hx
    simp only [V]
    exact hg (add_le_add ha (mul_le_mul_of_nonneg_left hx (hμ 0)))
  | succ r ih =>
    intro a a' b b' x x' ha hx
    simp only [V]
    apply Finset.sum_le_sum
    intro j _
    refine mul_le_mul_of_nonneg_left ?_ (hp _ _)
    exact ih _ _ _ _ _ _ (add_le_add ha (mul_le_mul_of_nonneg_left hx (hμ _))) (hΦ _ _ hx)

/-- Key estimate: `E[g(A_μ)(A_ν - A_μ) | state] ≥ (b - a + D r · x) · E[g(A_μ) | state]`. -/
theorem key_estimate (N : ℕ) (hp : ∀ r j, 0 ≤ p r j)
    (hmart : ∀ r x, ∑ j, p r j * (Φ r x j - x) = 0)
    (hΦ : ∀ r j, Monotone (fun x => Φ r x j)) (hμ : ∀ r, 0 ≤ μ r)
    (hD : ∀ r, r < N → 0 ≤ D μ ν r) (g : ℝ → ℝ) (hg : Monotone g) :
    ∀ r, r ≤ N → ∀ a b x,
      (b - a + D μ ν r * x) * V p Φ μ ν (fun a _ => g a) r a b x
        ≤ V p Φ μ ν (fun a b => g a * (b - a)) r a b x := by
  intro r
  induction r with
  | zero =>
    intro _ a b x
    apply le_of_eq
    simp only [V, D, zero_add, Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  | succ r ih =>
    intro hr a b x
    have hrN : r ≤ N := by omega
    have hDr : 0 ≤ D μ ν r := hD r (by omega)
    set a' := a + μ (r + 1) * x with ha'
    set b' := b + ν (r + 1) * x with hb'
    have hDsucc : D μ ν (r + 1) = D μ ν r + (ν (r + 1) - μ (r + 1)) := by
      rw [D, D, Finset.sum_range_succ _ (r + 1)]
    -- abbreviations for the conditional expectations at the next date
    set H : ι → ℝ := fun j => V p Φ μ ν (fun a _ => g a) r a' b' (Φ (r + 1) x j) with hH
    have step1 : ∑ j, p (r + 1) j * ((b' - a' + D μ ν r * Φ (r + 1) x j) * H j)
        ≤ V p Φ μ ν (fun a b => g a * (b - a)) (r + 1) a b x := by
      simp only [V]
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left (ih hrN a' b' _) (hp _ _)
    have alg : ∀ j, p (r + 1) j * ((b' - a' + D μ ν r * Φ (r + 1) x j) * H j)
        = (b - a + D μ ν (r + 1) * x) * (p (r + 1) j * H j)
          + D μ ν r * (p (r + 1) j * H j * (Φ (r + 1) x j - x)) := by
      intro j
      rw [hDsucc, ha', hb']
      ring
    have hsum : ∑ j, p (r + 1) j * ((b' - a' + D μ ν r * Φ (r + 1) x j) * H j)
        = (b - a + D μ ν (r + 1) * x) * ∑ j, p (r + 1) j * H j
          + D μ ν r * ∑ j, p (r + 1) j * H j * (Φ (r + 1) x j - x) := by
      rw [Finset.sum_congr rfl (fun j _ => alg j), Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum]
    have hcheb : 0 ≤ ∑ j, p (r + 1) j * H j * (Φ (r + 1) x j - x) := by
      have hmono : Monotone (fun y => V p Φ μ ν (fun a _ => g a) r a' b' y) := by
        intro y y' hyy
        exact H_mono p Φ μ ν hp hΦ hμ g hg r a' a' b' b' y y' le_rfl hyy
      exact chebyshev_step Finset.univ (p (r + 1)) (Φ (r + 1) x)
        (fun y => V p Φ μ ν (fun a _ => g a) r a' b' y) x hmono
        (fun j _ => hp _ _) (hmart _ _)
    have hVg : V p Φ μ ν (fun a _ => g a) (r + 1) a b x = ∑ j, p (r + 1) j * H j := by
      simp only [V, hH, ha', hb']
    rw [hVg]
    have := mul_nonneg hDr hcheb
    linarith

/-- **C3(a).** Convex order: equal total mass and dominated tail sums. -/
theorem tree_cx_le (N : ℕ) (S0 : ℝ) (hp : ∀ r j, 0 ≤ p r j)
    (hmart : ∀ r x, ∑ j, p r j * (Φ r x j - x) = 0)
    (hΦ : ∀ r j, Monotone (fun x => Φ r x j)) (hμ : ∀ r, 0 ≤ μ r)
    (hD : ∀ r, r < N → 0 ≤ D μ ν r) (htot : D μ ν N = 0)
    (f g : ℝ → ℝ) (hg : Monotone g) (hsub : ∀ x y, f x + g x * (y - x) ≤ f y) :
    V p Φ μ ν (fun a _ => f a) N 0 0 S0 ≤ V p Φ μ ν (fun _ b => f b) N 0 0 S0 := by
  have h1 : V p Φ μ ν (fun a b => g a * (b - a)) N 0 0 S0
      ≤ V p Φ μ ν (fun a b => f b - f a) N 0 0 S0 :=
    V_mono p Φ μ ν hp (fun a b => g a * (b - a)) (fun a b => f b - f a)
      (fun a b => by show g a * (b - a) ≤ f b - f a; have := hsub a b; linarith) N 0 0 S0
  have h2 := key_estimate p Φ μ ν N hp hmart hΦ hμ hD g hg N le_rfl 0 0 S0
  rw [htot] at h2
  have h3 : V p Φ μ ν (fun a b => f b - f a) N 0 0 S0
      = V p Φ μ ν (fun _ b => f b) N 0 0 S0 - V p Φ μ ν (fun a _ => f a) N 0 0 S0 :=
    V_sub p Φ μ ν (fun _ b => f b) (fun a _ => f a) N 0 0 S0
  rw [h3] at h1
  simp only [sub_self, zero_mul, zero_add] at h2
  linarith

/-- **C3(b).** Increasing convex order: dominated tail sums including the total mass,
nonnegative initial price and nondecreasing `f` (`g ≥ 0`). -/
theorem tree_icx_le (N : ℕ) (S0 : ℝ) (hS0 : 0 ≤ S0) (hp : ∀ r j, 0 ≤ p r j)
    (hmart : ∀ r x, ∑ j, p r j * (Φ r x j - x) = 0)
    (hΦ : ∀ r j, Monotone (fun x => Φ r x j)) (hμ : ∀ r, 0 ≤ μ r)
    (hD : ∀ r, r < N → 0 ≤ D μ ν r) (htot : 0 ≤ D μ ν N)
    (f g : ℝ → ℝ) (hg : Monotone g) (hg0 : ∀ x, 0 ≤ g x)
    (hsub : ∀ x y, f x + g x * (y - x) ≤ f y) :
    V p Φ μ ν (fun a _ => f a) N 0 0 S0 ≤ V p Φ μ ν (fun _ b => f b) N 0 0 S0 := by
  have h1 : V p Φ μ ν (fun a b => g a * (b - a)) N 0 0 S0
      ≤ V p Φ μ ν (fun a b => f b - f a) N 0 0 S0 :=
    V_mono p Φ μ ν hp (fun a b => g a * (b - a)) (fun a b => f b - f a)
      (fun a b => by show g a * (b - a) ≤ f b - f a; have := hsub a b; linarith) N 0 0 S0
  have h2 := key_estimate p Φ μ ν N hp hmart hΦ hμ hD g hg N le_rfl 0 0 S0
  have h3 : V p Φ μ ν (fun a b => f b - f a) N 0 0 S0
      = V p Φ μ ν (fun _ b => f b) N 0 0 S0 - V p Φ μ ν (fun a _ => f a) N 0 0 S0 :=
    V_sub p Φ μ ν (fun _ b => f b) (fun a _ => f a) N 0 0 S0
  rw [h3] at h1
  have hH : 0 ≤ V p Φ μ ν (fun a _ => g a) N 0 0 S0 := by
    have := V_mono p Φ μ ν hp (fun _ _ => (0 : ℝ)) (fun a _ => g a) (fun a _ => hg0 a) N 0 0 S0
    rwa [V_zero] at this
  have h4 : 0 ≤ (0 - 0 + D μ ν N * S0) * V p Φ μ ν (fun a _ => g a) N 0 0 S0 := by
    refine mul_nonneg ?_ hH
    simp only [sub_self, zero_add]
    exact mul_nonneg htot hS0
  linarith

/-- Subgradient inequality for the call payoff. -/
theorem call_subgrad (K x y : ℝ) :
    max (x - K) 0 + (if K < x then (1 : ℝ) else 0) * (y - x) ≤ max (y - K) 0 := by
  by_cases h : K < x
  · rw [if_pos h, max_eq_left (show (0 : ℝ) ≤ x - K by linarith), one_mul]
    have := le_max_left (y - K) 0
    linarith
  · rw [if_neg h, max_eq_right (show x - K ≤ 0 by linarith [not_lt.mp h]), zero_mul, add_zero]
    exact le_max_right _ _

theorem call_g_mono (K : ℝ) : Monotone (fun x : ℝ => if K < x then (1 : ℝ) else 0) := by
  intro x y hxy
  by_cases h1 : K < x
  · have h2 : K < y := lt_of_lt_of_le h1 hxy
    simp [h1, h2]
  · by_cases h2 : K < y <;> simp [h1, h2]

/-- **C3(a), calls.** Call prices on the averages are ordered. -/
theorem tree_call_le (N : ℕ) (S0 K : ℝ) (hp : ∀ r j, 0 ≤ p r j)
    (hmart : ∀ r x, ∑ j, p r j * (Φ r x j - x) = 0)
    (hΦ : ∀ r j, Monotone (fun x => Φ r x j)) (hμ : ∀ r, 0 ≤ μ r)
    (hD : ∀ r, r < N → 0 ≤ D μ ν r) (htot : D μ ν N = 0) :
    V p Φ μ ν (fun a _ => max (a - K) 0) N 0 0 S0
      ≤ V p Φ μ ν (fun _ b => max (b - K) 0) N 0 0 S0 :=
  tree_cx_le p Φ μ ν N S0 hp hmart hΦ hμ hD htot (fun x => max (x - K) 0)
    (fun x => if K < x then (1 : ℝ) else 0) (call_g_mono K) (call_subgrad K)

/-- Satisfiability of the hypotheses of `tree_cx_le`: a two-step multiplicative tree with
up factor `2`, down factor `1/2`, up probability `1/3` (zero interest rate, martingale),
`μ` = equal weights on the dates `1, 2` (remaining steps `1, 0`), `ν` = unit weight on the
final date. This is `(S₁ + S₂)/2 ≤cx S₂`. -/
theorem example_hyps :
    let p : ℕ → Bool → ℝ := fun _ j => cond j (1 / 3) (2 / 3)
    let Φ : ℕ → ℝ → Bool → ℝ := fun _ x j => x * cond j 2 (1 / 2)
    let μ : ℕ → ℝ := fun r => if r ≤ 1 then 1 / 2 else 0
    let ν : ℕ → ℝ := fun r => if r = 0 then 1 else 0
    (∀ r j, 0 ≤ p r j) ∧ (∀ r, ∑ j, p r j = 1) ∧ (∀ r x, ∑ j, p r j * (Φ r x j - x) = 0) ∧
      (∀ r j, Monotone (fun x => Φ r x j)) ∧ (∀ r, 0 ≤ μ r) ∧ (∀ r, 0 ≤ ν r) ∧
      (∀ r, r < 2 → 0 ≤ D μ ν r) ∧ D μ ν 2 = 0 := by
  intro p Φ μ ν
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r j; cases j <;> norm_num [p]
  · intro r; norm_num [p, Fintype.sum_bool]
  · intro r x; simp only [p, Φ, Fintype.sum_bool, Bool.cond_true, Bool.cond_false]; ring
  · intro r j x y hxy
    cases j <;> simp only [Φ, Bool.cond_true, Bool.cond_false] <;> linarith
  · intro r; simp only [μ]; split_ifs <;> norm_num
  · intro r; simp only [ν]; split_ifs <;> norm_num
  · intro r hr
    interval_cases r <;> norm_num [D, μ, ν, Finset.sum_range_succ]
  · norm_num [D, μ, ν, Finset.sum_range_succ]

end

end AsianOrder
