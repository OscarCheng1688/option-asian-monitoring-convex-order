import AsianOrder.HazardRate

/-!
# Theorem 3.5 (C12), sufficiency, in finite random-map trees without monotonicity

Same tree model and backward recursion `V` as in `AsianOrder.Tree` (see its docstring), but
**without** the monotonicity hypothesis on the maps `x ↦ Φ r x j`; the normalisation
`∑ j, p r j = 1` is assumed, so that `V` is the expectation. Dates are indexed by the number `r`
of remaining steps.

`P μ r = ∑_{i ≤ r} μ i` is the tail sum `T_μ(N - r)` of the paper, and `D μ ν r = P ν r - P μ r`.

Hypothesis on the weights (ratio form of condition (iii) of Theorem 3.5): there is `ρ` with
`P ν r = ρ r * P μ r` (stated as `D μ ν r = (ρ r - 1) * P μ r`) for `r < N`, `ρ` nonincreasing in
the number of remaining steps (i.e. nondecreasing in the date), `ρ r ≥ 1` for `r < N`, and equal
total masses `D μ ν N = 0`. When all tails of `μ` are positive this is equivalent to (iii); it
excludes the case in which `ν` charges dates after the last date charged by `μ` (`P μ r = 0 <
P ν r`), which the paper's theorem covers. No sign condition on the weights is needed here.

Proof (first-order, not the interpolation of the paper): with `g` a nondecreasing subgradient of
`f`, `E f(A_ν) - E f(A_μ) ≥ E[g(A_μ)(A_ν - A_μ)]`, and backward induction (`key_hr`) shows
`E[g(A_μ)(A_ν - A_μ) | node] ≥ (b - a + D r x) E[g(A_μ) | node] + κ M`, where
`M = E[g(A_μ)(A_μ - a - P μ r x) | node] ≥ 0` (`M_nonneg`, a Chebyshev inequality for the
centred future part of `A_μ`), for every `κ ≤ ρ i - 1`, `i < r`.
-/

namespace AsianOrder

open Finset

noncomputable section

variable {ι : Type*} [Fintype ι]
variable (p : ℕ → ι → ℝ) (Φ : ℕ → ℝ → ι → ℝ) (μ ν : ℕ → ℝ)

/-- Partial sum `∑_{i ≤ r} μ i` (tail sum of the paper at the date with `r` remaining steps). -/
def P (w : ℕ → ℝ) (r : ℕ) : ℝ := ∑ i ∈ range (r + 1), w i

theorem P_succ (w : ℕ → ℝ) (r : ℕ) : P w (r + 1) = P w r + w (r + 1) := by
  rw [P, P, Finset.sum_range_succ _ (r + 1)]

/-- Linearity of the recursion. -/
theorem V_lin (F G H : ℝ → ℝ → ℝ) (c : ℝ) (hH : ∀ a b, H a b = F a b + c * G a b) :
    ∀ r a b x, V p Φ μ ν H r a b x = V p Φ μ ν F r a b x + c * V p Φ μ ν G r a b x := by
  intro r
  induction r with
  | zero => intro a b x; simp only [V]; exact hH _ _
  | succ r ih =>
    intro a b x
    simp only [V]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [ih]
    ring

theorem V_const (hp1 : ∀ r, ∑ j, p r j = 1) (c : ℝ) :
    ∀ r a b x, V p Φ μ ν (fun _ _ => c) r a b x = c := by
  intro r
  induction r with
  | zero => intro a b x; rfl
  | succ r ih =>
    intro a b x
    simp only [V, ih]
    rw [← Finset.sum_mul, hp1, one_mul]

/-- The conditional mean of `A_μ`: `E[a + Σ_{i ≤ r} μ_i S_i | S = x] = a + P μ r * x`. -/
theorem V_id (hp1 : ∀ r, ∑ j, p r j = 1) (hmart : ∀ r x, ∑ j, p r j * (Φ r x j - x) = 0) :
    ∀ r a b x, V p Φ μ ν (fun A _ => A) r a b x = a + P μ r * x := by
  intro r
  induction r with
  | zero =>
    intro a b x
    simp [V, P]
  | succ r ih =>
    intro a b x
    simp only [V, ih]
    have h1 : ∑ j, p (r + 1) j * Φ (r + 1) x j = x := by
      have hm := hmart (r + 1) x
      have e : ∑ j, p (r + 1) j * (Φ (r + 1) x j - x)
          = ∑ j, p (r + 1) j * Φ (r + 1) x j - (∑ j, p (r + 1) j) * x := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [e, hp1] at hm
      linarith
    have e2 : ∑ j, p (r + 1) j * (a + μ (r + 1) * x + P μ r * Φ (r + 1) x j)
        = (∑ j, p (r + 1) j) * (a + μ (r + 1) * x) + P μ r * ∑ j, p (r + 1) j * Φ (r + 1) x j := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [e2, h1, hp1, P_succ]
    ring

/-- Chebyshev inequality for the centred future part of `A_μ`. -/
theorem M_nonneg (hp : ∀ r j, 0 ≤ p r j) (hp1 : ∀ r, ∑ j, p r j = 1)
    (hmart : ∀ r x, ∑ j, p r j * (Φ r x j - x) = 0) (g : ℝ → ℝ) (hg : Monotone g) :
    ∀ r a b x, 0 ≤ V p Φ μ ν (fun A _ => g A * (A - (a + P μ r * x))) r a b x := by
  intro r a b x
  have hsplit := V_lin p Φ μ ν (fun A _ => (g A - g (a + P μ r * x)) * (A - (a + P μ r * x)))
    (fun A _ => A - (a + P μ r * x)) (fun A _ => g A * (A - (a + P μ r * x)))
    (g (a + P μ r * x)) (fun A B => by
      show g A * (A - (a + P μ r * x))
        = (g A - g (a + P μ r * x)) * (A - (a + P μ r * x)) + g (a + P μ r * x) * (A - (a + P μ r * x))
      ring) r a b x
  have hcent := V_lin p Φ μ ν (fun A _ => A) (fun _ _ => (1 : ℝ)) (fun A _ => A - (a + P μ r * x))
    (-(a + P μ r * x)) (fun A B => by
      show A - (a + P μ r * x) = A + -(a + P μ r * x) * 1
      ring) r a b x
  rw [V_id p Φ μ ν hp1 hmart, V_const p Φ μ ν hp1] at hcent
  have hpos : 0 ≤ V p Φ μ ν (fun A _ => (g A - g (a + P μ r * x)) * (A - (a + P μ r * x))) r a b x := by
    have hm := V_mono p Φ μ ν hp (fun _ _ => (0 : ℝ))
      (fun A _ => (g A - g (a + P μ r * x)) * (A - (a + P μ r * x)))
      (fun A B => by
        show (0 : ℝ) ≤ (g A - g (a + P μ r * x)) * (A - (a + P μ r * x))
        rcases le_total A (a + P μ r * x) with h | h
        · have h1 := hg h
          nlinarith
        · have h1 := hg h
          nlinarith) r a b x
    rwa [V_zero] at hm
  rw [hsplit, hcent]
  nlinarith

/-- One-step recursion of the centred quantity `M`. -/
theorem M_succ (g : ℝ → ℝ) (r : ℕ) (a b x : ℝ) :
    V p Φ μ ν (fun A _ => g A * (A - (a + P μ (r + 1) * x))) (r + 1) a b x
      = ∑ j, p (r + 1) j *
          (V p Φ μ ν (fun A _ => g A * (A - ((a + μ (r + 1) * x) + P μ r * Φ (r + 1) x j))) r
              (a + μ (r + 1) * x) (b + ν (r + 1) * x) (Φ (r + 1) x j)
            + P μ r * (Φ (r + 1) x j - x) *
              V p Φ μ ν (fun A _ => g A) r (a + μ (r + 1) * x) (b + ν (r + 1) * x) (Φ (r + 1) x j)) := by
  simp only [V]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  apply V_lin p Φ μ ν _ (fun A _ => g A) _ (P μ r * (Φ (r + 1) x j - x))
  intro A B
  show g A * (A - (a + P μ (r + 1) * x))
    = g A * (A - ((a + μ (r + 1) * x) + P μ r * Φ (r + 1) x j)) + P μ r * (Φ (r + 1) x j - x) * g A
  rw [P_succ]
  ring

/-- Backward induction for Theorem 3.5 (sufficiency). -/
theorem key_hr (N : ℕ) (hp : ∀ r j, 0 ≤ p r j) (hp1 : ∀ r, ∑ j, p r j = 1)
    (hmart : ∀ r x, ∑ j, p r j * (Φ r x j - x) = 0) (ρ : ℕ → ℝ)
    (hρ : ∀ r, r < N → D μ ν r = (ρ r - 1) * P μ r)
    (hanti : ∀ i j, i ≤ j → j < N → ρ j ≤ ρ i) (g : ℝ → ℝ) (hg : Monotone g) :
    ∀ r, r ≤ N → ∀ κ : ℝ, (∀ i, i < r → κ ≤ ρ i - 1) → ∀ a b x,
      (b - a + D μ ν r * x) * V p Φ μ ν (fun A _ => g A) r a b x
        + κ * V p Φ μ ν (fun A _ => g A * (A - (a + P μ r * x))) r a b x
        ≤ V p Φ μ ν (fun A B => g A * (B - A)) r a b x := by
  intro r
  induction r with
  | zero =>
    intro _ κ _ a b x
    apply le_of_eq
    simp only [V, D, P, zero_add, Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  | succ r ih =>
    intro hr κ hκ a b x
    have hrN : r ≤ N := by omega
    have hrlt : r < N := by omega
    have hDr : D μ ν r = (ρ r - 1) * P μ r := hρ r hrlt
    have hDsucc : D μ ν (r + 1) = D μ ν r + (ν (r + 1) - μ (r + 1)) := by
      rw [D, D, Finset.sum_range_succ _ (r + 1)]
    have hIH := ih hrN (ρ r - 1) (fun i hi => by
      have := hanti i r (le_of_lt hi) hrlt
      linarith)
    have hstep : ∀ j ∈ (Finset.univ : Finset ι),
        p (r + 1) j * ((b + ν (r + 1) * x - (a + μ (r + 1) * x) + D μ ν r * Φ (r + 1) x j)
            * V p Φ μ ν (fun A _ => g A) r (a + μ (r + 1) * x) (b + ν (r + 1) * x) (Φ (r + 1) x j)
          + (ρ r - 1) * V p Φ μ ν
              (fun A _ => g A * (A - ((a + μ (r + 1) * x) + P μ r * Φ (r + 1) x j))) r
              (a + μ (r + 1) * x) (b + ν (r + 1) * x) (Φ (r + 1) x j))
        ≤ p (r + 1) j * V p Φ μ ν (fun A B => g A * (B - A)) r
              (a + μ (r + 1) * x) (b + ν (r + 1) * x) (Φ (r + 1) x j) := by
      intro j _
      exact mul_le_mul_of_nonneg_left (hIH _ _ _) (hp _ _)
    have hsum := Finset.sum_le_sum hstep
    have alg : ∀ j, p (r + 1) j * ((b + ν (r + 1) * x - (a + μ (r + 1) * x) + D μ ν r * Φ (r + 1) x j)
            * V p Φ μ ν (fun A _ => g A) r (a + μ (r + 1) * x) (b + ν (r + 1) * x) (Φ (r + 1) x j)
          + (ρ r - 1) * V p Φ μ ν
              (fun A _ => g A * (A - ((a + μ (r + 1) * x) + P μ r * Φ (r + 1) x j))) r
              (a + μ (r + 1) * x) (b + ν (r + 1) * x) (Φ (r + 1) x j))
        = (b - a + D μ ν (r + 1) * x) * (p (r + 1) j *
            V p Φ μ ν (fun A _ => g A) r (a + μ (r + 1) * x) (b + ν (r + 1) * x) (Φ (r + 1) x j))
          + (ρ r - 1) * (p (r + 1) j *
            (V p Φ μ ν (fun A _ => g A * (A - ((a + μ (r + 1) * x) + P μ r * Φ (r + 1) x j))) r
                (a + μ (r + 1) * x) (b + ν (r + 1) * x) (Φ (r + 1) x j)
              + P μ r * (Φ (r + 1) x j - x) *
                V p Φ μ ν (fun A _ => g A) r (a + μ (r + 1) * x) (b + ν (r + 1) * x)
                  (Φ (r + 1) x j))) := by
      intro j
      rw [hDsucc, hDr]
      ring
    rw [Finset.sum_congr rfl (fun j _ => alg j), Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← M_succ p Φ μ ν g r a b x] at hsum
    have hG : V p Φ μ ν (fun A _ => g A) (r + 1) a b x
        = ∑ j, p (r + 1) j *
            V p Φ μ ν (fun A _ => g A) r (a + μ (r + 1) * x) (b + ν (r + 1) * x) (Φ (r + 1) x j) := by
      simp only [V]
    have hQ : V p Φ μ ν (fun A B => g A * (B - A)) (r + 1) a b x
        = ∑ j, p (r + 1) j * V p Φ μ ν (fun A B => g A * (B - A)) r
            (a + μ (r + 1) * x) (b + ν (r + 1) * x) (Φ (r + 1) x j) := by
      simp only [V]
    rw [← hG, ← hQ] at hsum
    have hMnn := M_nonneg p Φ μ ν hp hp1 hmart g hg (r + 1) a b x
    have hk : κ ≤ ρ r - 1 := hκ r (Nat.lt_succ_self r)
    have h6 := mul_le_mul_of_nonneg_right hk hMnn
    linarith

/-- **C12 (sufficiency), finite trees without monotonicity.** Under the ratio form of the
hazard-rate condition, `E f(A_μ) ≤ E f(A_ν)` for every `f` with a nondecreasing subgradient. -/
theorem tree_hr_cx_le (N : ℕ) (S0 : ℝ) (hp : ∀ r j, 0 ≤ p r j) (hp1 : ∀ r, ∑ j, p r j = 1)
    (hmart : ∀ r x, ∑ j, p r j * (Φ r x j - x) = 0) (ρ : ℕ → ℝ)
    (hρ : ∀ r, r < N → D μ ν r = (ρ r - 1) * P μ r)
    (hanti : ∀ i j, i ≤ j → j < N → ρ j ≤ ρ i) (hρ1 : ∀ r, r < N → 1 ≤ ρ r)
    (htot : D μ ν N = 0)
    (f g : ℝ → ℝ) (hg : Monotone g) (hsub : ∀ x y, f x + g x * (y - x) ≤ f y) :
    V p Φ μ ν (fun a _ => f a) N 0 0 S0 ≤ V p Φ μ ν (fun _ b => f b) N 0 0 S0 := by
  have h1 : V p Φ μ ν (fun a b => g a * (b - a)) N 0 0 S0
      ≤ V p Φ μ ν (fun a b => f b - f a) N 0 0 S0 :=
    V_mono p Φ μ ν hp (fun a b => g a * (b - a)) (fun a b => f b - f a)
      (fun a b => by show g a * (b - a) ≤ f b - f a; have := hsub a b; linarith) N 0 0 S0
  have h2 := key_hr p Φ μ ν N hp hp1 hmart ρ hρ hanti g hg N le_rfl 0
    (fun i hi => by have := hρ1 i hi; linarith) 0 0 S0
  rw [htot] at h2
  have h3 : V p Φ μ ν (fun a b => f b - f a) N 0 0 S0
      = V p Φ μ ν (fun _ b => f b) N 0 0 S0 - V p Φ μ ν (fun a _ => f a) N 0 0 S0 :=
    V_sub p Φ μ ν (fun _ b => f b) (fun a _ => f a) N 0 0 S0
  rw [h3] at h1
  simp only [sub_self, zero_mul, zero_add] at h2
  linarith

/-- Weights for the satisfiability example: dates `0,1,2` (remaining steps `2,1,0`);
`μ` = average of the prices at dates `1` and `2`, `ν` = price at date `2`. -/
def hrμ : ℕ → ℝ := fun r => if r ≤ 1 then 1 / 2 else 0
def hrν : ℕ → ℝ := fun r => if r = 0 then 1 else 0
def hrρ : ℕ → ℝ := fun r => if r = 0 then 2 else 1

/-- The weight hypotheses of `tree_hr_cx_le` are satisfiable (`N = 2`). -/
theorem hr_example_weights :
    (∀ r, r < 2 → D hrμ hrν r = (hrρ r - 1) * P hrμ r) ∧
    (∀ i j, i ≤ j → j < 2 → hrρ j ≤ hrρ i) ∧ (∀ r, r < 2 → 1 ≤ hrρ r) ∧ D hrμ hrν 2 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    interval_cases r <;> norm_num [D, P, hrμ, hrν, hrρ, Finset.sum_range_succ]
  · intro i j hij hj
    interval_cases j <;> interval_cases i <;> norm_num [hrρ]
  · intro r hr
    interval_cases r <;> norm_num [hrρ]
  · norm_num [D, hrμ, hrν, Finset.sum_range_succ]

/-- The tree hypotheses of `tree_hr_cx_le` are satisfiable: fair coin, `Φ r x j = x ± 1`. -/
theorem hr_example_tree :
    (∀ r (j : Bool), 0 ≤ (fun (_ : ℕ) (_ : Bool) => (1 / 2 : ℝ)) r j) ∧
    (∀ r, ∑ j : Bool, (fun (_ : ℕ) (_ : Bool) => (1 / 2 : ℝ)) r j = 1) ∧
    (∀ r x, ∑ j : Bool, (fun (_ : ℕ) (_ : Bool) => (1 / 2 : ℝ)) r j *
      ((fun (_ : ℕ) (x : ℝ) (j : Bool) => if j then x + 1 else x - 1) r x j - x) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r j; norm_num
  · intro r; norm_num [Fintype.sum_bool]
  · intro r x; norm_num [Fintype.sum_bool] <;> ring

end

end AsianOrder
