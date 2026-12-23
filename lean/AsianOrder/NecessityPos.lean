import AsianOrder.Necessity

/-!
# Necessity of the tail condition with a positive initial price (paper: Theorem 3.2, C4)

This file formalizes the direction (ii) ⇒ (iii) of Theorem 3.2 of the paper in the finite-tree
framework of `AsianOrder.Tree`, with a given initial price `s₀ > 0` and multiplicative models
whose returns take two positive values (`3/2` and `1/2` with probability `1/2` each, or the
constant return `1`):

* `tree_necessity_mass`: if the total masses differ (`D μ ν N ≠ 0`), the constant tree
  (all returns `1`) and one of the convex functions `x ↦ x`, `x ↦ -x` violate
  `E f(A_μ) ≤ E f(A_ν)`;
* `tree_necessity_pos`: if the total masses agree and `D μ ν k < 0` for some `k < N`, the tree
  with a single random multiplicative step (returns `3/2`, `1/2`) arriving at the date with `k`
  remaining steps, and the convex function `x ↦ |x - c|` with `c = (Σ μ) s₀`, violate it.
-/

namespace AsianOrder

open Finset

noncomputable section

variable {ι : Type*} [Fintype ι]
variable (p : ℕ → ι → ℝ) (Φ : ℕ → ℝ → ι → ℝ) (μ ν : ℕ → ℝ)

/-- Above a random step, at a general price: deterministic steps only accumulate weights. -/
theorem V_above_gen (F : ℝ → ℝ → ℝ) (k : ℕ) (hΦ : ∀ r, k + 1 < r → ∀ x j, Φ r x j = x)
    (hp1 : ∀ r, ∑ j, p r j = 1) :
    ∀ r, k + 1 ≤ r → ∀ a b x, V p Φ μ ν F r a b x
      = V p Φ μ ν F (k + 1)
          (a + (∑ i ∈ range (r + 1), μ i - ∑ i ∈ range (k + 1 + 1), μ i) * x)
          (b + (∑ i ∈ range (r + 1), ν i - ∑ i ∈ range (k + 1 + 1), ν i) * x) x := by
  intro r
  induction r with
  | zero => intro h; omega
  | succ r ih =>
    intro hr a b x
    rcases Nat.lt_or_ge r (k + 1) with h | h
    · have hrk : r = k := by omega
      subst hrk
      simp only [sub_self, zero_mul, add_zero]
    · rw [V_succ p Φ μ ν F r a b x]
      have e : ∀ j, p (r + 1) j * V p Φ μ ν F r (a + μ (r + 1) * x) (b + ν (r + 1) * x)
            (Φ (r + 1) x j)
          = p (r + 1) j * V p Φ μ ν F (k + 1)
              (a + (∑ i ∈ range (r + 1 + 1), μ i - ∑ i ∈ range (k + 1 + 1), μ i) * x)
              (b + (∑ i ∈ range (r + 1 + 1), ν i - ∑ i ∈ range (k + 1 + 1), ν i) * x) x := by
        intro j
        rw [hΦ (r + 1) (by omega) x j, ih h]
        congr 2
        · rw [Finset.sum_range_succ _ (r + 1)]; ring
        · rw [Finset.sum_range_succ _ (r + 1)]; ring
      rw [Finset.sum_congr rfl (fun j _ => e j), ← Finset.sum_mul, hp1, one_mul]

/-- **C4, total-mass part.** If the total masses differ, the constant tree and `f = id` or
`f = -id` violate the convex order. -/
theorem tree_necessity_mass (N : ℕ) (s0 : ℝ) (hs0 : 0 < s0) (htot : D μ ν N ≠ 0) :
    let p : ℕ → Bool → ℝ := fun _ _ => 1 / 2
    let Φ : ℕ → ℝ → Bool → ℝ := fun _ x _ => x * 1
    (∀ r j, 0 ≤ p r j) ∧ (∀ r, ∑ j, p r j = 1) ∧ (∀ r x, ∑ j, p r j * (Φ r x j - x) = 0) ∧
      (∀ r j, Monotone (fun x => Φ r x j)) ∧
      ∃ f : ℝ → ℝ, ((∀ x, f x = x) ∨ (∀ x, f x = -x)) ∧
        V p Φ μ ν (fun _ b => f b) N 0 0 s0 < V p Φ μ ν (fun a _ => f a) N 0 0 s0 := by
  intro p Φ
  have hp1 : ∀ r, ∑ j, p r j = 1 := by intro r; norm_num [p, Fintype.sum_bool]
  have hconst : ∀ r, r ≤ N → ∀ x j, Φ r x j = x := by intro r _ x j; simp [Φ]
  refine ⟨fun r j => by norm_num [p], hp1, ?_, ?_, ?_⟩
  · intro r x; simp [p, Φ]
  · intro r j x y hxy; simp only [Φ, mul_one]; exact hxy
  · have hV : ∀ F : ℝ → ℝ → ℝ, V p Φ μ ν F N 0 0 s0
        = F ((∑ i ∈ range (N + 1), μ i) * s0) ((∑ i ∈ range (N + 1), ν i) * s0) := by
      intro F
      rw [V_below p Φ μ ν F N hconst hp1 N le_rfl, zero_add, zero_add]
    have hDN : D μ ν N = ∑ i ∈ range (N + 1), ν i - ∑ i ∈ range (N + 1), μ i := by
      simp only [D, Finset.sum_sub_distrib]
    rcases lt_or_gt_of_ne htot with h | h
    · refine ⟨fun x => x, Or.inl (fun x => rfl), ?_⟩
      rw [hV, hV]
      have : (∑ i ∈ range (N + 1), ν i) < ∑ i ∈ range (N + 1), μ i := by linarith
      exact mul_lt_mul_of_pos_right this hs0
    · refine ⟨fun x => -x, Or.inr (fun x => rfl), ?_⟩
      rw [hV, hV]
      have : (∑ i ∈ range (N + 1), μ i) < ∑ i ∈ range (N + 1), ν i := by linarith
      exact neg_lt_neg (mul_lt_mul_of_pos_right this hs0)

/-- **C4, tail part with `s₀ > 0`.** Equal total masses and `D μ ν k < 0` for some `k < N`:
the multiplicative tree with one random step (returns `3/2`, `1/2`, fair coin) arriving at the
date with `k` remaining steps, and `f x = |x - c|` with `c = (Σ μ) s₀`, give
`E f(A_ν) < E f(A_μ)`. -/
theorem tree_necessity_pos (N k : ℕ) (hk : k < N) (s0 : ℝ) (hs0 : 0 < s0)
    (hμ : ∀ r, 0 ≤ μ r) (hν : ∀ r, 0 ≤ ν r) (htot : D μ ν N = 0) (hD : D μ ν k < 0) :
    let p : ℕ → Bool → ℝ := fun _ _ => 1 / 2
    let Φ : ℕ → ℝ → Bool → ℝ := fun r x j => if r = k + 1 then x * cond j (3 / 2) (1 / 2) else x
    let c : ℝ := (∑ i ∈ range (N + 1), μ i) * s0
    (∀ r j, 0 ≤ p r j) ∧ (∀ r, ∑ j, p r j = 1) ∧ (∀ r x, ∑ j, p r j * (Φ r x j - x) = 0) ∧
      (∀ r j, Monotone (fun x => Φ r x j)) ∧ (∀ r x j, 0 < x → 0 < Φ r x j) ∧
      V p Φ μ ν (fun _ b => |b - c|) N 0 0 s0 < V p Φ μ ν (fun a _ => |a - c|) N 0 0 s0 := by
  intro p Φ c
  have hp0 : ∀ r j, 0 ≤ p r j := by intro r j; norm_num [p]
  have hp1 : ∀ r, ∑ j, p r j = 1 := by intro r; norm_num [p, Fintype.sum_bool]
  have hmart : ∀ r x, ∑ j, p r j * (Φ r x j - x) = 0 := by
    intro r x
    simp only [p, Φ, Fintype.sum_bool, Bool.cond_true, Bool.cond_false]
    split_ifs <;> ring
  have hmono : ∀ r j, Monotone (fun x => Φ r x j) := by
    intro r j x y hxy
    simp only [Φ]
    split_ifs
    · cases j <;> simp only [Bool.cond_true, Bool.cond_false] <;> linarith
    · exact hxy
  have hpos : ∀ r x j, 0 < x → 0 < Φ r x j := by
    intro r x j hx
    simp only [Φ]
    split_ifs
    · cases j <;> simp only [Bool.cond_true, Bool.cond_false] <;> linarith
    · exact hx
  have hbelow : ∀ r, r ≤ k → ∀ x j, Φ r x j = x := by
    intro r hr x j
    simp only [Φ]
    rw [if_neg (show r ≠ k + 1 by omega)]
  have habove : ∀ r, k + 1 < r → ∀ x j, Φ r x j = x := by
    intro r hr x j
    simp only [Φ]
    rw [if_neg (show r ≠ k + 1 by omega)]
  have hΦk : ∀ x j, Φ (k + 1) x j = x * cond j (3 / 2) (1 / 2) := by
    intro x j
    simp [Φ]
  have hTeq : (∑ i ∈ range (N + 1), ν i) = ∑ i ∈ range (N + 1), μ i := by
    have : D μ ν N = (∑ i ∈ range (N + 1), ν i) - ∑ i ∈ range (N + 1), μ i := by
      simp only [D, Finset.sum_sub_distrib]
    linarith
  -- the value of `V` for a general payoff
  have hV : ∀ F : ℝ → ℝ → ℝ, V p Φ μ ν F N 0 0 s0
      = 1 / 2 * F ((∑ i ∈ range (N + 1), μ i) * s0 + (∑ i ∈ range (k + 1), μ i) * s0 * (1 / 2))
            ((∑ i ∈ range (N + 1), ν i) * s0 + (∑ i ∈ range (k + 1), ν i) * s0 * (1 / 2))
        + 1 / 2 * F ((∑ i ∈ range (N + 1), μ i) * s0 - (∑ i ∈ range (k + 1), μ i) * s0 * (1 / 2))
            ((∑ i ∈ range (N + 1), ν i) * s0 - (∑ i ∈ range (k + 1), ν i) * s0 * (1 / 2)) := by
    intro F
    have hsμ : ∑ i ∈ range (k + 1 + 1), μ i = (∑ i ∈ range (k + 1), μ i) + μ (k + 1) :=
      Finset.sum_range_succ _ _
    have hsν : ∑ i ∈ range (k + 1 + 1), ν i = (∑ i ∈ range (k + 1), ν i) + ν (k + 1) :=
      Finset.sum_range_succ _ _
    rw [V_above_gen p Φ μ ν F k habove hp1 N (by omega), V_succ p Φ μ ν F k,
      Fintype.sum_bool, V_below p Φ μ ν F k hbelow hp1 k le_rfl,
      V_below p Φ μ ν F k hbelow hp1 k le_rfl, hΦk, hΦk, hsμ, hsν]
    simp only [p, Bool.cond_true, Bool.cond_false]
    congr 3 <;> ring
  have hMμ0 : 0 ≤ ∑ i ∈ range (k + 1), μ i := Finset.sum_nonneg (fun i _ => hμ i)
  have hMν0 : 0 ≤ ∑ i ∈ range (k + 1), ν i := Finset.sum_nonneg (fun i _ => hν i)
  have hDk : D μ ν k = (∑ i ∈ range (k + 1), ν i) - ∑ i ∈ range (k + 1), μ i := by
    simp only [D, Finset.sum_sub_distrib]
  have key : ∀ T M : ℝ, 0 ≤ M →
      1 / 2 * |T * s0 + M * s0 * (1 / 2) - T * s0| + 1 / 2 * |T * s0 - M * s0 * (1 / 2) - T * s0|
        = M * s0 * (1 / 2) := by
    intro T M hM
    have e1 : T * s0 + M * s0 * (1 / 2) - T * s0 = M * s0 * (1 / 2) := by ring
    have e2 : T * s0 - M * s0 * (1 / 2) - T * s0 = -(M * s0 * (1 / 2)) := by ring
    have hnn : 0 ≤ M * s0 * (1 / 2) := mul_nonneg (mul_nonneg hM hs0.le) (by norm_num)
    rw [e1, e2, abs_neg, abs_of_nonneg hnn]
    ring
  have vμ : V p Φ μ ν (fun a _ => |a - c|) N 0 0 s0 = (∑ i ∈ range (k + 1), μ i) * s0 * (1 / 2) := by
    rw [hV]
    exact key (∑ i ∈ range (N + 1), μ i) _ hMμ0
  have vν : V p Φ μ ν (fun _ b => |b - c|) N 0 0 s0 = (∑ i ∈ range (k + 1), ν i) * s0 * (1 / 2) := by
    rw [hV, hTeq]
    exact key (∑ i ∈ range (N + 1), μ i) _ hMν0
  refine ⟨hp0, hp1, hmart, hmono, hpos, ?_⟩
  rw [vμ, vν]
  have hlt : (∑ i ∈ range (k + 1), ν i) < ∑ i ∈ range (k + 1), μ i := by linarith
  have := mul_lt_mul_of_pos_right hlt hs0
  linarith

end

end AsianOrder
