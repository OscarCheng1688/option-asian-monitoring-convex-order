import AsianOrder.Tree

/-!
# Necessity of the tail condition (paper: Theorem 3.2, C4, finite-tree version)

If the tail-sum condition of `tree_cx_le` is violated at some date, i.e. `D μ ν k < 0` for some
`k < N` (in the paper: `T_μ(N - k) > T_ν(N - k)` with `N - k ≥ 1`), then there is a tree whose
`(p, Φ)` satisfy all hypotheses of `tree_cx_le` on `(p, Φ)` (the weight hypothesis fails by
assumption), started at `S₀ = 0`, in which `E |A_ν| < E |A_μ|`. Since `|·|` is convex,
`A_μ ≤cx A_ν` fails. This is weaker than Theorem 3.2 of the paper in two respects: the witness
starts at `0` (not at a given `s₀ > 0`) and uses an additive step, and the equal-total-mass part
of the necessity is not formalized.

The tree: `S₀ = 0`, a single fair `± 1` step (the step arriving at the date with `k` remaining
steps), all other steps deterministic. This is an independent-increment tree (Example 2.2(b) of the
paper). The paper's proof uses the multiplicative version with positive prices; the argument is
the same.
-/

namespace AsianOrder

open Finset

noncomputable section

variable {ι : Type*} [Fintype ι]
variable (p : ℕ → ι → ℝ) (Φ : ℕ → ℝ → ι → ℝ) (μ ν : ℕ → ℝ)

/-- One step of the recursion (definitional). -/
theorem V_succ (F : ℝ → ℝ → ℝ) (r : ℕ) (a b x : ℝ) :
    V p Φ μ ν F (r + 1) a b x
      = ∑ j, p (r + 1) j * V p Φ μ ν F r (a + μ (r + 1) * x) (b + ν (r + 1) * x) (Φ (r + 1) x j) :=
  rfl

/-- Below a random step: if the first `k` steps (counted from the end) are deterministic, `V`
is explicit. -/
theorem V_below (F : ℝ → ℝ → ℝ) (k : ℕ) (hΦ : ∀ r, r ≤ k → ∀ x j, Φ r x j = x)
    (hp1 : ∀ r, ∑ j, p r j = 1) :
    ∀ r, r ≤ k → ∀ a b x, V p Φ μ ν F r a b x
      = F (a + (∑ i ∈ range (r + 1), μ i) * x) (b + (∑ i ∈ range (r + 1), ν i) * x) := by
  intro r
  induction r with
  | zero =>
    intro _ a b x
    simp only [V, zero_add, Finset.sum_range_succ, Finset.sum_range_zero]
  | succ r ih =>
    intro hr a b x
    simp only [V]
    have e : ∀ j, p (r + 1) j * V p Φ μ ν F r (a + μ (r + 1) * x) (b + ν (r + 1) * x)
          (Φ (r + 1) x j)
        = p (r + 1) j * F (a + (∑ i ∈ range (r + 1 + 1), μ i) * x)
            (b + (∑ i ∈ range (r + 1 + 1), ν i) * x) := by
      intro j
      rw [hΦ (r + 1) hr x j, ih (by omega)]
      congr 2
      · rw [Finset.sum_range_succ _ (r + 1)]; ring
      · rw [Finset.sum_range_succ _ (r + 1)]; ring
    rw [Finset.sum_congr rfl (fun j _ => e j), ← Finset.sum_mul, hp1, one_mul]

/-- Above a random step, starting from the price `0`: deterministic steps do not change `V`. -/
theorem V_above (F : ℝ → ℝ → ℝ) (k : ℕ) (hΦ : ∀ r, k + 1 < r → ∀ x j, Φ r x j = x)
    (hp1 : ∀ r, ∑ j, p r j = 1) :
    ∀ r, k + 1 ≤ r → V p Φ μ ν F r 0 0 0 = V p Φ μ ν F (k + 1) 0 0 0 := by
  intro r
  induction r with
  | zero => intro h; omega
  | succ r ih =>
    intro hr
    rcases Nat.lt_or_ge r (k + 1) with h | h
    · have hrk : r + 1 = k + 1 := by omega
      rw [hrk]
    · rw [V_succ p Φ μ ν F r 0 0 0]
      simp only [mul_zero, add_zero]
      have e : ∀ j, p (r + 1) j * V p Φ μ ν F r 0 0 (Φ (r + 1) 0 j)
          = p (r + 1) j * V p Φ μ ν F (k + 1) 0 0 0 := by
        intro j
        rw [hΦ (r + 1) (by omega) 0 j, ih h]
      rw [Finset.sum_congr rfl (fun j _ => e j), ← Finset.sum_mul, hp1, one_mul]

/-- **C4 (finite-tree version, tail part).** If `D μ ν k < 0` for some `k < N`, a tree whose
`(p, Φ)` satisfy all hypotheses of `tree_cx_le` on `(p, Φ)` (fair coin, maps `x ↦ x` or
`x ↦ x ± 1`, monotone and mean-preserving), started at `0`, has `E |A_ν| < E |A_μ|`. -/
theorem tree_necessity (N k : ℕ) (hk : k < N) (hμ : ∀ r, 0 ≤ μ r) (hν : ∀ r, 0 ≤ ν r)
    (hD : D μ ν k < 0) :
    let p : ℕ → Bool → ℝ := fun _ _ => 1 / 2
    let Φ : ℕ → ℝ → Bool → ℝ := fun r x j => if r = k + 1 then x + cond j 1 (-1) else x
    (∀ r j, 0 ≤ p r j) ∧ (∀ r, ∑ j, p r j = 1) ∧ (∀ r x, ∑ j, p r j * (Φ r x j - x) = 0) ∧
      (∀ r j, Monotone (fun x => Φ r x j)) ∧
      V p Φ μ ν (fun _ b => |b|) N 0 0 0 < V p Φ μ ν (fun a _ => |a|) N 0 0 0 := by
  intro p Φ
  have hp0 : ∀ r j, 0 ≤ p r j := by intro r j; norm_num [p]
  have hp1 : ∀ r, ∑ j, p r j = 1 := by intro r; norm_num [p, Fintype.sum_bool]
  have hmart : ∀ r x, ∑ j, p r j * (Φ r x j - x) = 0 := by
    intro r x
    simp only [p, Φ, Fintype.sum_bool, Bool.cond_true, Bool.cond_false]
    split_ifs <;> ring
  have hmono : ∀ r j, Monotone (fun x => Φ r x j) := by
    intro r j x y hxy
    simp only [Φ]
    split_ifs <;> linarith
  have hbelow : ∀ r, r ≤ k → ∀ x j, Φ r x j = x := by
    intro r hr x j
    simp only [Φ]
    rw [if_neg (show r ≠ k + 1 by omega)]
  have habove : ∀ r, k + 1 < r → ∀ x j, Φ r x j = x := by
    intro r hr x j
    simp only [Φ]
    rw [if_neg (show r ≠ k + 1 by omega)]
  have hΦk : ∀ x j, Φ (k + 1) x j = x + cond j 1 (-1) := by
    intro x j
    simp [Φ]
  -- value of `E |A|` for weights with tail sum `M ≥ 0` at the random step
  have hval : ∀ (F : ℝ → ℝ → ℝ) (M : ℝ), 0 ≤ M →
      (∀ x, F (0 + (∑ i ∈ range (k + 1), μ i) * x) (0 + (∑ i ∈ range (k + 1), ν i) * x)
        = |M * x|) →
      V p Φ μ ν F N 0 0 0 = M := by
    intro F M hM hF
    rw [V_above p Φ μ ν F k habove hp1 N (by omega), V_succ p Φ μ ν F k 0 0 0]
    simp only [mul_zero, add_zero]
    rw [Fintype.sum_bool, V_below p Φ μ ν F k hbelow hp1 k le_rfl,
      V_below p Φ μ ν F k hbelow hp1 k le_rfl, hF, hF, hΦk, hΦk]
    simp only [p, Bool.cond_true, Bool.cond_false]
    have e1 : M * (0 + 1) = M := by ring
    have e2 : M * (0 + -1) = -M := by ring
    rw [e1, e2, abs_neg, abs_of_nonneg hM]
    ring
  have hMμ : 0 ≤ ∑ i ∈ range (k + 1), μ i := Finset.sum_nonneg (fun i _ => hμ i)
  have hMν : 0 ≤ ∑ i ∈ range (k + 1), ν i := Finset.sum_nonneg (fun i _ => hν i)
  have vμ : V p Φ μ ν (fun a _ => |a|) N 0 0 0 = ∑ i ∈ range (k + 1), μ i :=
    hval _ _ hMμ (fun x => by simp only [zero_add])
  have vν : V p Φ μ ν (fun _ b => |b|) N 0 0 0 = ∑ i ∈ range (k + 1), ν i :=
    hval _ _ hMν (fun x => by simp only [zero_add])
  refine ⟨hp0, hp1, hmart, hmono, ?_⟩
  rw [vμ, vν]
  have hDk : D μ ν k = ∑ i ∈ range (k + 1), ν i - ∑ i ∈ range (k + 1), μ i := by
    simp only [D, Finset.sum_sub_distrib]
  linarith

end

end AsianOrder
