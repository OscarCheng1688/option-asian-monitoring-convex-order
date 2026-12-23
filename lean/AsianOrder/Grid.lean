import AsianOrder.Tree

/-!
# Equally spaced right-endpoint grids (paper: Corollary 4.1(a), C6, finite-tree version)

Dates are indexed by the number `r` of remaining steps, as in `AsianOrder.Tree`; the initial date
is `r = N`. For `q ∣ N`, `gridR N q` puts weight `q / N` on the dates `r < N` with `q ∣ r`, i.e. on
the right endpoints `q, 2q, …, N` (counted from the start) of the `N / q` equal subintervals: it is
the weight vector of the right-endpoint average `R_{N/q}`.

* `gridR_partial`: partial sums of the weights.
* `gridR_tail`: for `q₁ ∣ q₂ ∣ N`, the tail condition of `tree_cx_le` holds for
  `μ = gridR N q₁` (the finer grid) and `ν = gridR N q₂` (the coarser grid).
* `tree_grid_cx_le`: hence `E f(R_{N/q₁}) ≤ E f(R_{N/q₂})` in every finite random-map tree
  satisfying the hypotheses of `tree_cx_le`.
-/

namespace AsianOrder

open Finset

noncomputable section

/-- Weights of the right-endpoint average over the dates `r < N` with `q ∣ r`. -/
def gridR (N q : ℕ) (r : ℕ) : ℝ := if r < N ∧ q ∣ r then (q : ℝ) / N else 0

theorem gridR_nonneg (N q r : ℕ) : 0 ≤ gridR N q r := by
  unfold gridR
  split_ifs
  · positivity
  · exact le_rfl

theorem gridR_partial (N q : ℕ) : ∀ r, r < N →
    ∑ i ∈ range (r + 1), gridR N q i = (q : ℝ) / N * ((r / q + 1 : ℕ) : ℝ) := by
  intro r
  induction r with
  | zero =>
    intro h
    simp [gridR, h]
  | succ r ih =>
    intro h
    rw [Finset.sum_range_succ, ih (by omega), Nat.succ_div]
    simp only [gridR]
    by_cases hd : q ∣ r + 1
    · rw [if_pos (And.intro h hd), if_pos hd]
      push_cast <;> ring
    · rw [if_neg (show ¬ (r + 1 < N ∧ q ∣ r + 1) from fun hh => hd hh.2), if_neg hd]
      push_cast <;> ring

theorem gridR_total (n q : ℕ) (hq : 0 < q) (hd : q ∣ n + 1) :
    ∑ i ∈ range (n + 1), gridR (n + 1) q i = 1 := by
  rw [gridR_partial (n + 1) q n (by omega), ← Nat.succ_div_of_dvd hd]
  obtain ⟨c, hc⟩ := hd
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  rw [hc, Nat.mul_div_cancel_left c hq]
  have hne : (q : ℝ) * c ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr hc0)
  push_cast
  rw [div_mul_eq_mul_div]
  exact (div_eq_one_iff_eq hne).mpr (by ring)

/-- **C6 (weights).** For `q₁ ∣ q₂ ∣ N`, the finer right-endpoint grid `gridR N q₁` and the
coarser one `gridR N q₂` satisfy the hypotheses on the weights in `tree_cx_le`. -/
theorem gridR_tail (N q₁ q₂ : ℕ) (hq₁ : 0 < q₁) (hq : q₁ ∣ q₂) (hN : q₂ ∣ N) (hN0 : 0 < N) :
    (∀ r, r < N → 0 ≤ D (gridR N q₁) (gridR N q₂) r) ∧ D (gridR N q₁) (gridR N q₂) N = 0 := by
  have hq₂ : 0 < q₂ := Nat.pos_of_dvd_of_pos hN hN0
  constructor
  · intro r hr
    simp only [D]
    rw [Finset.sum_sub_distrib, gridR_partial N q₂ r hr, gridR_partial N q₁ r hr]
    -- the smallest multiple of `q₂` above `r` is a multiple of `q₁` above `r`
    have hlt : r < q₂ * (r / q₂ + 1) := Nat.lt_mul_div_succ r hq₂
    obtain ⟨c, hc⟩ := Nat.dvd_trans hq (Nat.dvd_mul_right q₂ (r / q₂ + 1))
    have hlt' : r < q₁ * c := by rw [← hc]; exact hlt
    have hdiv : r / q₁ < c := (Nat.div_lt_iff_lt_mul hq₁).mpr (by rw [Nat.mul_comm]; exact hlt')
    have hnat : q₁ * (r / q₁ + 1) ≤ q₂ * (r / q₂ + 1) := by
      rw [hc]
      exact Nat.mul_le_mul le_rfl (by omega)
    have hR : ((q₁ * (r / q₁ + 1) : ℕ) : ℝ) ≤ ((q₂ * (r / q₂ + 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    push_cast at hR ⊢
    rw [show ∀ a b c d e : ℝ, a / e * b - c / e * d = (a * b - c * d) / e from
      fun a b c d e => by ring]
    exact div_nonneg (by linarith) (Nat.cast_nonneg _)
  · obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    simp only [D]
    rw [Finset.sum_range_succ, Finset.sum_sub_distrib, gridR_total n q₂ hq₂ hN,
      gridR_total n q₁ hq₁ (Nat.dvd_trans hq hN)]
    simp [gridR]

/-- **C6(a), finite-tree version.** In every finite random-map tree satisfying the hypotheses of
`tree_cx_le`, the right-endpoint average on the coarser grid dominates the one on the finer grid
in convex order (tested on every `f` with a nondecreasing subgradient). -/
theorem tree_grid_cx_le {ι : Type*} [Fintype ι] (p : ℕ → ι → ℝ) (Φ : ℕ → ℝ → ι → ℝ)
    (N q₁ q₂ : ℕ) (hq₁ : 0 < q₁) (hq : q₁ ∣ q₂) (hN : q₂ ∣ N) (hN0 : 0 < N) (S0 : ℝ)
    (hp : ∀ r j, 0 ≤ p r j) (hmart : ∀ r x, ∑ j, p r j * (Φ r x j - x) = 0)
    (hΦ : ∀ r j, Monotone (fun x => Φ r x j))
    (f g : ℝ → ℝ) (hg : Monotone g) (hsub : ∀ x y, f x + g x * (y - x) ≤ f y) :
    V p Φ (gridR N q₁) (gridR N q₂) (fun a _ => f a) N 0 0 S0
      ≤ V p Φ (gridR N q₁) (gridR N q₂) (fun _ b => f b) N 0 0 S0 := by
  obtain ⟨hD, htot⟩ := gridR_tail N q₁ q₂ hq₁ hq hN hN0
  exact tree_cx_le p Φ (gridR N q₁) (gridR N q₂) N S0 hp hmart hΦ (gridR_nonneg N q₁) hD htot
    f g hg hsub

/-- Satisfiability: monthly versus quarterly right endpoints over a year, in every tree. -/
example : (∀ r, r < 12 → 0 ≤ D (gridR 12 1) (gridR 12 3) r) ∧ D (gridR 12 1) (gridR 12 3) 12 = 0 :=
  gridR_tail 12 1 3 one_pos (one_dvd 3) ⟨4, rfl⟩ (by norm_num)

end

end AsianOrder
