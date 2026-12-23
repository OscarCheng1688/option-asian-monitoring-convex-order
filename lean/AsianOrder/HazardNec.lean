import AsianOrder.HazardTree2

/-!
# Theorem 3.5 (C12), necessity: the two-increment core

In the proof of (ii)⇒(iii) of Theorem 3.5 (case `k ≥ 1`), write `a = T_μ(k)`, `a' = T_μ(l)`,
`b = T_ν(k)`, `b' = T_ν(l)` for dates `k < l` at which (iii) fails, i.e. `a b' < a' b`.
With `ΔS_k = η X`, `ΔS_l = η Y` and all other increments zero, Abel summation gives
`A_μ = c s_0 + η (a X + a' Y)` and `A_ν = c s_0 + η (b X + b' Y)`. Here

* `X = u` with probability `1 - q` and `X = -1` with probability `q` (mean zero);
* after `X = -1`, `Y = ± h` with probability `1/2` each; after `X = u`, `Y = 0`.

`hr_necessity_core` shows that `h, K, u, q` can be chosen so that
`E (b X + b' Y - K)^+ = 0 < E (a X + a' Y - K)^+`; the three summands are the three outcomes.
The reduction from the chain to `(X, Y)` (Abel summation, positivity of the chain, membership in
class (ii)) and the case `k = 0` are in the paper only.
-/

namespace AsianOrder

/-- `x = c * y` has a positive solution `y` for `x, c > 0`. -/
theorem exists_mul_eq (x c : ℝ) (hx : 0 < x) (hc : 0 < c) : ∃ y : ℝ, 0 < y ∧ c * y = x := by
  refine ⟨x / c, div_pos hx hc, ?_⟩
  first
  | exact mul_div_cancel₀ x (ne_of_gt hc)
  | (rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self (ne_of_gt hc), mul_one])
  | (field_simp; done)

/-- The payoff computation for the three-point law. -/
theorem nec_payoff (a a' b b' h K u q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (h1 : b * u - K ≤ 0) (h2 : -b + b' * h - K ≤ 0) (h3 : -b - b' * h - K ≤ 0)
    (h4 : 0 < -a + a' * h - K) :
    (1 - q) * max (b * u - K) 0 + q / 2 * max (-b + b' * h - K) 0
        + q / 2 * max (-b - b' * h - K) 0 = 0 ∧
    0 < (1 - q) * max (a * u - K) 0 + q / 2 * max (-a + a' * h - K) 0
        + q / 2 * max (-a - a' * h - K) 0 := by
  refine ⟨?_, ?_⟩
  · rw [max_eq_right h1, max_eq_right h2, max_eq_right h3]
    ring
  · have t1 : 0 ≤ (1 - q) * max (a * u - K) 0 := mul_nonneg (by linarith) (le_max_right _ _)
    have t2 : 0 < q / 2 * max (-a + a' * h - K) 0 :=
      mul_pos (by linarith) (lt_of_lt_of_le h4 (le_max_left _ _))
    have t3 : 0 ≤ q / 2 * max (-a - a' * h - K) 0 := mul_nonneg (by linarith) (le_max_right _ _)
    linarith

/-- **C12 (necessity, two-increment core).** If `0 ≤ a' ≤ a`, `0 ≤ b'` and `a b' < a' b`
(condition (iii) fails for the pair of dates), there are `h > 0`, `K`, `u > 0` and `q ∈ (0,1)`
with `(1 - q) u - q = 0` (so `X` has mean zero) such that the call with strike `K` on
`b X + b' Y` has price `0` while the call on `a X + a' Y` has positive price. -/
theorem hr_necessity_core (a a' b b' : ℝ) (ha' : 0 ≤ a') (haa : a' ≤ a) (hb' : 0 ≤ b')
    (hviol : a * b' < a' * b) :
    ∃ h K u q : ℝ, 0 < h ∧ 0 < u ∧ 0 < q ∧ q < 1 ∧ (1 - q) * u + q * (-1) = 0 ∧
      ((1 - q) * max (b * u - K) 0 + q / 2 * max (-b + b' * h - K) 0
          + q / 2 * max (-b - b' * h - K) 0 = 0 ∧
        0 < (1 - q) * max (a * u - K) 0 + q / 2 * max (-a + a' * h - K) 0
          + q / 2 * max (-a - a' * h - K) 0) := by
  have hab : 0 ≤ a * b' := mul_nonneg (le_trans ha' haa) hb'
  have hprod : 0 < a' * b := lt_of_le_of_lt hab hviol
  have ha'pos : 0 < a' := by
    rcases lt_or_eq_of_le ha' with h | h
    · exact h
    · rw [← h, zero_mul] at hprod
      exact absurd hprod (lt_irrefl 0)
  have hbpos : 0 < b := by
    by_contra hc
    have h0 : a' * b ≤ a' * 0 := mul_le_mul_of_nonneg_left (not_lt.mp hc) ha'
    rw [mul_zero] at h0
    linarith
  obtain ⟨h, K, hh, hK, h2, h3, h4⟩ : ∃ h K : ℝ, 0 < h ∧ 0 < K ∧ -b + b' * h - K ≤ 0 ∧
      -b - b' * h - K ≤ 0 ∧ 0 < -a + a' * h - K := by
    rcases lt_or_eq_of_le hb' with hpos | h0
    · obtain ⟨t, ht, et⟩ := exists_mul_eq (a' * b - a * b') (2 * (b' + 1)) (by linarith)
        (by linarith)
      obtain ⟨h, hh, eh⟩ := exists_mul_eq (b + t) b' (by linarith) hpos
      refine ⟨h, t, hh, ht, by linarith, by linarith, ?_⟩
      have key : b' * (-a + a' * h - t) = -a * b' + a' * (b + t) - b' * t := by
        rw [← eh]
        ring
      have hbt : 0 < b' * t := mul_pos hpos ht
      have hat : 0 < a' * t := mul_pos ha'pos ht
      have key2 : 0 < b' * (-a + a' * h - t) := by
        rw [key]
        nlinarith
      nlinarith
    · subst h0
      obtain ⟨h, hh, eh⟩ := exists_mul_eq (a + a') a' (by linarith) ha'pos
      exact ⟨h, a' / 2, hh, by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨u, hu, eu⟩ := exists_mul_eq K b hK hbpos
  obtain ⟨q, hq, hqe⟩ := exists_mul_eq u (1 + u) hu (by linarith)
  have hq1 : q < 1 := by nlinarith
  refine ⟨h, K, u, q, hh, hu, hq, hq1, by linarith, ?_⟩
  exact nec_payoff a a' b b' h K u q hq hq1 (by linarith) h2 h3 h4

/-- The hypotheses of `hr_necessity_core` are satisfiable: `a = a' = 1`, `b = 2`, `b' = 1`
(e.g. `T_μ(k) = T_μ(l) = 1`, `T_ν(k) = 2`, `T_ν(l) = 1`). -/
theorem hr_necessity_example :
    ∃ h K u q : ℝ, 0 < h ∧ 0 < u ∧ 0 < q ∧ q < 1 ∧ (1 - q) * u + q * (-1) = 0 ∧
      ((1 - q) * max (2 * u - K) 0 + q / 2 * max (-2 + 1 * h - K) 0
          + q / 2 * max (-2 - 1 * h - K) 0 = 0 ∧
        0 < (1 - q) * max (1 * u - K) 0 + q / 2 * max (-1 + 1 * h - K) 0
          + q / 2 * max (-1 - 1 * h - K) 0) :=
  hr_necessity_core 1 1 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end AsianOrder
