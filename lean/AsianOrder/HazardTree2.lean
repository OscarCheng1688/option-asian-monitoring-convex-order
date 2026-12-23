import AsianOrder.HazardTree
import Mathlib.Tactic.FieldSimp

/-!
# Theorem 3.5 (C12), sufficiency, with condition (iii) in cross-multiplied form

Same model as `AsianOrder.HazardTree` (finite random-map trees, no monotonicity, `∑ j, p r j = 1`).
Here the hypothesis on the weights is condition (iii) of Theorem 3.5 itself, in the
remaining-steps indexing (`P μ r = T_μ(N - r)`, `D μ ν r = P ν r - P μ r`):

* `hμ`: `μ ≥ 0`;
* `hiii`: `D r * P μ i ≤ D i * P μ r` for `i < r < N` — equivalent to
  `T_ν(k) T_μ(l) ≤ T_ν(l) T_μ(k)` for the dates `k = N - r < l = N - i` (both `≥ 1`);
* `hD0`: `0 ≤ D i` for `i < N` — the pairs `(0, l)` of (iii) when the total mass is positive;
* `htot`: `D N = 0` (equal total masses).

Zero tails of `μ` are allowed (unlike the ratio form of `tree_hr_cx_le`).
-/

namespace AsianOrder

open Finset

noncomputable section

variable {ι : Type*} [Fintype ι]
variable (p : ℕ → ι → ℝ) (Φ : ℕ → ℝ → ι → ℝ) (μ ν : ℕ → ℝ)

/-- If `μ` vanishes on the remaining dates, `A_μ` is already known. -/
theorem V_flat (hp1 : ∀ r, ∑ j, p r j = 1) (h : ℝ → ℝ) :
    ∀ r, (∀ i, i ≤ r → μ i = 0) → ∀ a b y, V p Φ μ ν (fun A _ => h A) r a b y = h a := by
  intro r
  induction r with
  | zero =>
    intro hz a b y
    simp only [V]
    rw [hz 0 le_rfl, zero_mul, add_zero]
  | succ r ih =>
    intro hz a b y
    simp only [V]
    have hz' : ∀ i, i ≤ r → μ i = 0 := fun i hi => hz i (by omega)
    simp only [ih hz', hz (r + 1) le_rfl, zero_mul, add_zero]
    rw [← Finset.sum_mul, hp1, one_mul]

/-- Backward induction with the cross-multiplied condition. -/
theorem key_hr_gen (N : ℕ) (hp : ∀ r j, 0 ≤ p r j) (hp1 : ∀ r, ∑ j, p r j = 1)
    (hmart : ∀ r x, ∑ j, p r j * (Φ r x j - x) = 0) (hμ : ∀ r, 0 ≤ μ r)
    (hD0 : ∀ i, i < N → 0 ≤ D μ ν i)
    (hiii : ∀ i r, i < r → r < N → D μ ν r * P μ i ≤ D μ ν i * P μ r)
    (g : ℝ → ℝ) (hg : Monotone g) :
    ∀ r, r ≤ N → ∀ κ : ℝ, (∀ i, i < r → κ * P μ i ≤ D μ ν i) → ∀ a b x,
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
    have hDsucc : D μ ν (r + 1) = D μ ν r + (ν (r + 1) - μ (r + 1)) := by
      rw [D, D, Finset.sum_range_succ _ (r + 1)]
    have hP0 : 0 ≤ P μ r := Finset.sum_nonneg (fun i _ => hμ i)
    have hMnn := M_nonneg p Φ μ ν hp hp1 hmart g hg (r + 1) a b x
    -- choice of the coefficient for the induction hypothesis
    obtain ⟨κ', hcond, hkey, hκκ'⟩ : ∃ κ' : ℝ, (∀ i, i < r → κ' * P μ i ≤ D μ ν i) ∧
        D μ ν r * ∑ j, p (r + 1) j * ((Φ (r + 1) x j - x) *
            V p Φ μ ν (fun A _ => g A) r (a + μ (r + 1) * x) (b + ν (r + 1) * x) (Φ (r + 1) x j))
          = κ' * (P μ r * ∑ j, p (r + 1) j * ((Φ (r + 1) x j - x) *
            V p Φ μ ν (fun A _ => g A) r (a + μ (r + 1) * x) (b + ν (r + 1) * x) (Φ (r + 1) x j))) ∧
        κ * V p Φ μ ν (fun A _ => g A * (A - (a + P μ (r + 1) * x))) (r + 1) a b x
          ≤ κ' * V p Φ μ ν (fun A _ => g A * (A - (a + P μ (r + 1) * x))) (r + 1) a b x := by
      rcases eq_or_lt_of_le hP0 with h0 | hpos
      · -- all remaining weights of μ vanish
        have hz : ∀ i, i ≤ r → μ i = 0 := by
          intro i hi
          have hsum0 : ∑ k ∈ range (r + 1), μ k = 0 := by
            show P μ r = 0
            exact h0.symm
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hμ k)).1 hsum0 i
            (Finset.mem_range.2 (by omega))
        refine ⟨0, fun i hi => by rw [zero_mul]; exact hD0 i (by omega), ?_, ?_⟩
        · have hS : ∑ j, p (r + 1) j * ((Φ (r + 1) x j - x) *
              V p Φ μ ν (fun A _ => g A) r (a + μ (r + 1) * x) (b + ν (r + 1) * x) (Φ (r + 1) x j))
              = 0 := by
            simp only [V_flat p Φ μ ν hp1 g r hz]
            have e : ∑ j, p (r + 1) j * ((Φ (r + 1) x j - x) * g (a + μ (r + 1) * x))
                = (∑ j, p (r + 1) j * (Φ (r + 1) x j - x)) * g (a + μ (r + 1) * x) := by
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro j _
              ring
            rw [e, hmart, zero_mul]
          rw [hS]
          ring
        · have hM0 : V p Φ μ ν (fun A _ => g A * (A - (a + P μ (r + 1) * x))) (r + 1) a b x = 0 := by
            first
            | (rw [M_succ p Φ μ ν g r a b x]
               simp only [V_flat p Φ μ ν hp1 _ r hz, ← h0, zero_mul, add_zero, sub_self, mul_zero,
                 zero_add, Finset.sum_const_zero]
               done)
            | (rw [M_succ p Φ μ ν g r a b x]
               apply Finset.sum_eq_zero
               intro j _
               rw [V_flat p Φ μ ν hp1
                   (fun A => g A * (A - ((a + μ (r + 1) * x) + P μ r * Φ (r + 1) x j))) r hz,
                 V_flat p Φ μ ν hp1 g r hz, ← h0]
               ring)
          rw [hM0, mul_zero, mul_zero]
      · have hne : P μ r ≠ 0 := ne_of_gt hpos
        have e : D μ ν r / P μ r * P μ r = D μ ν r := by
          first
          | exact div_mul_cancel₀ _ hne
          | rw [div_mul_eq_mul_div, mul_div_assoc, div_self hne, mul_one]
          | field_simp
        refine ⟨D μ ν r / P μ r, ?_, ?_, ?_⟩
        · intro i hi
          have h1 : D μ ν r / P μ r * P μ i * P μ r = D μ ν r * P μ i := by
            rw [mul_right_comm, e]
          have h2 : D μ ν r / P μ r * P μ i * P μ r ≤ D μ ν i * P μ r := by
            rw [h1]; exact hiii i r hi hrlt
          first
          | exact le_of_mul_le_mul_right h2 hpos
          | nlinarith [h2, hpos]
        · rw [← mul_assoc, e]
        · apply mul_le_mul_of_nonneg_right _ hMnn
          have h2 : κ * P μ r ≤ D μ ν r / P μ r * P μ r := by
            rw [e]; exact hκ r (Nat.lt_succ_self r)
          first
          | exact le_of_mul_le_mul_right h2 hpos
          | nlinarith [h2, hpos]
    have hIH := ih hrN κ' hcond
    have hstep : ∀ j ∈ (Finset.univ : Finset ι),
        p (r + 1) j * ((b + ν (r + 1) * x - (a + μ (r + 1) * x) + D μ ν r * Φ (r + 1) x j)
            * V p Φ μ ν (fun A _ => g A) r (a + μ (r + 1) * x) (b + ν (r + 1) * x) (Φ (r + 1) x j)
          + κ' * V p Φ μ ν
              (fun A _ => g A * (A - ((a + μ (r + 1) * x) + P μ r * Φ (r + 1) x j))) r
              (a + μ (r + 1) * x) (b + ν (r + 1) * x) (Φ (r + 1) x j))
        ≤ p (r + 1) j * V p Φ μ ν (fun A B => g A * (B - A)) r
              (a + μ (r + 1) * x) (b + ν (r + 1) * x) (Φ (r + 1) x j) := by
      intro j _
      exact mul_le_mul_of_nonneg_left (hIH _ _ _) (hp _ _)
    have hsum := Finset.sum_le_sum hstep
    have E1 : ∑ j ∈ (Finset.univ : Finset ι),
        p (r + 1) j * ((b + ν (r + 1) * x - (a + μ (r + 1) * x) + D μ ν r * Φ (r + 1) x j)
            * V p Φ μ ν (fun A _ => g A) r (a + μ (r + 1) * x) (b + ν (r + 1) * x) (Φ (r + 1) x j)
          + κ' * V p Φ μ ν
              (fun A _ => g A * (A - ((a + μ (r + 1) * x) + P μ r * Φ (r + 1) x j))) r
              (a + μ (r + 1) * x) (b + ν (r + 1) * x) (Φ (r + 1) x j))
        = (b - a + D μ ν (r + 1) * x) * ∑ j, p (r + 1) j *
            V p Φ μ ν (fun A _ => g A) r (a + μ (r + 1) * x) (b + ν (r + 1) * x) (Φ (r + 1) x j)
          + D μ ν r * ∑ j, p (r + 1) j * ((Φ (r + 1) x j - x) *
            V p Φ μ ν (fun A _ => g A) r (a + μ (r + 1) * x) (b + ν (r + 1) * x) (Φ (r + 1) x j))
          + κ' * ∑ j, p (r + 1) j * V p Φ μ ν
              (fun A _ => g A * (A - ((a + μ (r + 1) * x) + P μ r * Φ (r + 1) x j))) r
              (a + μ (r + 1) * x) (b + ν (r + 1) * x) (Φ (r + 1) x j) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [hDsucc]
      ring
    have E2 : V p Φ μ ν (fun A _ => g A * (A - (a + P μ (r + 1) * x))) (r + 1) a b x
        = ∑ j, p (r + 1) j * V p Φ μ ν
              (fun A _ => g A * (A - ((a + μ (r + 1) * x) + P μ r * Φ (r + 1) x j))) r
              (a + μ (r + 1) * x) (b + ν (r + 1) * x) (Φ (r + 1) x j)
          + P μ r * ∑ j, p (r + 1) j * ((Φ (r + 1) x j - x) *
            V p Φ μ ν (fun A _ => g A) r (a + μ (r + 1) * x) (b + ν (r + 1) * x) (Φ (r + 1) x j)) := by
      rw [M_succ p Φ μ ν g r a b x, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hG : V p Φ μ ν (fun A _ => g A) (r + 1) a b x
        = ∑ j, p (r + 1) j *
            V p Φ μ ν (fun A _ => g A) r (a + μ (r + 1) * x) (b + ν (r + 1) * x) (Φ (r + 1) x j) := by
      simp only [V]
    have hQ : V p Φ μ ν (fun A B => g A * (B - A)) (r + 1) a b x
        = ∑ j, p (r + 1) j * V p Φ μ ν (fun A B => g A * (B - A)) r
            (a + μ (r + 1) * x) (b + ν (r + 1) * x) (Φ (r + 1) x j) := by
      simp only [V]
    rw [E1, ← hG, ← hQ] at hsum
    have h7 : κ' * V p Φ μ ν (fun A _ => g A * (A - (a + P μ (r + 1) * x))) (r + 1) a b x
        = κ' * ∑ j, p (r + 1) j * V p Φ μ ν
              (fun A _ => g A * (A - ((a + μ (r + 1) * x) + P μ r * Φ (r + 1) x j))) r
              (a + μ (r + 1) * x) (b + ν (r + 1) * x) (Φ (r + 1) x j)
          + κ' * (P μ r * ∑ j, p (r + 1) j * ((Φ (r + 1) x j - x) *
            V p Φ μ ν (fun A _ => g A) r (a + μ (r + 1) * x) (b + ν (r + 1) * x)
              (Φ (r + 1) x j))) := by
      rw [E2]
      ring
    linarith

/-- **C12 (sufficiency), condition (iii) in cross-multiplied form, finite trees without
monotonicity.** -/
theorem tree_hr_cx_le_gen (N : ℕ) (S0 : ℝ) (hp : ∀ r j, 0 ≤ p r j) (hp1 : ∀ r, ∑ j, p r j = 1)
    (hmart : ∀ r x, ∑ j, p r j * (Φ r x j - x) = 0) (hμ : ∀ r, 0 ≤ μ r)
    (hD0 : ∀ i, i < N → 0 ≤ D μ ν i)
    (hiii : ∀ i r, i < r → r < N → D μ ν r * P μ i ≤ D μ ν i * P μ r)
    (htot : D μ ν N = 0)
    (f g : ℝ → ℝ) (hg : Monotone g) (hsub : ∀ x y, f x + g x * (y - x) ≤ f y) :
    V p Φ μ ν (fun a _ => f a) N 0 0 S0 ≤ V p Φ μ ν (fun _ b => f b) N 0 0 S0 := by
  have h1 : V p Φ μ ν (fun a b => g a * (b - a)) N 0 0 S0
      ≤ V p Φ μ ν (fun a b => f b - f a) N 0 0 S0 :=
    V_mono p Φ μ ν hp (fun a b => g a * (b - a)) (fun a b => f b - f a)
      (fun a b => by show g a * (b - a) ≤ f b - f a; have := hsub a b; linarith) N 0 0 S0
  have h2 := key_hr_gen p Φ μ ν N hp hp1 hmart hμ hD0 hiii g hg N le_rfl 0
    (fun i hi => by rw [zero_mul]; exact hD0 i hi) 0 0 S0
  rw [htot] at h2
  have h3 : V p Φ μ ν (fun a b => f b - f a) N 0 0 S0
      = V p Φ μ ν (fun _ b => f b) N 0 0 S0 - V p Φ μ ν (fun a _ => f a) N 0 0 S0 :=
    V_sub p Φ μ ν (fun _ b => f b) (fun a _ => f a) N 0 0 S0
  rw [h3] at h1
  simp only [sub_self, zero_mul, zero_add] at h2
  linarith

/-- The hypotheses of `tree_hr_cx_le_gen` are satisfiable with a zero tail of `μ`
(`N = 2`): `μ` = price at date `1`, `ν` = price at date `2`, so `P μ 0 = 0 < P ν 0`. -/
def hgμ : ℕ → ℝ := fun r => if r = 1 then 1 else 0
def hgν : ℕ → ℝ := fun r => if r = 0 then 1 else 0

theorem hr_gen_example_weights :
    (∀ r, 0 ≤ hgμ r) ∧ (∀ i, i < 2 → 0 ≤ D hgμ hgν i) ∧
    (∀ i r, i < r → r < 2 → D hgμ hgν r * P hgμ i ≤ D hgμ hgν i * P hgμ r) ∧
    D hgμ hgν 2 = 0 ∧ P hgμ 0 = 0 ∧ 0 < P hgν 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r; unfold hgμ; split_ifs <;> norm_num
  · intro i hi
    interval_cases i <;> norm_num [D, hgμ, hgν, Finset.sum_range_succ]
  · intro i r hir hr
    interval_cases r <;> interval_cases i <;> norm_num [D, P, hgμ, hgν, Finset.sum_range_succ]
  · norm_num [D, hgμ, hgν, Finset.sum_range_succ]
  · norm_num [P, hgμ]
  · norm_num [P, hgν]

end

end AsianOrder
