This repository was generated automatically by an AI research assistant. Its claims are under independent review and have not been peer reviewed. It is mathematical research, not financial advice.

# Convex order of discretely monitored Asian averages under changes of the monitoring weights

**Problem.** Let `S_0, …, S_N` be a martingale (a price under a risk-neutral measure, zero interest
rate) and let `A_μ = Σ_i μ_i S_i` be a weighted arithmetic average with weights `μ_i ≥ 0`.
When is `A_μ ≤ A_ν` in the convex order, i.e. `E f(A_μ) ≤ E f(A_ν)` for every convex payoff `f`
(all calls and puts on the average)? How far apart are discretely and continuously monitored
Asian prices?

**Main results** (see `paper/main.pdf`; claim IDs as in `CLAIMS.md`):

* **C3 (Theorem 3.1).** Suppose `S` is a Markov chain with stochastically monotone martingale kernels
  (e.g. CRR trees, Black–Scholes / exponential Lévy / Bachelier models sampled at finitely many
  dates). If `μ, ν` have equal total mass and tail sums `Σ_{i≥k} μ_i ≤ Σ_{i≥k} ν_i` for all `k ≥ 1`,
  then `A_μ ≤cx A_ν`. **This part is a known result**: it is a special case of Theorem 5.2 of
  Bogso, Profeta and Roynette, *Some examples of peacocks in a Markovian set-up*, Séminaire de
  Probabilités XLIV (2012), doi:10.1007/978-3-642-27461-9_15. The paper gives a self-contained proof
  (the one formalized in Lean) and an increasing-convex-order version for unequal masses.
* **C4 (Theorem 3.2).** For `S_0 > 0` the tail condition is necessary for this to hold in all such models.
* **C5 (Proposition 3.3).** Without monotonicity it fails. In an explicit 4-date martingale tree,
  refining the grid `{2,4}` to `{1,2,3,4}` raises the call price with strike 11 from `0` to `1/16`.
  So the comparison property studied by Bogso–Profeta–Roynette does not hold for every martingale.
* **C12 (Theorem 3.5).** For *all* martingales (no monotonicity), with `S_0 > 0`, `A_μ ≤cx A_ν`
  holds iff the masses are equal and `T_ν(k)T_μ(l) ≤ T_ν(l)T_μ(k)` for `k < l` (so `T_ν(k)/T_μ(k)` is
  nondecreasing in `k` while `T_μ(k) > 0`; hazard rate order of the weights), where `T_μ(k) = Σ_{i≥k} μ_i`. As a special case it recovers the known fact (a discrete form of a result of
  Hirsch–Profeta–Roynette–Yor, see Remark 3.6(c)) that `(1/n)Σ_{i≤n} S_i` increases in convex order in `n`
  for every martingale.
* **C6–C7 (Corollary 4.1, Theorem 4.2).** For equally spaced grids, right-endpoint averages satisfy
  `R_n ≤cx R_m` iff `m | n`, in the sense that a Black–Scholes model with deterministic volatility
  violates the comparison otherwise. In continuous time,
  `L_n ≤cx (1/T)∫_0^T S_t dt ≤cx R_m` for all `n, m`.
* **C8–C9 (Corollary 4.3, Proposition 4.4).** For every strike, calls and puts on the `n`-date
  (left or right) average differ from those on the continuous average by at most `c_0/n`, where
  `c_0 = E(S_T − S_0)^+` is the at-the-money European call. The order `1/n` is optimal
  (Bachelier model), and **C11 (Proposition 4.5)** shows that the constant `c_0/n` itself cannot be
  lowered uniformly over the model class.
* **C10 (Corollary 4.6).** With a constant interest rate `r` and dividend yield `q`, `r ≥ q`, the
  call statements hold in increasing convex order, with `c_r = E(S_T − S_0)^+`.
* **C13 (Corollary 4.7).** For independent positive returns with mean one, floating-strike Asian
  calls `E(S_N − λA_μ)^+` and puts `E(λA_μ − S_N)^+` increase when weight moves to *earlier* dates
  (head sums `H_μ(k) = Σ_{i≤k} μ_i` larger, equal totals); on equally spaced grids
  `F(R_m) ≤ F(R_n) ≤ F(L_n) ≤ F(L_m)` for `m | n`. The reduction (change of numéraire and time
  reversal) is that of Eberlein–Papapantoleon (2005). Within this model class the head-sum condition
  is also necessary.
* **C14 (Corollary 4.8).** In the same model class with càdlàg paths and the continuous average
  `A = (1/T)∫ S_t dt`: `F(R_n) ≤ F(A) ≤ F(L_n)` for floating-strike calls and puts, and both gaps are
  at most `|λ| c₀ / n` with `c₀ = E(S_T − s₀)^+`; for `λ = 1` this constant is best possible.

## Status

| Claim | Complete proof in paper | Lean | Last passing build | Review |
|---|---|---|---|---|
| C1 Abel summation (Lemma 2.3) | yes | formalized (finite sums; exact statement) | [run](https://github.com/OscarCheng1688/option-asian-monitoring-convex-order/actions/runs/51440031601) | reviewed (latest: 6879eb8): no errors found |
| C2 Chebyshev step (Lemma 2.4) | yes | formalized (finitely supported laws) | same | reviewed (latest: 6879eb8): no errors found |
| C3 Sufficiency theorem (Theorem 3.1; part (a) known, BPR 2012 Thm 5.2) | yes | formalized (finite trees): finite random-map trees; general case paper only | same | reviewed (latest: 6879eb8): no errors found |
| C4 Characterization (Theorem 3.2) | yes | formalized (finite trees): (ii)⇔(iii) for fair-coin two-point multiplicative trees (`tree_characterization`); statement (i) paper only | same | reviewed (latest: 6879eb8): no errors found |
| C5 Counterexample (Proposition 3.3) | yes | formalized (finite tree, exact values) | same | reviewed (latest: 6879eb8): no errors found |
| C6 Grids (Corollary 4.1) | yes | partial: R_n ≤cx R_m for m∣n formalized in finite trees (`tree_grid_cx_le`); rest paper only | same | reviewed (latest: 6879eb8): no errors found |
| C7 Sandwich (Theorem 4.2) | yes | paper only | — | reviewed (latest: 6879eb8): no errors found |
| C8 Explicit rate c_0/n (Corollary 4.3) | yes | paper only | — | reviewed (latest: 6879eb8): no errors found |
| C9 Optimality of 1/n (Proposition 4.4) | yes | paper only | — | reviewed (latest: 6879eb8): no errors found |
| C12 All martingales: hazard rate order (Theorem 3.5) | yes | partial: sufficiency (iii)⇒(i) formalized in finite trees without monotonicity (`tree_hr_cx_le_gen`); necessity: equal masses and case k = 0 via C4's `tree_necessity_mass`/`tree_necessity_pos`; for k ≥ 1 only the two-increment core (`hr_necessity_core`), reduction paper only; Remark 3.6(c) weights checked for all n (`unif_weights_hr`, `tree_unif_growing_cx`) | [run](https://github.com/OscarCheng1688/option-asian-monitoring-convex-order/actions/runs/51440031601) | reviewed (0d5fc30 to 6879eb8): paper proof checked, no errors found; Lean faithful to the restricted finite-tree model (including `hr_necessity_core`, `tree_unif_growing_cx`) |
| C10 Interest rate and dividend yield, r ≥ q (Corollary 4.6) | yes | paper only | — | reviewed (latest: 6879eb8): no errors found |
| C11 Constant c_0/n best possible (Proposition 4.5) | yes | paper only | — | reviewed (latest: 6879eb8): no errors found |
| C13 Floating strike (Corollary 4.7) | yes | paper only | — | reviewed (5532ff1, da872bf): proof correct; requested citations (Henderson–Wojakowski 2002, Vanmaele et al. 2006) and the zero-rate/r = q assumption added afterwards |
| C14 Floating strike vs continuous average (Corollary 4.8) | yes | paper only | — | reviewed (da872bf): proof correct; zero-rate/r = q assumption and formalization-table entry added afterwards |

The "Review" column summarizes the independent review reports written for handed-off commits (it is
maintained by the repository author, not by the reviewer). Reviews of commits c832917 to 6879eb8 found no
mathematical errors; the requested literature comparison is in Section 1 of the paper (Theorem 3.1(a) and
Remark 3.6(c) are known results, see above). Later commits (including C13, C14) have not been reviewed yet.

"Formalized" means zero `sorry`, only the standard axioms (`propext`, `Classical.choice`,
`Quot.sound`) according to the CI report, and a Lean statement checked against the paper. The exact
scope and the differences from the paper are listed in `CLAIMS.md` and in Section 6 of the paper.
The build link points to a passing CI run with the current Lean code.

## Layout

* `paper/` — `main.tex`, `main.pdf`, `crr_table.tex` (generated by `numerics/crr_check.py`)
* `lean/` — Lean 4 project (`AsianOrder/Basic.lean`, `Tree.lean`, `Counterexample.lean`, `Necessity.lean`, `NecessityPos.lean`, `Characterization.lean`, `Grid.lean`, `HazardRate.lean`, `HazardTree.lean`, `HazardTree2.lean`, `HazardNec.lean`, `HazardUniform.lean`),
  `claims.txt` lists the formalized declarations
* `numerics/crr_check.py` — exact enumeration in a synthetic CRR tree (consistency check only)
* `numerics/hr_check.py` — random synthetic martingale trees for Theorem 3.5 (consistency check only)
* `numerics/floating_check.py` — exact enumeration for Corollary 4.7(a), i.i.d. three-point returns, seed 1 (consistency check only)

## Reproducing the Lean build

```
cd lean
lake exe cache get
lake build
```

The Lean toolchain and the Mathlib version are pinned in `lean/lean-toolchain` and
`lean/lakefile.toml`.
