# Claims

Numbering follows `paper/main.pdf`. "Formalized" means: zero `sorry`, only standard axioms
(`propext`, `Classical.choice`, `Quot.sound`) according to the CI report, and the Lean statement
checked by the author against the paper (differences listed in the notes and in the paper's
Formalization section). The Lean declarations are listed in `lean/claims.txt`.

| ID | Paper location | Mathematical statement | Lean declaration | Status | Notes |
|---|---|---|---|---|---|
| C1 | Lemma 2.3 | Abel summation: Σ μ_i S_i = T_μ(0) S_0 + Σ_{k≥1} T_μ(k) ΔS_k | `AsianOrder.abel_identity` | formalized | exact statement (indices shifted by one in Lean) |
| C2 | Lemma 2.4 | One-variable Chebyshev inequality E[h(X)(X−EX)] ≥ 0, h nondecreasing | `AsianOrder.chebyshev_step` | formalized (finite case) | Lean: finitely supported laws (finite sums); paper: integrable X, bounded h |
| C3 | Theorem 3.1 | Class 𝓜 (monotone Markov martingales): equal totals and T_μ(k) ≤ T_ν(k) ⇒ A_μ ≤cx A_ν; (b) icx version | `AsianOrder.tree_cx_le`, `tree_icx_le`, `tree_call_le` (+ `key_estimate`, `call_subgrad`, `call_g_mono`, `example_hyps`) | formalized (finite random-map trees); general case paper-only | Lean model: finite independent noise, maps Φ_r(·,j) monotone and mean-preserving on all of ℝ (covers CRR / finite independent returns or increments); expectation defined by backward recursion `V`; payoffs with a nondecreasing subgradient (calls supplied). Measure-theoretic version (Lemmas 2.5–2.6) paper only |
| C4 | Theorem 3.2 | For s₀ > 0: tail condition (with equal totals) is necessary and sufficient for A_μ ≤cx A_ν in all of 𝓜 (two-point returns suffice) | `AsianOrder.tree_characterization` (+ `tree_necessity_mass`, `tree_necessity_pos`, `V_above_gen`; older weaker variant `tree_necessity`) | formalized: (ii)⇔(iii) for fair-coin two-point trees; (i) paper-only | `tree_characterization`: for s₀ > 0, μ, ν ≥ 0, "E f(A_μ) ≤ E f(A_ν) in every tree whose steps multiply the price by one of two positive returns (probability 1/2 each, mean 1), for every f with a nondecreasing subgradient" ⇔ equal totals and tail condition. Differences: probabilities fixed to 1/2 (paper: any two-point law; this makes Lean's necessity stronger and its sufficiency weaker — general finite-tree sufficiency is `tree_cx_le`); convex f represented by f with a nondecreasing subgradient (every convex f has one; not formalized); witnesses use θ = 1/2. Statement (i) (all of 𝓜) relies on the measure-theoretic Theorem 3.1 |
| C5 | Proposition 3.3 | Monotonicity cannot be dropped: 4-date Markov martingale (two-point local-vol steps, σ₃ not 1-Lipschitz), grids {2,4} ⊂ {1,2,3,4}, call K=11 worth 1/16 on the fine and 0 on the coarse average | `AsianOrder.cex_hyps`, `cex_not_monotone`, `cex_fine_value`, `cex_coarse_value`, `cex_call_reversed` | formalized | same framework as C3; all hypotheses of `tree_call_le` except monotonicity verified; values computed exactly. Variance statement (incomparability) paper-only |
| C6 | Corollary 4.1 | Equally spaced grids: R_n ≤cx R_m if m∣n (fails in a Black–Scholes model with deterministic vol if m∤n); L_m ≤cx L_n if m∣n; L_n ≤cx R_m always | `AsianOrder.gridR_tail`, `tree_grid_cx_le` (+ `gridR_partial`, `gridR_total`) | partial: R-part of (a) formalized in finite trees; rest paper-only | `gridR N q` = weights of R_{N/q} on an N-step grid; `gridR_tail`: tail condition for q₁ ∣ q₂ ∣ N; `tree_grid_cx_le`: R_{N/q₁} ≤cx R_{N/q₂} in every finite random-map tree of C3 (f with a nondecreasing subgradient). L-statements, (b), (c) and the continuous-time setting (𝓜_c) paper only |
| C7 | Theorem 4.2 | Continuous time under (𝓜_c): L_n ≤cx (1/T)∫_0^T S_t dt ≤cx R_m | — | paper-only | |
| C8 | Corollary 4.3 | 0 ≤ E(R_n−K)^+ − E(A−K)^+ ≤ c_0/n, same for left sums and puts, c_0 = E(S_T−S_0)^+ | — | paper-only | |
| C9 | Proposition 4.4 | Bachelier ATM: exact formula; n·error → (√3/4) c_0, so order 1/n is optimal | — | paper-only | |
| C11 | Proposition 4.5 | The constant c_0/n of C8 cannot be lowered uniformly over (𝓜_c), for any fixed n (Black–Scholes with volatility concentrated near T, resp. near 0) | — | paper-only | |
| C10 | Corollary 4.6 | Deterministic rate r ≥ 0: L_n ≤icx A ≤icx R_m and call bounds c_r/n with c_r = E(S_T−s_0)^+ | — | paper-only | |

Numerical checks (`numerics/crr_check.py`, synthetic CRR tree) are consistency checks only and
are not used in any proof.
