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
| C4 | Theorem 3.2 | Tail condition is necessary and sufficient for A_μ ≤cx A_ν in all of 𝓜 (two-point returns suffice) | `AsianOrder.tree_necessity` (necessity), `tree_cx_le` (sufficiency) | formalized (finite-tree version) | Lean necessity uses an additive fair ±1 step with S₀ = 0 and the convex function \|·\| (paper: multiplicative ±θ step with s₀ > 0); the equal-total-mass part of (ii)⇒(iii) is paper only |
| C5 | Proposition 3.3 | Monotonicity cannot be dropped: 4-date Markov martingale (two-point local-vol steps, σ₃ not 1-Lipschitz), grids {2,4} ⊂ {1,2,3,4}, call K=11 worth 1/16 on the fine and 0 on the coarse average | `AsianOrder.cex_hyps`, `cex_not_monotone`, `cex_fine_value`, `cex_coarse_value`, `cex_call_reversed` | formalized | same framework as C3; all hypotheses of `tree_call_le` except monotonicity verified; values computed exactly. Variance statement (incomparability) paper-only |
| C6 | Corollary 4.1 | Equally spaced grids: R_n ≤cx R_m if m∣n (fails in a Black–Scholes model with deterministic vol if m∤n); L_m ≤cx L_n if m∣n; L_n ≤cx R_m always | — | paper-only | |
| C7 | Theorem 4.2 | Continuous time under (𝓜_c): L_n ≤cx (1/T)∫_0^T S_t dt ≤cx R_m | — | paper-only | |
| C8 | Corollary 4.3 | 0 ≤ E(R_n−K)^+ − E(A−K)^+ ≤ c_0/n, same for left sums and puts, c_0 = E(S_T−S_0)^+ | — | paper-only | |
| C10 | Corollary 4.5 | Deterministic rate r ≥ 0: L_n ≤icx A ≤icx R_m and call bounds c_r/n with c_r = E(S_T−s_0)^+ | — | paper-only | |
| C9 | Proposition 4.4 | Bachelier ATM: exact formula; n·error → (√3/4) c_0, so order 1/n is optimal | — | paper-only | |

Numerical checks (`numerics/crr_check.py`, synthetic CRR tree) are consistency checks only and
are not used in any proof.
