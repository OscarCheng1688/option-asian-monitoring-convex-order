"""Consistency checks (not proofs) for the paper, by exact enumeration in a CRR tree.

Zero interest rate, s0=100, u=1.08, d=1/u, 10 steps; all 2^10 paths enumerated.
Writes paper/crr_table.tex and prints the random-pair check of Theorem 3.1(a).
Synthetic parameters only.
"""
import itertools
import numpy as np

N, S0, u = 10, 100.0, 1.08
d = 1 / u
p = (1 - d) / (u - d)
paths, probs = [], []
for bits in itertools.product([0, 1], repeat=N):
    s = [S0]
    for b in bits:
        s.append(s[-1] * (u if b else d))
    paths.append(s)
    probs.append(np.prod([p if b else 1 - p for b in bits]))
P, W = np.array(paths), np.array(probs)
assert abs(W.sum() - 1) < 1e-12 and abs(W @ P[:, -1] - S0) < 1e-9

def call(A, K):
    return W @ np.maximum(A - K, 0.0)

c0 = call(P[:, -1], S0)

# Random tail-dominated pairs (Theorem 3.1(a)).
rng = np.random.default_rng(1)
tails = lambda m: np.cumsum(m[::-1])[::-1]
viol, pairs = 0, 0
for _ in range(3000):
    mu = rng.random(N + 1) * (rng.random(N + 1) < 0.6)
    if mu.sum() == 0:
        continue
    mu /= mu.sum()
    nu = mu.copy()
    for _ in range(3):  # move mass to later dates
        i = rng.integers(0, N); j = rng.integers(i + 1, N + 1)
        a = nu[i] * rng.random(); nu[i] -= a; nu[j] += a
    assert np.all(tails(nu) >= tails(mu) - 1e-12)
    pairs += 1
    Am, An = P @ mu, P @ nu
    for K in np.linspace(80, 120, 41):
        if call(Am, K) > call(An, K) + 1e-10:
            viol += 1
print(f"Theorem 3.1(a) check: {pairs} pairs x 41 strikes, violations = {viol}")
print(f"c0 = E(S_N - s0)^+ = {c0:.4f}")

rows = []
for n in [1, 2, 5, 10]:
    st = N // n
    R = P[:, st::st].mean(1)
    L = P[:, 0:N:st].mean(1)
    for K in [90, 100, 110]:
        cr, cl = call(R, K), call(L, K)
        assert cr - cl <= c0 / n + 1e-12
        rows.append((n, K, cr, cl, cr - cl, c0 / n))
        print(n, K, round(cr, 4), round(cl, 4), round(cr - cl, 4), round(c0 / n, 4))
with open("paper/crr_table.tex", "w") as f:
    f.write("\\begin{tabular}{rrrrrr}\n\\toprule\n")
    f.write("$n$ & $K$ & $\\E(R_n-K)^+$ & $\\E(L_n-K)^+$ & gap & $c_0/n$\\\\\n\\midrule\n")
    for n, K, cr, cl, g, b in rows:
        f.write(f"{n} & {K} & {cr:.4f} & {cl:.4f} & {g:.4f} & {b:.4f}\\\\\n")
    f.write("\\bottomrule\n\\end{tabular}\n")
