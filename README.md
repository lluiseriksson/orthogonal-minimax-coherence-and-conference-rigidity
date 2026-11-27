# Orthogonal Minimax Coherence, Conference-Matrix Rigidity, and Cyclotomic MUB Obstructions

**Author:** Lluis Eriksson  
**Date:** November 27, 2026  
**Licenses:** MIT (code, Lean 4 proofs, tests, certificates) / CC-BY-4.0 (manuscript and figures)  
**Governance:** AIRR-FOUNDER-1.0 (prepared with Google Antigravity assistance)

## Main Results

1. **Theorem 1 (Complete Resolution & Conference-Matrix Rigidity for $d \equiv 2 \pmod{4}$):**
   For every $d = 4k + 2 \ge 6$, $\mu_{\mathbb{R}}(d) := \min_{U \in O(d)} \|U\|_{\max} \ge \frac{1}{\sqrt{d - 1}}$, with equality **if and only if** $\sqrt{d - 1}\,U$ is a conference matrix up to column permutation. Combining Paley constructions with Belevitch's theorem gives exact equality for all conference orders (including rational orthogonal $\frac{1}{3}C_{10} \in O(10,\mathbb{Q})$ and $\frac{1}{5}C_{26} \in O(26,\mathbb{Q})$) and strict inequality $\mu_{\mathbb{R}}(d) > \frac{1}{\sqrt{d - 1}}$ whenever $d - 1$ is not a sum of two squares ($d = 22, 34, 58, 70, 78, 94, \dots$).
2. **Theorem 2 (Odd-Dimension Secant Bound, Unique $d=3$ Rigidity, and Rational Circulants):**
   For every odd $d \ge 3$, $\mu_{\mathbb{R}}(d) \ge \frac{2}{\sqrt{4d - 3}} > \sqrt{\frac{2}{2d - 1}} > \frac{1}{\sqrt{d}}$. Equality reduces to a symmetric Seidel matrix with $S^2 + S = (d - 1)I_d$, whose zero trace forces $s = \sqrt{4d - 3} \mid d \implies s \mid 3$, proving equality **iff** $d = 3$ ($\mu_{\mathbb{R}}(3) = 2/3$) and strict inequality for every odd $d \ge 5$. Exact rational skew-Cayley circulants in $SO(5,\mathbb{Q})$ ($\mu = 6/11 < 3/5$) and $SO(7,\mathbb{Q})$ ($\mu = 1188/2437 < 5/7$) tighten the upper bounds.
3. **Theorem 3 (Real MUB Coherence Excess & Exhaustive $\mathbb{Z}[\zeta_{24}]$ MUB-6 Obstruction):**
   Quantifies the exact real two-basis coherence excess over the complex Welch bound $1/d$, contrasted against an exhaustive exact $\mathbb{Z}[\zeta_{24}]$ cyclotomic ring search over all $24^5 = 7{,}962{,}624$ normalized $24$th-root phase vectors unbiased to $\{I_6, F_6\}$: exactly $12$ rays survive, forming $4$ orthonormal bases with distinct-ray overlaps strictly in $\{0, 1/3\}$ and zero pairs at $1/6$.

## Two-Layer Verification & Reproduction

- **Layer 1 (Lean 4.36.0):** 20 constructive, axiom-free theorems (`0 sorry`, `0 Classical.choice`) in `lean/OrthogonalMinimaxCoherence.lean`.
- **Layer 2 (Zero-Float Python):** 16 SHA-256 certificates under `certificates/MANIFEST.json` + 56 adversarial tests in `tests/test_adversarial.py`.

```bash
lean -DwarningAsError=true lean/OrthogonalMinimaxCoherence.lean
python verification/verify_orthogonal_coherence.py
pytest -q
cd paper && pdflatex -interaction=nonstopmode main.tex && pdflatex -interaction=nonstopmode main.tex
```
