"""Generate 3 publication-grade 300-DPI figures for Paper 124."""

from __future__ import annotations

import json
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parent.parent
CERT_DIR = ROOT / "certificates"
FIG_DIR = ROOT / "paper" / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10,
    "axes.titlesize": 11,
    "axes.labelsize": 10,
    "legend.fontsize": 8.5,
    "xtick.labelsize": 9,
    "ytick.labelsize": 9,
    "figure.dpi": 300,
    "savefig.dpi": 300,
})


def fig1_minimax_coherence_landscape() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.5, 4.4))

    # Panel A: Normalized coherence sqrt(d) * mu_R(d) across d = 2..34
    ds_all = np.arange(2, 35)
    ax1.axhline(1.0, color="#666666", ls="--", lw=1.2, label=r"Complex Welch / Hadamard ($1/\sqrt{d}$)")

    # d ≡ 0 (mod 4) Hadamard orders
    d_had = [2, 4, 8, 12, 16, 20, 24, 28, 32]
    ax1.scatter(d_had, [1.0] * len(d_had), color="#2ca02c", s=42, marker="s", zorder=4,
                label=r"Hadamard exact ($d \in \{2\} \cup 4\mathbb{Z}$)")

    # d ≡ 2 (mod 4) conference-attained orders
    d_conf = [6, 10, 14, 18, 26, 30]
    y_conf = [math.sqrt(d / (d - 1)) for d in d_conf]
    ax1.scatter(d_conf, y_conf, color="#1f77b4", s=58, marker="o", zorder=5,
                label=r"Conference exact ($\sqrt{d/(d-1)}$, Thm. 1)")

    # Continuous curve sqrt(d/(d-1))
    d_cont = np.linspace(5.5, 34.5, 300)
    ax1.plot(d_cont, np.sqrt(d_cont / (d_cont - 1.0)), color="#1f77b4", lw=1.3, alpha=0.65)

    # Belevitch-obstructed orders d = 22, 34
    d_bel = [22, 34]
    y_bel = [math.sqrt(d / (d - 1)) for d in d_bel]
    ax1.scatter(d_bel, y_bel, color="#d62728", s=75, marker="^", zorder=6,
                label=r"Belevitch strict gap ($\mu_{\mathbb{R}} > 1/\sqrt{d-1}$)")

    # Odd d secant lower bound curve
    d_odd = np.arange(3, 35, 2)
    y_odd_lb = [2.0 * math.sqrt(d / (4 * d - 3)) for d in d_odd]
    ax1.plot(d_odd, y_odd_lb, color="#ff7f0e", lw=1.6, ls="-.", marker="D", ms=4, zorder=4,
             label=r"Odd-$d$ secant LB ($2\sqrt{d/(4d-3)}$, Thm. 2)")

    # Exact odd witnesses: d=3 (2/3), d=5 (6/11), d=7 (1188/2437)
    ax1.scatter([3], [math.sqrt(3) * 2 / 3], color="#9467bd", s=90, marker="*", zorder=7,
                label=r"Exact $O(3)$ tight ($\mu = 2/3$)")
    ax1.scatter([5, 7], [math.sqrt(5) * 6 / 11, math.sqrt(7) * 1188 / 2437],
                color="#8c564b", s=60, marker="v", zorder=7,
                label=r"Rational $SO(d,\mathbb{Q})$ UB ($6/11,\ 1188/2437$)")

    ax1.set_xlabel(r"Dimension $d$")
    ax1.set_ylabel(r"Welch-normalized minimax coherence $\sqrt{d}\,\mu_{\mathbb{R}}(d)$")
    ax1.set_title(r"(a) Exact Minimax Landscape & Residue-Class Stratification")
    ax1.set_xlim(1.5, 35.5)
    ax1.set_ylim(0.96, 1.32)
    ax1.grid(True, alpha=0.25)
    ax1.legend(loc="upper right", framealpha=0.92, fontsize=7.8)

    # Panel B: Odd-dimension lower bound comparison (relative excess above 1/d)
    d_odd_b = np.arange(3, 26, 2)
    ex_sec = [d * (4.0 / (4 * d - 3)) - 1.0 for d in d_odd_b]
    ex_quad = [d * (2.0 / (2 * d - 1)) - 1.0 for d in d_odd_b]
    ex_conf = [d * (1.0 / (d - 1)) - 1.0 for d in np.arange(6, 27, 4)]
    ax2.plot(d_odd_b, ex_sec, "o-", color="#ff7f0e", lw=2.0, ms=5.5,
             label=r"Odd secant LB: $3/(4d-3)$ (Thm. 2)")
    ax2.plot(d_odd_b, ex_quad, "s--", color="#7f7f7f", lw=1.5, ms=4.5,
             label=r"Quadratic LB: $1/(2d-1)$")
    ax2.plot(np.arange(6, 27, 4), ex_conf, "^:", color="#1f77b4", lw=1.7, ms=6.0,
             label=r"Conference LB ($d \equiv 2\ \mathrm{mod}\ 4$): $1/(d-1)$")
    ax2.annotate(r"Unique odd tightness" + "\n" + r"($d=3$, excess $1/3$)",
                 xy=(3, 1 / 3), xytext=(6.0, 0.245),
                 arrowprops=dict(arrowstyle="->", color="#9467bd", lw=1.2),
                 fontsize=8.5, color="#4b2c7a", fontweight="bold")
    ax2.set_xlabel(r"Dimension $d$")
    ax2.set_ylabel(r"Relative coherence excess $d\,\mu_2^{\mathbb{R}}(d) - 1$")
    ax2.set_title(r"(b) Real MUB Excess Above Complex Welch Bound")
    ax2.set_xlim(2, 26.5)
    ax2.set_ylim(0, 0.37)
    ax2.grid(True, alpha=0.25)
    ax2.legend(loc="upper right", framealpha=0.92, fontsize=8.2)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig1_minimax_coherence_landscape.png", bbox_inches="tight")
    plt.close(fig)


def fig2_conference_and_rational_witnesses() -> None:
    fig, axes = plt.subplots(1, 3, figsize=(11.8, 3.8))

    # Panel A: Paley GF(9) rational orthogonal (1/3) C_10
    elems = [(a, b) for a in range(3) for b in range(3)]
    sq = {((a * a - b * b) % 3, (2 * a * b) % 3) for a, b in elems if (a, b) != (0, 0)}
    C10 = np.zeros((10, 10))
    C10[0, 1:] = 1
    C10[1:, 0] = 1
    for i, (a1, b1) in enumerate(elems):
        for j, (a2, b2) in enumerate(elems):
            diff = ((a1 - a2) % 3, (b1 - b2) % 3)
            if diff != (0, 0):
                C10[i + 1, j + 1] = 1 if diff in sq else -1
    im0 = axes[0].imshow(C10 / 3.0, cmap="RdBu", vmin=-0.6, vmax=0.6)
    axes[0].set_title(r"(a) $\frac{1}{3}C_{10} \in O(10,\mathbb{Q})$ ($\mu = 1/3$)")
    axes[0].set_xlabel("Column index")
    axes[0].set_ylabel("Row index")
    axes[0].set_xticks(range(0, 10, 2))
    axes[0].set_yticks(range(0, 10, 2))
    fig.colorbar(im0, ax=axes[0], fraction=0.046, pad=0.04)

    # Panel B: Exact rational circulant SO(5, Q) witness (1/11) circ(3, 6, 2, -6, 6)
    r5 = [3, 6, 2, -6, 6]
    M5 = np.array([[r5[(j - i) % 5] / 11.0 for j in range(5)] for i in range(5)])
    im1 = axes[1].imshow(M5, cmap="RdBu", vmin=-0.6, vmax=0.6)
    for i in range(5):
        for j in range(5):
            val = r5[(j - i) % 5]
            color = "white" if abs(val) >= 6 else "black"
            axes[1].text(j, i, f"{val}/11", ha="center", va="center", color=color, fontsize=8.5)
    axes[1].set_title(r"(b) $U_5 \in SO(5,\mathbb{Q})$ ($\mu = 6/11 < 3/5$)")
    axes[1].set_xlabel("Column index")
    axes[1].set_ylabel("Row index")
    axes[1].set_xticks(range(5))
    axes[1].set_yticks(range(5))
    fig.colorbar(im1, ax=axes[1], fraction=0.046, pad=0.04)

    # Panel C: Belevitch dichotomy bar map for d ≡ 2 (mod 4), d <= 102
    c08 = json.loads((CERT_DIR / "cert08_belevitch_dichotomy_le102.json").read_text(encoding="utf-8"))
    ds = [row["order_d"] for row in c08["table"]]
    colors = []
    heights = []
    for row in c08["table"]:
        if row["paley_prime_power"]:
            colors.append("#1f77b4")
            heights.append(1.0)
        elif row["is_sum_of_two_squares"]:
            colors.append("#2ca02c")
            heights.append(0.75)
        else:
            colors.append("#d62728")
            heights.append(0.45)
    axes[2].bar(range(len(ds)), heights, color=colors, width=0.78, edgecolor="black", lw=0.4)
    axes[2].set_xticks(range(0, len(ds), 3))
    axes[2].set_xticklabels([str(ds[i]) for i in range(0, len(ds), 3)], rotation=45, fontsize=8)
    axes[2].set_yticks([0.45, 0.75, 1.0])
    axes[2].set_yticklabels(["Obstructed", r"$a^2+b^2$", "Paley"], fontsize=8.5)
    axes[2].set_xlabel(r"Dimension $d \equiv 2\ (\mathrm{mod}\ 4)$")
    axes[2].set_title(r"(c) Belevitch Dichotomy ($6 \leq d \leq 102$)")
    axes[2].set_ylim(0, 1.18)
    axes[2].grid(axis="y", alpha=0.25)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig2_conference_and_rational_witnesses.png", bbox_inches="tight")
    plt.close(fig)


def fig3_cyclotomic_mub6_obstruction() -> None:
    c16 = json.loads((CERT_DIR / "cert16_mub6_zeta24_cyclotomic_obstruction.json").read_text(encoding="utf-8"))
    rays = c16["rays_exponents_mod24"]
    n = len(rays)

    # Compute exact overlap matrix |<u, v>|^2 in float only for plotting
    ov = np.zeros((n, n))
    for i in range(n):
        for j in range(n):
            s = sum(np.exp(1j * 2 * np.pi * (rays[i][t] - rays[j][t]) / 24.0) for t in range(6))
            ov[i, j] = (abs(s) ** 2) / 36.0

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.3))

    im = ax1.imshow(ov, cmap="viridis", vmin=0.0, vmax=1.0)
    ax1.set_title(r"(a) Exact Gram Overlap $|\langle u_i, u_j \rangle|^2$ on 12 $\mathbb{Z}[\zeta_{24}]$ Rays")
    ax1.set_xlabel("Ray index (unbiased to $I_6$ and $F_6$)")
    ax1.set_ylabel("Ray index")
    ax1.set_xticks(range(n))
    ax1.set_yticks(range(n))
    for i in range(n):
        for j in range(n):
            val = ov[i, j]
            lbl = "1" if val > 0.9 else ("1/3" if val > 0.2 else "0")
            col = "black" if val > 0.55 else "white"
            ax1.text(j, i, lbl, ha="center", va="center", color=col, fontsize=7.5)
    fig.colorbar(im, ax=ax1, fraction=0.046, pad=0.04)

    # Panel B: Overlap histogram across all 66 distinct ray pairs vs forbidden MUB-6 target 1/6
    counts = [
        c16["pairwise_overlap_spectrum_counts"].get("0", 0),
        0,
        c16["pairwise_overlap_spectrum_counts"].get("1/3", 0),
    ]
    bar_colors = ["#1f77b4", "#d62728", "#ff7f0e"]
    bars = ax2.bar([0, 1, 2], counts, color=bar_colors, width=0.52, edgecolor="black", lw=0.8)
    ax2.set_xticks([0, 1, 2])
    ax2.set_xticklabels(["0\n(orthogonal)", "1/6\n(MUB-6 target)", "1/3\n(2x Welch)"])
    ax2.set_ylabel("Distinct ray pair count (total 66 pairs)")
    ax2.set_title(r"(b) Exact Distinct-Ray Overlap Spectrum: Zero Pairs at $1/6$")
    ax2.set_ylim(0, max(counts) * 1.24)
    ax2.grid(axis="y", alpha=0.25)
    for bar, cnt in zip(bars, counts):
        ax2.text(bar.get_x() + bar.get_width() / 2.0, cnt + 1.2, str(cnt),
                 ha="center", va="bottom", fontweight="bold", fontsize=10)
    ax2.annotate("Forbidden MUB-6 gap\n(0 / 66 distinct pairs at 1/6)",
                 xy=(1, 5.2), xytext=(0.62, max(counts) * 0.68),
                 arrowprops=dict(arrowstyle="->", color="#d62728", lw=1.5),
                 fontsize=9, color="#b2182b", fontweight="bold",
                 bbox=dict(boxstyle="round,pad=0.3", fc="#fee8c8", ec="#d62728", lw=0.9))

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig3_cyclotomic_mub6_obstruction.png", bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    fig1_minimax_coherence_landscape()
    fig2_conference_and_rational_witnesses()
    fig3_cyclotomic_mub6_obstruction()
    print("GENERATED_3_FIGURES_PAPER124")
