#!/usr/bin/env python3
"""Generate publication-grade vector PDF figures for the S^3 Sub-Probe Marginal Duality paper."""
import math
import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.2,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "figure.dpi": 300,
    "axes.spines.top": False,
    "axes.spines.right": False,
})

OUT_DIR = os.path.join(os.path.dirname(__file__), "..", "paper")
os.makedirs(OUT_DIR, exist_ok=True)


def make_fig1():
    """Figure 1: Hierarchy of upper bounds on m_perp(S^3) from 3/4 down to 27/40 = 0.675."""
    lb = 1.0 / 3.0 + math.sqrt(3.0) / (2.0 * math.pi)  # 0.60899778
    items = [
        ("Trivial basis averaging ($3/4$)", 0.750000, "#7f8c8d"),
        ("Harmonic lifting from $S^2$ ($0.72316$)", 0.723160, "#95a5a6"),
        ("Cabello 18-ray KS ($13/18$)", 13.0 / 18.0, "#5dade2"),
        ("600-cell $H_4$ 60-ray KS ($43/60$)", 43.0 / 60.0, "#3498db"),
        ("Peres/$F_4$ 24-ray KS ($17/24$, pure or harmonic)", 17.0 / 24.0, "#2980b9"),
        ("$F_4 + R_{12}$: 2-pt Chebyshev-II Harmonic GFCN", 0.696914, "#16a085"),
        ("$F_4 + R_{12}$: + 3-pt $f_3(0,0,c)$ + Chebyshev-II", 0.693519, "#1abc9c"),
        ("$F_4 + R_{12}$: + coplanar 3/4-pt + Chebyshev-II", 0.684943, "#27ae60"),
        ("$F_4 + R_6$ (12 rays): 3-line $T_6$ proof ($49/72$)", 49.0 / 72.0, "#e67e22"),
        ("$F_4 + R_6$: full $T_6$ + pair/3-pt ($503/744$)", 503.0 / 744.0, "#d35400"),
        ("This work: $F_4 + R_{12}$ ($S_8+T_6$, $27/40$)", 0.675000, "#c0392b"),
    ]
    labels = [x[0] for x in items][::-1]
    vals = [x[1] for x in items][::-1]
    colors = [x[2] for x in items][::-1]

    fig, ax = plt.subplots(figsize=(7.2, 4.1))
    y = np.arange(len(labels))
    bars = ax.barh(y, [v - 0.60 for v in vals], left=0.60, height=0.66, color=colors, edgecolor="#222222", linewidth=0.55)
    ax.axvline(lb, color="#2c3e50", linestyle="--", linewidth=1.3, label=rf"Equatorial slab lower bound $\frac{{1}}{{3}}+\frac{{\sqrt{{3}}}}{{2\pi}} \approx {lb:.4f}$")
    ax.axvline(0.675, color="#c0392b", linestyle=":", linewidth=1.1, alpha=0.8)

    for bar, v in zip(bars, vals):
        gap_pct = 100.0 * (0.75 - v) / (0.75 - lb)
        txt = f"{v:.5f}" if v not in (0.75, 0.675) else (f"{v:.4f}" if v == 0.75 else f"0.67500 ({gap_pct:.1f}% gap)")
        if v not in (0.75, 0.675):
            txt = f"{v:.5f} ({gap_pct:.1f}%)"
        ax.text(v + 0.0018, bar.get_y() + bar.get_height() / 2.0, txt,
                va="center", ha="left", fontsize=7.8,
                fontweight=("bold" if v == 0.675 else "normal"),
                color=("#c0392b" if v == 0.675 else "#222222"))

    ax.set_yticks(y)
    ax.set_yticklabels(labels, fontsize=8.1)
    ax.set_xlim(0.600, 0.788)
    ax.set_xlabel(r"Normalized spherical measure upper bound on $m_\perp(S^3)$")
    ax.set_title(r"Hierarchy of Upper Bounds on $m_\perp(S^3)$: From $3/4$ to $27/40 = 0.675$")
    ax.legend(loc="lower right", frameon=True, framealpha=0.92)
    ax.grid(axis="x", linestyle=":", alpha=0.45)
    fig.tight_layout()
    out = os.path.join(OUT_DIR, "fig1_s3_bounds_progression.pdf")
    fig.savefig(out, bbox_inches="tight")
    plt.close(fig)
    print("Saved", out)


def make_fig2():
    """Figure 2: (a) Exact integer certificate score envelope on F_4 & R_12;
                 (b) 12-periodic Chebyshev-II zonal harmonics Z_{2k}(sqrt(c)) on S^3."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.4, 3.15))

    # Panel (a): Popcount vs max F_4 integer score (computed cleanly from exact orbit data if present, else analytical/exact profile)
    import json
    orb_path = os.path.join(os.path.dirname(__file__), "..", "data", "f4_orbits_6437.json")
    import sys
    sys.path.insert(0, os.path.dirname(__file__))
    import verify_all as va
    bases, s8_list, t6_list = va.discover_f4_structures()
    with open(orb_path, "r", encoding="utf-8") as fh:
        orb_data = json.load(fh)
    reps, sizes = orb_data["reps"], orb_data["sizes"]

    max_by_pop = {}
    min_by_pop = {}
    for m, sz in zip(reps, sizes):
        pop = m.bit_count()
        sc = 20 * pop
        for a, b in s8_list:
            m1 = ((m>>a[0])&1) | (((m>>a[1])&1)<<1) | (((m>>a[2])&1)<<2) | (((m>>a[3])&1)<<3)
            m2 = ((m>>b[0])&1) | (((m>>b[1])&1)<<1) | (((m>>b[2])&1)<<2) | (((m>>b[3])&1)<<3)
            sc += va.S8_MAT[va.C4_LUT[m1]][va.C4_LUT[m2]]
        for a, b in t6_list:
            p1 = ((m>>a[0])&1) + ((m>>a[1])&1) + ((m>>a[2])&1)
            p2 = ((m>>b[0])&1) + ((m>>b[1])&1) + ((m>>b[2])&1)
            sc += va.T6_MAT[p1][p2]
        if pop not in max_by_pop or sc > max_by_pop[pop]:
            max_by_pop[pop] = sc
        if pop not in min_by_pop or sc < min_by_pop[pop]:
            min_by_pop[pop] = sc

    pops = sorted(max_by_pop.keys())
    maxs = [max_by_pop[p] for p in pops]
    mins = [min_by_pop[p] for p in pops]
    naive = [20 * p for p in pops]

    ax1.fill_between(pops, mins, maxs, color="#3498db", alpha=0.22, label=r"$F_4$ dual score range")
    ax1.plot(pops, maxs, "o-", color="#c0392b", markersize=3.8, linewidth=1.4, label=r"$\max_{|M|=k}\Phi_{F_4}(M)$")
    ax1.plot(pops, naive, "--", color="#7f8c8d", linewidth=1.0, label=r"Uncoupled $20|M|$")
    ax1.axhline(306, color="#c0392b", linestyle=":", linewidth=1.1, label=r"Exact ceiling $B_1 = 306$")
    ax1.scatter([15, 16, 17], [306, 306, 306], color="#c0392b", s=34, zorder=5)
    ax1.annotate("Tight at $k\\in\\{15,16,17\\}$\n(2,112 raw masks)", xy=(16, 306), xytext=(7.2, 326),
                 arrowprops=dict(arrowstyle="->", color="#c0392b", lw=0.8), fontsize=7.6, color="#c0392b")
    ax1.set_xlabel(r"Subset size $|M|$ in $F_4$ ($0 \leq |M| \leq 17$)")
    ax1.set_ylabel(r"Scaled dual score $\Phi_{F_4}(M)$ ($\times 480$)")
    ax1.set_title(r"(a) Exact $F_4$ Dual Envelope Across All $5.81\times 10^6$ Masks")
    ax1.set_xlim(-0.5, 17.8)
    ax1.set_ylim(-15, 360)
    ax1.legend(loc="lower right", fontsize=7.3, frameon=True)
    ax1.grid(linestyle=":", alpha=0.45)

    # Panel (b): 12-periodic Chebyshev-II Z_{2k}(sqrt(c)) = U_{2k}(sqrt(c))/(2k+1) for k = 1..24!
    ks = np.arange(1, 25)
    specs = [
        (0, r"$c=0$ ($90^\circ$)", "#2c3e50", "o-"),
        (1, r"$c=1/4$ ($60^\circ$)", "#2980b9", "s-"),
        (2, r"$c=1/2$ ($45^\circ$)", "#16a085", "^-"),
        (3, r"$c=3/4$ ($30^\circ$)", "#e67e22", "d-"),
    ]
    for c4, lbl, col, fmt in specs:
        u = [1, c4 - 1]
        for _ in range(2, 25):
            u.append((c4 - 2) * u[-1] - u[-2])
        zs = [u[k] / (2 * k + 1) for k in ks]
        ax2.plot(ks, zs, fmt, color=col, markersize=3.2, linewidth=1.1, label=lbl, alpha=0.9)
    env = 2.0 / (2 * ks + 1)
    ax2.plot(ks, env, "k--", linewidth=0.9, alpha=0.65, label=r"$\pm 2/(2k+1)$ envelope")
    ax2.plot(ks, -env, "k--", linewidth=0.9, alpha=0.65)
    ax2.axvline(12.5, color="#7f8c8d", linestyle=":", linewidth=1.0)
    ax2.text(12.8, 0.56, "Period 12\nrepeat", fontsize=7.5, color="#555555")
    ax2.set_xlabel(r"Even harmonic index $k$ (degree $2k$)")
    ax2.set_ylabel(r"$Z_{2k}(\sqrt{c}) = U_{2k}(\sqrt{c}) / (2k+1)$")
    ax2.set_title(r"(b) Exact 12-Periodic $S^3$ Chebyshev-II Harmonics")
    ax2.set_xlim(0.5, 24.5)
    ax2.set_ylim(-0.55, 0.72)
    ax2.legend(loc="upper right", fontsize=7.0, ncol=1, frameon=True)
    ax2.grid(linestyle=":", alpha=0.45)

    fig.tight_layout()
    out = os.path.join(OUT_DIR, "fig2_certificate_and_harmonics.pdf")
    fig.savefig(out, bbox_inches="tight")
    plt.close(fig)
    print("Saved", out)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
