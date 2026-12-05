"""Generate publication-quality 2-panel figure for Cycle 31:
  (a) Complete Q_4 k-hitting hierarchy gamma_4^(k) for k = 1..8 (exact gamma_4^(5) = 1/3,
      strict separations gamma_4^(2) <= 1/4 < gamma_4^(3) and gamma_4^(5) = 1/3 < gamma_4^(6),
      plus gamma_4^(4) > 31/100 and gamma_4^(7) > 48/100).
  (b) Even-distance vs odd-distance doubly-punctured 4-cubes (d = 1, 2, 3, 4) and
      the exact finite-n envelope for gamma_4^(5) = 1/3 crossing 11/16 at n = 219.
"""

import pathlib
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt


def main() -> None:
    root = pathlib.Path(__file__).resolve().parent.parent
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.6, 4.4), dpi=220)
    plt.rcParams.update({"font.size": 9.5, "axes.labelsize": 10, "axes.titlesize": 10.5})

    # --- Panel (a): Complete Q_4 k-hitting hierarchy (k = 1..8) ---
    ks = np.arange(1, 9)
    # Best known lower bounds on gamma_4^(k) (k=1: C27 >3/20, k=2: C30 >0.2109, k=3..7: this work, k=8: 1/2 exact)
    lbs = [0.1502, 0.210906, 5271571 / 20480000, 59870137 / 192000000, 1.0 / 3.0, 165741439 / 384000000, 30835573 / 64000000, 0.5]
    # Best modular upper bounds on gamma_4^(k) (mod-5: 1/5, mod-4: 1/4, mod-3: 1/3 for k=3,4,5, mod-2: 1/2 for k=6,7,8)
    ubs = [0.20, 0.25, 1.0 / 3.0, 1.0 / 3.0, 1.0 / 3.0, 0.5, 0.5, 0.5]
    triv = ks / 16.0

    ax1.plot(ks, triv, color="#888888", ls=":", lw=1.4, marker="x", ms=5, label=r"Trivial $Q_4$-averaging ($k/16$)")
    for i, k in enumerate(ks):
        if ubs[i] > lbs[i] + 1e-9:
            is_prior = k in (1, 2)
            bar_col = "#ff7f0e" if is_prior else "#1f77b4"
            lb_col = "#d95f02" if is_prior else "#d62728"
            ls_lb = "--" if is_prior else "-"
            ax1.bar(k, ubs[i] - lbs[i], bottom=lbs[i], width=0.44, color=bar_col, alpha=0.22, edgecolor=bar_col, lw=1.1, ls="--" if is_prior else "-")
            ax1.plot([k - 0.24, k + 0.24], [lbs[i], lbs[i]], color=lb_col, lw=2.3, ls=ls_lb)
            ax1.plot([k - 0.24, k + 0.24], [ubs[i], ubs[i]], color="#2ca02c", lw=2.0)
        else:
            ax1.scatter([k], [lbs[i]], color="#d62728", s=72, zorder=6, edgecolor="#111111", lw=0.9)
    # Dummy handles
    ax1.plot([], [], color="#d62728", lw=2.4, label=r"This work: certified LB on $\gamma_4^{(k)}$ ($3\leq k\leq 7$)")
    ax1.plot([], [], color="#d95f02", lw=2.2, ls="--", label=r"Prior companion LB ($k=1,2$)")
    ax1.plot([], [], color="#2ca02c", lw=2.0, label=r"Modular layer upper bound ($1/5, 1/4, 1/3, 1/2$)")
    ax1.scatter([], [], color="#d62728", s=55, edgecolor="#111111", lw=0.9, label=r"Exact value ($\gamma_4^{(5)}=1/3$ [this work], $\gamma_4^{(8)}=1/2$)")

    ax1.axhline(0.25, color="#ff7f0e", ls="--", lw=1.0, alpha=0.75)
    ax1.axhline(1.0 / 3.0, color="#9467bd", ls="--", lw=1.0, alpha=0.75)
    ax1.annotate(r"Exact $\gamma_4^{(5)} = 1/3$" + "\n(stability $1/80$)", xy=(5.0, 1.0 / 3.0), xytext=(2.4, 0.42),
                 arrowprops=dict(arrowstyle="->", color="#b01010", lw=1.1), fontsize=8.3, fontweight="bold",
                 color="#900c0c", bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="#d62728", alpha=0.92))
    ax1.set_xticks(ks)
    ax1.set_xticklabels([f"$k={k}$" for k in ks])
    ax1.set_ylim(0.05, 0.56)
    ax1.set_ylabel(r"$k$-hitting density $\gamma_4^{(k)}$")
    ax1.set_title(r"(a) Lower $Q_4$ $k$-Hitting Hierarchy ($1 \leq k \leq 8$)")
    ax1.legend(loc="lower right", fontsize=7.0, framealpha=0.93)
    ax1.grid(axis="y", ls=":", alpha=0.35)

    # --- Panel (b): Exact finite-n envelope for gamma_4^(5) = 1/3 & doubly-punctured Q_4 ---
    ns = np.unique(np.concatenate([np.arange(35, 250, 1), np.geomspace(250, 20000, 300).astype(int)]))
    env5 = (2.0 / 3.0) + (359.0 / 80.0) / (ns - 3.0) + (53.0 / 30.0) / ((ns - 2.0) * (ns - 3.0))
    env_d2 = (6212457 / 8000000) + (36685529 / 4000000) / (ns - 3.0) + (9545789 / 8000000) / ((ns - 2.0) * (ns - 3.0))
    env_d4 = (79798843 / 102400000) + (6696609 / 800000) / (ns - 3.0) + (32399807 / 32000000) / ((ns - 2.0) * (ns - 3.0))

    ax2.plot(ns, env_d4, color="#ff7f0e", lw=1.9, label=r"$Q_4 \setminus \{0000,1111\}$ ($d=4$, $<4/5$ for $n\geq 408$)")
    ax2.plot(ns, env_d2, color="#1f77b4", lw=1.9, ls="-.", label=r"$Q_4 \setminus \{0000,0011\}$ ($d=2$, $<4/5$ for $n\geq 395$)")
    ax2.plot(ns, env5, color="#d62728", lw=2.2, label=r"$\mathcal{F}_{\geq 12}(Q_4)$ ($\gamma_4^{(5)}=1/3$, $<11/16$ for $n\geq 219$)")
    ax2.axhline(0.80, color="#666666", ls="--", lw=1.0, alpha=0.8)
    ax2.axhline(11.0 / 16.0, color="#9467bd", ls=":", lw=1.1, alpha=0.85)
    ax2.axhline(2.0 / 3.0, color="#2ca02c", ls=":", lw=1.1, alpha=0.85)
    ax2.text(44, 0.803, r"$4/5$", fontsize=7.8, color="#555555")
    ax2.text(14500, 11.0 / 16.0 + 0.003, r"$11/16$", fontsize=7.8, color="#6b3fa0", ha="right")
    ax2.text(14500, 2.0 / 3.0 - 0.011, r"$2/3$", fontsize=7.8, color="#1f7a1f", ha="right")

    for px, py, txt, off in [
        (219, 11.0 / 16.0, r"$n=219$", (10, 12)),
        (395, 0.80, r"$n=395$", (-54, -18)),
        (408, 0.80, r"$n=408$", (10, 10)),
    ]:
        ax2.scatter([px], [py], color="#111111", s=24, zorder=5)
        ax2.annotate(txt, (px, py), xytext=off, textcoords="offset points", fontsize=7.9,
                     arrowprops=dict(arrowstyle="->", lw=0.7, color="#333333"))

    ax2.set_xscale("log")
    ax2.set_xlim(40, 20000)
    ax2.set_ylim(0.65, 0.90)
    ax2.set_xlabel(r"Hypercube dimension $n$ (log scale)")
    ax2.set_ylabel(r"Certified upper bound on $\mathrm{ex}_v(Q_n, \mathcal{F})/2^n$")
    ax2.set_title(r"(b) Explicit All-$n$ Finite-Dimension Envelopes")
    ax2.legend(loc="upper right", fontsize=7.3, framealpha=0.93)
    ax2.grid(True, which="both", ls=":", alpha=0.32)

    fig.tight_layout()
    out_dir = root / "paper" / "figures"
    out_dir.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_dir / "khitting_q4_hierarchy.pdf", bbox_inches="tight")
    fig.savefig(out_dir / "khitting_q4_hierarchy.png", bbox_inches="tight", dpi=200)
    print("Saved khitting_q4_hierarchy.pdf/.png successfully!")


if __name__ == "__main__":
    main()
