"""Generate 2 crisp publication-quality PNG figures for the paper."""
import json
import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.ticker as ticker

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10,
    "axes.labelsize": 10.5,
    "axes.titlesize": 11,
    "legend.fontsize": 8.5,
    "figure.dpi": 200,
})


def make_fig1(data, out_path):
    """Counterexample orders vs Pellegrini's GAP search boundary (1250)."""
    fig, ax = plt.subplots(figsize=(6.8, 3.9))

    labels = [
        r"$G_1$ ($p=2$, min)" + "\n" + r"$\mathbb{F}_{64}\rtimes (C_7\rtimes C_9)$",
        r"$G_2$ ($p=3$, non-hom.)" + "\n" + r"$(C_9^2\times C_3^2)\rtimes Q_8$",
        r"$F_{11}^2\rtimes \mathrm{SL}_2(5)$" + "\n" + r"($p=11$, perfect)",
        r"$G_3$ ($p=2$, non-ab.)" + "\n" + r"$P_{4096}\rtimes (C_7\rtimes C_9)$",
        r"$\mathbb{F}_7^4\rtimes \mathrm{SL}_2(5)$" + "\n" + r"($p=7$, perfect)",
        r"Non-hom. $p=2$" + "\n" + r"$(C_4^6\times C_2^6)\rtimes H$",
    ]
    orders = [
        data["G1_minimal_p2"]["order"],
        data["G2_minimal_odd_nonhom"]["order"],
        data["perfect_examples"]["F11_2_SL2_5_order"],
        data["G3_nonabelian_p2"]["order"],
        data["perfect_examples"]["F7_4_SL2_5_order"],
        data["perfect_examples"]["nonhom_p2_min_order"],
    ]
    colors = ["#1f5a8a", "#2e7d5b", "#b85c24", "#6b3f8a", "#c44536", "#3d6b99"]
    y_pos = list(range(len(labels)))

    bars = ax.barh(y_pos, orders, color=colors, edgecolor="#222222", linewidth=0.6, height=0.62)
    ax.axvline(1250, color="#c0392b", linestyle="--", linewidth=1.4, label="GAP scan bound (1,250)")
    ax.axvline(15360, color="#7f8c8d", linestyle=":", linewidth=1.4, label="AtlasRep bound (15,360)")

    ax.set_xscale("log")
    ax.set_xlim(500, 1.2e8)
    ax.set_yticks(y_pos)
    ax.set_yticklabels(labels, fontsize=8.7)
    ax.invert_yaxis()
    ax.set_xlabel("Group order $|G|$ (logarithmic scale)")
    ax.set_title("Counterexample Orders vs. Prior Computational Search Bounds")

    for bar, val in zip(bars, orders):
        ax.text(val * 1.18, bar.get_y() + bar.get_height() / 2,
                f"{val:,}", va="center", ha="left", fontsize=8.5, color="#111111")

    ax.grid(axis="x", linestyle="-", alpha=0.25)
    ax.legend(loc="lower right", frameon=True, framealpha=0.95)
    fig.tight_layout()
    fig.savefig(out_path, bbox_inches="tight", dpi=200)
    plt.close(fig)


def make_fig2(data, out_path):
    """Two-panel figure: Q_8 non-homocyclic minimal orders (odd p) and 2I order distribution."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.0, 3.3))

    # Panel A: log10(8 p^6) for odd primes p = 3..43
    ps = [r["p"] for r in data["Q8_odd_prime_lifts"]]
    ords = [r["min_nonhom_order"] for r in data["Q8_odd_prime_lifts"]]
    ax1.plot(ps, ords, marker="o", markersize=4.5, linewidth=1.5, color="#1f5a8a",
             label=r"$|(C_{p^2}^2\times C_p^2)\rtimes Q_8| = 8p^6$")
    ax1.axhline(1250, color="#c0392b", linestyle="--", linewidth=1.1, label="1,250 bound")
    ax1.set_yscale("log")
    ax1.set_xlabel("Odd prime $p$")
    ax1.set_ylabel("Group order $|G|$")
    ax1.set_title("(a) Non-homocyclic $Q_8$ family")
    ax1.grid(True, alpha=0.25)
    ax1.legend(loc="lower right", fontsize=7.8, frameon=True)

    # Panel B: element order distribution of 2I isomorphic to SL_2(5)
    dist = data["SL2_5_2I"]["order_distribution"]
    ord_keys = [1, 2, 3, 4, 5, 6, 10]
    counts = [dist[str(k)] for k in ord_keys]
    x_pos = list(range(len(ord_keys)))
    bars = ax2.bar(x_pos, counts, color="#2e7d5b", edgecolor="#222222", linewidth=0.6, width=0.65)
    ax2.set_xticks(x_pos)
    ax2.set_xticklabels([str(k) for k in ord_keys])
    ax2.set_xlabel("Element order in $2I \\cong \\mathrm{SL}_2(5)$")
    ax2.set_ylabel("Number of elements")
    ax2.set_ylim(0, 36)
    ax2.set_title("(b) Element orders in $2I$ ($|2I|=120$)")
    ax2.grid(axis="y", alpha=0.25)
    for bar, c in zip(bars, counts):
        ax2.text(bar.get_x() + bar.get_width() / 2, c + 0.8, str(c),
                 ha="center", va="bottom", fontsize=8)

    fig.tight_layout()
    fig.savefig(out_path, bbox_inches="tight", dpi=200)
    plt.close(fig)


def main():
    with open("certs/manifest.json", "r", encoding="utf-8") as fh:
        data = json.load(fh)
    os.makedirs("paper/figures", exist_ok=True)
    make_fig1(data, "paper/figures/counterexample_orders.png")
    make_fig2(data, "paper/figures/families_and_2i.png")
    print("Generated paper/figures/counterexample_orders.png and families_and_2i.png")


if __name__ == "__main__":
    main()
