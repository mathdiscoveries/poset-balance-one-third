#!/usr/bin/env python3
"""Generate Page-1 panoramic hero graphic at 1:1 print scale (6.51 x 1.72 in)."""

# Standard Library
import argparse
import math
import pathlib

# Third-Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt


S_DAGGER = {
    7: 1075648,
    8: 18874368,
    9: 387420489,
    10: 9775473598,
}


def fib_seq(limit):
    """Return Fibonacci numbers F_0 .. F_limit."""
    fibs = [0, 1]
    while len(fibs) <= limit:
        fibs.append(fibs[-1] + fibs[-2])
    return fibs


def main():
    """Render hero_poset_balance_one_third.png and audit receipt."""
    parser = argparse.ArgumentParser(
        description='Generate panoramic Page-1 hero graphic.'
    )
    parser.add_argument(
        '-o', '--output',
        default=str(
            pathlib.Path(__file__).resolve().parent
            / 'hero_poset_balance_one_third.png'
        ),
        help='Output PNG path.',
    )
    args = parser.parse_args()
    out_png = pathlib.Path(args.output)
    out_txt = out_png.with_suffix('.out')

    plt.rcParams.update({
        'font.family': 'DejaVu Sans',
        'font.size': 8.0,
        'axes.edgecolor': '#4A5568',
        'axes.linewidth': 0.7,
        'xtick.labelsize': 8.0,
        'ytick.labelsize': 8.0,
    })

    # 1:1 print scale for width=0.96\linewidth on letterpaper (0.68in margins)
    # 6.51 x 1.552 in => aspect ratio 4.19:1 (strictly in [3.2, 4.2])
    fig, (ax1, ax2, ax3) = plt.subplots(
        1, 3, figsize=(6.51, 1.552), dpi=300,
        gridspec_kw={'width_ratios': [1.05, 1.05, 1.05], 'wspace': 0.35},
    )

    navy = '#1B4F72'
    green = '#1E6B45'
    crimson = '#A62626'
    amber = '#B86B00'
    slate = '#4A5568'

    # --- Panel A: Intermediate Small-Range Fiber Constant (D = 7..10) ---
    ds = [7, 8, 9, 10]
    log_acpp = [
        -math.log10(12) - 3 * (d + 1) * math.log10(d + 1) for d in ds
    ]
    log_star = [
        math.log10(309) - math.log10(2500 * d * (d + 2))
        - (d - 2) * math.log10(d + 1)
        for d in ds
    ]
    log_dag = [
        math.log10(309) - math.log10(2500 * S_DAGGER[d]) for d in ds
    ]
    ax1.plot(ds, log_acpp, 'o--', color=crimson, lw=1.3, ms=3.4)
    ax1.plot(ds, log_star, 's-', color=navy, lw=1.4, ms=3.4)
    ax1.plot(ds, log_dag, '^-', color=green, lw=1.4, ms=3.6)
    ax1.vlines(7.0, log_acpp[0], log_star[0], color=navy, ls=':', lw=1.1)
    # Direct inline curve labels — zero legend box collisions
    ax1.text(10.05, -2.0, r'$\eta_D^\star,\eta_D^\dagger$', fontsize=8.0,
             fontweight='bold', color=navy, ha='right', va='top')
    ax1.text(7.22, -16.5, r'$>3.39{\times}10^{15}\times$',
             fontsize=8.0, fontweight='bold', color=navy, va='center', ha='left')
    ax1.text(7.10, -33.8, 'ACPP', fontsize=8.0, fontweight='bold',
             color=crimson, ha='left', va='center')
    ax1.set_title('A. Fiber Constant ($D=7..10$)', fontsize=8.3,
                  fontweight='bold', color='#163A54', pad=3.5)
    ax1.set_xlabel('Range $D$', fontsize=8.0, labelpad=1.5)
    ax1.set_ylabel(r'$\log_{10}(\eta_D)$', fontsize=8.0, labelpad=1.5)
    ax1.set_xticks(ds)
    ax1.set_yticks([-35, -25, -15, -5])
    ax1.set_ylim(-38, -0.5)
    ax1.set_xlim(6.8, 10.2)
    ax1.grid(True, ls=':', alpha=0.4)

    # --- Panel B: Series-Parallel Sharp Gap (1/3, 8/21) & Limit 1/2 ---
    ax2.axvspan(1 / 3, 8 / 21, color='#FCEAEA', alpha=0.95, zorder=1)
    ax2.axvline(1 / 3, color=navy, ls='--', lw=1.0, zorder=2)
    ax2.axvline(8 / 21, color=green, ls='--', lw=1.0, zorder=2)
    ax2.axvline(0.5, color='#163A54', ls='-', lw=1.3, zorder=2)

    ax2.plot([1 / 3], [0.42], marker='D', color=navy, ms=4.5, zorder=5)
    ax2.plot([8 / 21], [0.42], marker='s', color=green, ms=4.5, zorder=5)
    ax2.plot([2 / 5], [0.42], marker='o', color=amber, ms=4.2, zorder=5)
    pk_vals = [(3 * k + 8) / (6 * k + 21) for k in range(1, 11)]
    ax2.plot(pk_vals, [0.60] * len(pk_vals), 'o', color=slate, ms=2.6, zorder=4)

    ax2.text((1 / 3 + 8 / 21) / 2, 0.82, 'Gap', ha='center', va='center',
             fontsize=8.0, fontweight='bold', color=crimson)
    ax2.text(1 / 3 + 0.002, 0.14, r'$1/3$', ha='left', va='center',
             fontsize=8.0, fontweight='bold', color=navy)
    ax2.text(8 / 21 + 0.004, 0.14, r'$8/21$', ha='left', va='center',
             fontsize=8.0, fontweight='bold', color=green)
    ax2.text(0.494, 0.82, r'$1/2$', ha='right', va='center',
             fontsize=8.0, fontweight='bold', color='#163A54')

    ax2.set_title(r'B. $\mathcal{SP}$ Gap $(1/3, 8/21)$', fontsize=8.3,
                  fontweight='bold', color='#163A54', pad=3.5)
    ax2.set_xlabel(r'Balance $\delta(P)$', fontsize=8.0, labelpad=1.5)
    ax2.set_xlim(0.322, 0.514)
    ax2.set_ylim(0.0, 1.0)
    ax2.set_xticks([0.35, 0.40, 0.45, 0.50])
    ax2.set_yticks([])
    ax2.grid(True, axis='x', ls=':', alpha=0.4)

    # --- Panel C: Fibonacci Posets F_n (3 <= n <= 14) ---
    fibs = fib_seq(18)
    ns = list(range(3, 15))
    bdry = [fibs[n - 1] / fibs[n + 1] for n in ns]
    center = [
        fibs[(n - 2) // 2 + 1] * fibs[n - 1 - (n - 2) // 2] / fibs[n + 1]
        for n in ns
    ]
    c_bft = (5 - math.sqrt(5)) / 10
    ax3.plot(ns, bdry, 'o-', color=navy, lw=1.4, ms=3.2, label=r'$\delta(F_n)$')
    ax3.plot(ns, center, 's--', color=amber, lw=1.2, ms=2.8, label='Center')
    ax3.axhline(1 / 3, color=green, ls='-.', lw=1.0)
    ax3.axhline(c_bft, color=crimson, ls=':', lw=1.0)
    ax3.text(14.1, 0.340, r'$1/3$', ha='right', va='bottom',
             fontsize=8.0, color=green, fontweight='bold')
    ax3.text(14.1, 0.285, r'$C_{\mathrm{BFT}}$', ha='right', va='bottom',
             fontsize=8.0, color=crimson, fontweight='bold')
    ax3.set_title(r'C. Fibonacci $F_n$ ($3 \leq n \leq 14$)', fontsize=8.3,
                  fontweight='bold', color='#163A54', pad=3.5)
    ax3.set_xlabel('Order $n$', fontsize=8.0, labelpad=1.5)
    ax3.set_ylabel('Balance', fontsize=8.0, labelpad=1.5)
    ax3.set_xticks([3, 6, 9, 12, 14])
    ax3.set_yticks([0.20, 0.30, 0.40])
    ax3.set_ylim(0.18, 0.425)
    ax3.set_xlim(2.5, 14.5)
    ax3.grid(True, ls=':', alpha=0.4)
    ax3.legend(loc='lower right', fontsize=7.6, frameon=False,
               handlelength=1.4, borderpad=0.1, labelspacing=0.15)

    for ax in (ax1, ax2, ax3):
        ax.spines['top'].set_visible(False)
        ax.spines['right'].set_visible(False)
        ax.tick_params(length=2.5, pad=1.5)

    fig.subplots_adjust(left=0.075, right=0.988, top=0.85, bottom=0.24)
    fig.savefig(out_png, dpi=300)
    plt.close(fig)

    out_txt.write_text(
        'figure: hero_poset_balance_one_third.png\n'
        'dpi: 300\n'
        'size_in: 6.51x1.552\n'
        'aspect_ratio: 4.19\n'
        f'd7_log10_acpp: {log_acpp[0]:.6f}\n'
        f'd7_log10_star: {log_star[0]:.6f}\n'
        f'd7_log10_dagger: {log_dag[0]:.6f}\n'
        'sp_gap: 1/3..8/21..1/2\n'
        f'f14_boundary: {fibs[13]}/{fibs[15]}\n',
        encoding='utf-8',
    )


if __name__ == '__main__':
    main()
