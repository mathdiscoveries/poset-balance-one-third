#!/usr/bin/env python3
"""Generate Figure 2: Series-parallel gap and Beta-mode step envelope."""

# Standard Library
import argparse
import math
import pathlib

# Third-Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt


def max_beta_ratio(a, b):
    """Return max_{i in mid-window} 7 * a * g_{a-1}(i-1) / (b + 1)."""
    n = a - 1
    mid = (a + 1) // 2
    lo = max(2, mid - 2)
    hi = min(a - 1, mid + 2)
    best = 0.0
    for i in range(lo, hi + 1):
        r = i - 1
        comb = math.comb(n, r)
        g = comb * ((r / n) ** r) * (((n - r) / n) ** (n - r))
        val = 7.0 * a * g / (b + 1)
        if val > best:
            best = val
    return best


def main():
    """Render series_parallel_gap.png and write audit receipt."""
    parser = argparse.ArgumentParser(
        description='Generate Figure 2 (series-parallel gap).'
    )
    parser.add_argument(
        '-o', '--output',
        default=str(
            pathlib.Path(__file__).resolve().parent
            / 'series_parallel_gap.png'
        ),
        help='Output PNG path.',
    )
    args = parser.parse_args()
    out_png = pathlib.Path(args.output)
    out_txt = out_png.with_suffix('.out')

    navy = '#1B4F72'
    green = '#1E6B45'
    crimson = '#A62626'
    amber = '#B86B00'
    slate = '#4A5568'

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(6.0, 1.95), dpi=300)

    # Left panel: Series-parallel balance spectrum on (0.32, 0.515]
    ax1.axvspan(1 / 3, 8 / 21, color='#FCEAEA', alpha=0.90, zorder=1)
    ax1.text(
        (1 / 3 + 8 / 21) / 2, 0.84,
        'Gap\n(1/3,8/21)',
        ha='center', va='center', fontsize=10.0, fontweight='bold',
        color=crimson, zorder=4,
    )

    key_pts = [
        (1 / 3, 0.48, '1/3', navy, 'D', 'right', -0.006),
        (8 / 21, 0.48, '8/21', green, 's', 'right', -0.005),
        (2 / 5, 0.48, '2/5', amber, 'o', 'left', 0.006),
    ]
    for xv, yv, lbl, col, mk, ha_align, dx in key_pts:
        ax1.vlines(xv, 0.05, 0.62, color=col, linestyle='--', linewidth=1.2, alpha=0.75)
        ax1.plot(xv, yv, marker=mk, color=col, markersize=6.8, zorder=5)
        ax1.text(
            xv + dx, yv - 0.11, lbl, ha=ha_align, va='top', fontsize=10.5,
            fontweight='bold', color=col,
            bbox=dict(fc='white', ec='none', pad=0.6, alpha=0.85),
            zorder=6,
        )

    pk_vals = [(3 * k + 8) / (6 * k + 21) for k in range(1, 14)]
    ax1.plot(
        pk_vals, [0.59] * len(pk_vals), 'o', color=slate,
        markersize=4.3, alpha=0.88, zorder=4,
    )
    ax1.annotate(
        r'$\delta(Q_k)\to 1/2$',
        xy=(0.454, 0.56), xytext=(0.461, 0.16),
        ha='center', va='center', fontsize=8.8, color=slate, fontweight='bold',
        bbox=dict(boxstyle='square,pad=0.18', fc='white', ec='#CBD5E0', lw=0.7, alpha=0.95),
        arrowprops=dict(arrowstyle='->', color=slate, lw=1.0),
        zorder=6,
    )
    ax1.axvline(0.5, color='#163A54', linestyle='-', linewidth=1.8, zorder=3)
    ax1.text(
        0.493, 0.85, 'Accum. 1/2\n(mod H4)',
        ha='right', va='center', fontsize=10.0, fontweight='bold',
        color='#163A54',
    )

    ax1.set_xlim(0.295, 0.520)
    ax1.set_xticks([0.30, 0.35, 0.40, 0.45, 0.50])
    ax1.set_ylim(0.05, 1.04)
    ax1.set_yticks([])
    ax1.tick_params(labelsize=10.0)
    ax1.set_xlabel(r'Balance $\delta(P)$ ($P \in \mathcal{SP}$)',
                   fontsize=11.0)
    ax1.set_title(
        r'$\mathcal{SP}$ Gap $(1/3, 8/21)$',
        fontsize=12.0, fontweight='bold', color='#163A54', pad=6,
    )
    ax1.grid(True, axis='x', linestyle=':', alpha=0.45)

    # Right panel: Beta-mode step ratio 7 * a * g_{a-1}(i-1) / (b + 1)
    a_stage1 = list(range(4, 61))
    y_stage1 = [max_beta_ratio(a, max(a, 31)) for a in a_stage1]
    a_anal = list(range(61, 86))
    y_anal = [max_beta_ratio(a, a) for a in a_anal]

    ax2.plot(
        a_stage1, y_stage1, '-', color=navy, linewidth=2.2,
        label=r'Stage I ($a \leq 60$)',
    )
    ax2.plot(
        a_anal, y_anal, '-', color=green, linewidth=2.2,
        label=r'Analytic ($a \geq 61$)',
    )
    ax2.axhline(
        1.0, color=crimson, linestyle='--', linewidth=1.5,
        label='Limit 1.0',
    )
    ax2.vlines(60.5, 0.52, 1.05, color=slate, linestyle=':', linewidth=1.3)
    ax2.text(
        60.5, 1.065, r'$a=60$', ha='center', va='bottom',
        fontsize=9.8, color=slate, fontweight='bold',
    )
    ax2.set_title(
        r'Lem. 9: $7ag_{a-1}/(b+1)\leq 1$',
        fontsize=11.6, fontweight='bold', color='#163A54', pad=6,
    )
    ax2.set_xlabel(r'Order $a = |P_1|$', fontsize=11.0)
    ax2.set_ylabel('Max ratio', fontsize=11.0)
    ax2.tick_params(labelsize=10.2)
    ax2.set_xlim(2, 86)
    ax2.set_ylim(0.0, 1.22)
    ax2.grid(True, linestyle=':', alpha=0.45)
    ax2.legend(loc='lower right', bbox_to_anchor=(0.99, 0.02),
               fontsize=7.8, handlelength=1.2,
               borderpad=0.20, labelspacing=0.14, framealpha=0.96)

    for ax in (ax1, ax2):
        ax.spines['top'].set_visible(False)
        ax.spines['right'].set_visible(False)

    plt.tight_layout(pad=0.45, w_pad=0.75)
    fig.savefig(out_png, dpi=300)
    plt.close(fig)

    out_txt.write_text(
        'figure: series_parallel_gap.png\n'
        'dpi: 300\n'
        f'max_stage1_ratio: {max(y_stage1):.6f}\n'
        f'max_analytic_ratio_61_85: {max(y_anal):.6f}\n'
        'gap_endpoints: 1/3, 8/21, 2/5, 1/2\n',
        encoding='utf-8',
    )


if __name__ == '__main__':
    main()
