#!/usr/bin/env python3
"""Generate Figure 1: Intermediate fiber bounds and global tower cuts."""

# Standard Library
import argparse
from fractions import Fraction
import json
import math
import pathlib

# Third-Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt


def load_numbers(paper_dir):
    """Load exact values from numbers.json."""
    data = json.loads((paper_dir / 'numbers.json').read_text(encoding='utf-8'))
    return data['values']


def main():
    """Render fiber_and_tower_bounds.png and write audit receipt."""
    parser = argparse.ArgumentParser(
        description='Generate Figure 1 (fiber and tower bounds).'
    )
    parser.add_argument(
        '-o', '--output',
        default=str(
            pathlib.Path(__file__).resolve().parent
            / 'fiber_and_tower_bounds.png'
        ),
        help='Output PNG path.',
    )
    args = parser.parse_args()
    out_png = pathlib.Path(args.output)
    out_txt = out_png.with_suffix('.out')
    paper_dir = pathlib.Path(__file__).resolve().parent.parent
    vals_map = load_numbers(paper_dir)

    ds = [7, 8, 9, 10]
    s_dagger = {d: int(vals_map[f's_dag_{d}']['raw']) for d in ds}
    ratios = [Fraction(vals_map[f'ratio_s_4_{d}']['raw']) for d in ds]
    ratio_lo_tenths = math.floor(min(ratios) * 10)
    ratio_hi_tenths = math.ceil(max(ratios) * 10)
    assert Fraction(ratio_lo_tenths, 10) <= min(ratios)
    assert max(ratios) <= Fraction(ratio_hi_tenths, 10)
    ratio_lo = ratio_lo_tenths / 10.0
    ratio_hi = ratio_hi_tenths / 10.0
    log_acpp = [
        -math.log10(12) - 3 * (d + 1) * math.log10(d + 1) for d in ds
    ]
    log_star = [
        math.log10(309) - math.log10(2500 * d * (d + 2))
        - (d - 2) * math.log10(d + 1)
        for d in ds
    ]
    log_dag = [
        math.log10(309) - math.log10(2500 * s_dagger[d]) for d in ds
    ]

    navy = '#1B4F72'
    green = '#1E6B45'
    crimson = '#A62626'
    amber = '#B86B00'

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(6.0, 1.95), dpi=300)

    # Left panel: Intermediate D >= 7 fiber constant log10(eta_D)
    ax1.plot(
        ds, log_acpp, 'o--', color=crimson, linewidth=2.0, markersize=5.6,
        label=r'ACPP $\eta_D^{\mathrm{ACPP}}$',
    )
    ax1.plot(
        ds, log_star, 's-', color=navy, linewidth=2.1, markersize=5.4,
        zorder=4, label=r'Thm. 4 $\eta_D^\star$',
    )
    ax1.plot(
        ds, log_dag, '^--', color=green, linewidth=1.8, markersize=6.4,
        markerfacecolor='white', markeredgewidth=1.5, zorder=5,
        label=r'Thm. 7 $\eta_D^\dagger$',
    )
    ax1.annotate(
        r'$>3.39\times 10^{15}\times$' + '\n' + r'$>6.51\times 10^{15}\times$',
        xy=(7.06, -15.5),
        xytext=(9.85, -23.0),
        ha='center', va='center',
        fontsize=6.9, color='#163A54', fontweight='bold',
        bbox=dict(boxstyle='square,pad=0.12', fc='#EDF3F7', ec='#A6BCCB', lw=0.8),
        arrowprops=dict(arrowstyle='->', color=navy, lw=1.1),
    )
    ax1.text(
        8.55, 0.2,
        rf'$\eta^\dagger/\eta^\star \in [{ratio_lo:.1f},{ratio_hi:.1f}]\times$',
        ha='center', va='center', fontsize=9.0, color=green, style='italic',
    )
    ax1.vlines(7.0, log_acpp[0], log_star[0], color=navy,
               linestyle=':', linewidth=1.5)
    ax1.set_title(
        r'Fiber $\eta_D$ ($D \in [7,10]$)',
        fontsize=12.0, fontweight='bold', color='#163A54', pad=6,
    )
    ax1.set_xlabel('Max degree $D$', fontsize=11.2)
    ax1.set_ylabel(r'$\log_{10}(\eta_D)$', fontsize=11.2)
    ax1.set_xlim(6.8, 10.75)
    ax1.set_xticks(ds)
    ax1.tick_params(labelsize=10.5)
    ax1.set_ylim(-44, 21.0)
    ax1.grid(True, linestyle=':', alpha=0.45)
    ax1.legend(loc='upper center', bbox_to_anchor=(0.50, 1.01), ncol=3,
               fontsize=6.9, columnspacing=0.45, handletextpad=0.28,
               handlelength=1.1, borderpad=0.16, framealpha=0.96)

    # Right panel: Triple-exponential tower top-exponent p in 2^(-2^(2^p))
    labels = [
        'ACPP\nv1',
        'Prop.\n5',
        'Thm. 7\n1/700',
        'Thm. 7\n10\u207b\u2075',
    ]
    # ACPP v1 eq. (1.5): eps = 3^{-3^{16 * 10^18}} = 2^{-2^{2^p}} => p = log2(16e18 * log2(3)) ~ 64.46
    # (ACPP v2 Sec. 1.2 gives no explicit numeric epsilon.)
    acpp_p = math.log2(16 * (10 ** 18) * math.log2(3))
    vals = [acpp_p, 79.0, 66.0, 65.0]
    colors = [crimson, navy, amber, green]
    bars = ax2.bar(labels, vals, color=colors, width=0.56, edgecolor='#1A1A1A', lw=0.8)
    for bar, val, tag in zip(
        bars, vals,
        ['64.5', '79', '66', '65'],
    ):
        ax2.text(
            bar.get_x() + bar.get_width() / 2, val + 2.5, tag,
            ha='center', va='bottom', fontsize=10.8, fontweight='bold',
            color='#163A54',
        )
    ax2.set_title(
        r'Tower $p$: $\eta > 2^{-2^{2^p}}$',
        fontsize=12.0, fontweight='bold', color='#163A54', pad=6,
    )
    ax2.set_ylabel('Tower $p$ (lower better)', fontsize=9.6)
    ax2.tick_params(labelsize=10.0)
    ax2.set_ylim(0, 188)
    ax2.grid(True, axis='y', linestyle=':', alpha=0.45)
    ax2.text(
        0.50, 0.97,
        'Triple-exp. certs.\n'
        r'($2^{-2^{80}}$ refuted; v2 none)',
        transform=ax2.transAxes, ha='center', va='top', fontsize=10.0,
        color='#4A5568',
        bbox=dict(boxstyle='square,pad=0.25', fc='#FDF6E7', ec='#D49B1A', lw=0.8),
    )

    for ax in (ax1, ax2):
        ax.spines['top'].set_visible(False)
        ax.spines['right'].set_visible(False)

    plt.tight_layout(pad=0.45, w_pad=0.75)
    fig.savefig(out_png, dpi=300)
    plt.close(fig)

    out_txt.write_text(
        'figure: fiber_and_tower_bounds.png\n'
        'dpi: 300\n'
        f'd7_log10_acpp: {log_acpp[0]:.6f}\n'
        f'd7_log10_star: {log_star[0]:.6f}\n'
        f'd7_log10_dagger: {log_dag[0]:.6f}\n'
        f'ratio_range_d7_to_d10: {float(min(ratios)):.5f}x to {float(max(ratios)):.5f}x '
        f'(outward-rounded enclosure [{ratio_lo:.1f}, {ratio_hi:.1f}]x)\n'
        f'tower_exponents_p: acpp_v1_eq15={acpp_p:.2f}, '
        'prop5=79, thm7_1_700=66, thm7_1e-5_cert=65\n',
        encoding='utf-8',
    )


if __name__ == '__main__':
    main()
