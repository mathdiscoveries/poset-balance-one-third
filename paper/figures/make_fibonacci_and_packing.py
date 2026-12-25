#!/usr/bin/env python3
"""Generate Figure 3: Fibonacci posets and contested-upset packing."""

# Standard Library
import argparse
import math
import pathlib

# Third-Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt


def fib_seq(limit):
    """Return Fibonacci numbers F_0 .. F_limit."""
    fibs = [0, 1]
    while len(fibs) <= limit:
        fibs.append(fibs[-1] + fibs[-2])
    return fibs


def main():
    """Render fibonacci_and_packing.png and write audit receipt."""
    parser = argparse.ArgumentParser(
        description='Generate Figure 3 (Fibonacci and packing).'
    )
    parser.add_argument(
        '-o', '--output',
        default=str(
            pathlib.Path(__file__).resolve().parent
            / 'fibonacci_and_packing.png'
        ),
        help='Output PNG path.',
    )
    args = parser.parse_args()
    out_png = pathlib.Path(args.output)
    out_txt = out_png.with_suffix('.out')

    fibs = fib_seq(20)
    ns = list(range(3, 17))
    bdry = [fibs[n - 1] / fibs[n + 1] for n in ns]
    center = [
        fibs[(n - 2) // 2 + 1] * fibs[n - 1 - (n - 2) // 2] / fibs[n + 1]
        for n in ns
    ]
    phi_inv_sq = (3 - math.sqrt(5)) / 2
    c_bft = (5 - math.sqrt(5)) / 10

    navy = '#1B4F72'
    green = '#1E6B45'
    crimson = '#A62626'
    amber = '#B86B00'

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(6.0, 1.95), dpi=300)

    # Left panel: Fibonacci poset F_n boundary vs center pair balance
    ax1.plot(
        ns, bdry, 'o-', color=navy, linewidth=2.1, markersize=5.0,
        label=r'Bdry $\delta(F_n)$',
    )
    ax1.plot(
        ns, center, 's--', color=amber, linewidth=1.9, markersize=4.6,
        label='Center pair',
    )
    ax1.axhline(
        phi_inv_sq, color=navy, linestyle=':', linewidth=1.3,
        label=r'$\varphi^{-2}$',
    )
    ax1.axhline(
        1 / 3, color=green, linestyle='-.', linewidth=1.3,
        label='1/3',
    )
    ax1.axhline(
        c_bft, color=crimson, linestyle=':', linewidth=1.3,
        label=r'$C_{\mathrm{BFT}}$',
    )
    ax1.set_title(
        r'Thm. 15: $F_n$ ($3 \leq n \leq 16$)',
        fontsize=11.8, fontweight='bold', color='#163A54', pad=6,
    )
    ax1.set_xlabel('Order $n$', fontsize=11.0)
    ax1.set_ylabel('Balance', fontsize=11.0)
    ax1.set_xticks(ns[::3])
    ax1.tick_params(labelsize=10.2)
    ax1.set_ylim(-0.02, 0.44)
    ax1.grid(True, linestyle=':', alpha=0.45)
    ax1.legend(
        loc='lower center', fontsize=9.2, ncol=2,
        columnspacing=0.7, handlelength=1.2, labelspacing=0.20,
        borderpad=0.25, framealpha=0.96,
    )

    # Right panel: Contested-upset packing threshold vs k = |C_min(P)|
    ks = list(range(1, 8))
    hamming_lim = [(2 ** (k + 1)) // (k + 2) for k in ks]
    sufficient = [h + 1 for h in hamming_lim]

    ax2.step(
        ks, sufficient, where='mid', color=navy, linewidth=2.2,
        label=r'$\lfloor 2^{k+1}/(k+2)\rfloor+1$',
    )
    ax2.fill_between(
        ks, sufficient, [35] * len(ks), step='mid',
        color='#EAF5EF', alpha=0.85,
        label=r'$\delta(P)\geq 1/3$',
    )
    ax2.plot(
        [3], [4], '*', color=crimson, markersize=12.0, zorder=6,
        label=r'$P_{\mathrm{pack}}$',
    )
    ax2.annotate(
        r'$P_{\mathrm{pack}}$' + '\n' + r'$k=3$' + '\n' + r'$|\min|=4$',
        xy=(3.15, 4.0), xytext=(6.58, 7.8),
        ha='center', va='center',
        fontsize=6.8, fontweight='bold', color=crimson,
        bbox=dict(boxstyle='square,pad=0.18', fc='#FCEAEA', ec=crimson, lw=0.8),
        arrowprops=dict(arrowstyle='->', color=crimson, lw=1.15),
    )
    ax2.set_title(
        r'Thm. 12: Packing Bound',
        fontsize=11.8, fontweight='bold', color='#163A54', pad=6,
    )
    ax2.set_xlabel(r'Contested $k = |C_{\min}|$',
                   fontsize=11.0)
    ax2.set_ylabel(r'Min $|\min(P)|$', fontsize=11.0)
    ax2.set_xlim(0.7, 7.45)
    ax2.set_xticks(ks)
    ax2.tick_params(labelsize=10.2)
    ax2.set_ylim(0.0, 33)
    ax2.grid(True, linestyle=':', alpha=0.45)
    ax2.legend(loc='upper left', fontsize=9.4, handlelength=1.2,
               borderpad=0.25, labelspacing=0.20, framealpha=0.95)

    for ax in (ax1, ax2):
        ax.spines['top'].set_visible(False)
        ax.spines['right'].set_visible(False)

    plt.tight_layout(pad=0.45, w_pad=0.75)
    fig.savefig(out_png, dpi=300, bbox_inches='tight', pad_inches=0.08)
    plt.close(fig)

    out_txt.write_text(
        'figure: fibonacci_and_packing.png\n'
        'dpi: 300\n'
        f'f14_boundary: {fibs[13]}/{fibs[15]}\n'
        f'f14_center: {fibs[7]*fibs[7]}/{fibs[15]}\n'
        f'packing_sufficient_k1_to_7: {sufficient}\n',
        encoding='utf-8',
    )


if __name__ == '__main__':
    main()
