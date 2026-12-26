"""Generate publication-grade figures for ModularFlatPacking."""

# Standard Library
from pathlib import Path

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyArrowPatch, FancyBboxPatch
import numpy as np

NAVY = '#1B365D'
TEAL = '#0D7377'
AMBER = '#C96F17'
CRIMSON = '#B91C1C'
SLATE = '#475569'
LIGHT_BG = '#F8FAFC'
TINT_NAVY = '#EEF3F9'
TINT_TEAL = '#ECFAFA'
TINT_AMBER = '#FEF7EC'
GRID = '#E2E8F0'


def _configure_style() -> None:
    plt.rcParams.update({
        'font.family': 'sans-serif',
        'font.sans-serif': ['DejaVu Sans', 'Helvetica', 'Arial'],
        'axes.edgecolor': SLATE,
        'axes.linewidth': 0.9,
        'axes.labelcolor': '#1E293B',
        'xtick.color': '#334155',
        'ytick.color': '#334155',
        'text.color': '#0F172A',
        'figure.facecolor': 'white',
        'axes.facecolor': 'white',
    })


def make_hero_banner(out_path: Path) -> None:
    """Wide 3.6:1 graphical-abstract banner of the one-pass modular-flat pipeline."""
    fig, ax = plt.subplots(figsize=(12.6, 3.5))
    fig.subplots_adjust(left=0.01, right=0.99, top=0.98, bottom=0.02)
    ax.set_xlim(0, 12.6)
    ax.set_ylim(0, 3.5)
    ax.axis('off')

    cards = [
        (
            0.22, 3.65, NAVY, TINT_NAVY,
            '1. One-Pass Adapted Pricing',
            [
                r'Stream blocks $B_1,\dots,B_n$ ($1 \leq \rho(B_i) \leq k$)',
                r'Staircase price $c(B) = \int_0^\infty D(B, F_t)\,dt$',
                r'Admit when $w_e > \alpha c_e$; gain $g_e = w_e - c_e$',
                r'Adapted basis: $u_j = a(b_j) + g_e$ ($\sum a(b_j)=c_e$)',
            ],
            r'Local modularity $\Leftrightarrow$ adapted-basis pricing',
        ),
        (
            4.48, 3.65, TEAL, TINT_TEAL,
            '2. Exchange-Chain Pruning',
            [
                r'Maintain $\leq r$ chains with independent tips',
                r'Replace min-label tip in fundamental circuit $C$',
                r'Retain whole records cited in chain $L$-tails',
                r'Live set: $\leq rL$ records ($\leq rL+1$ peak)',
            ],
            r'Sharp mass loss: $W_{\mathrm{del}} \leq \alpha^{-L} W$',
        ),
        (
            8.74, 3.65, AMBER, TINT_AMBER,
            '3. Label-Guarded Reverse Scan',
            [
                r'Scan $R_{\mathrm{live}}$ backwards without matroid kernels',
                r'Guard $Q_j = \{x \in U : \ell \geq u_j\}$ (earlier labels)',
                r'Accept $B_e$ when $b_j \notin \mathrm{cl}(A \cup Q_j \cup b_{<j})$',
                r'Output packing $T$ satisfies $w(T) \geq \sum_{r \in R} g_r$',
            ],
            r'Sharp factor $k$ ($\alpha=1$); $k+\varepsilon$ in $rL$ records',
        ),
    ]

    for x0, w, accent, tint, title, lines, footer in cards:
        box = FancyBboxPatch(
            (x0, 0.22), w, 3.06,
            boxstyle='round,pad=0.06,rounding_size=0.14',
            facecolor=tint, edgecolor=accent, linewidth=1.5, zorder=2
        )
        ax.add_patch(box)

        hdr = FancyBboxPatch(
            (x0, 2.74), w, 0.54,
            boxstyle='round,pad=0.06,rounding_size=0.12',
            facecolor=accent, edgecolor=accent, linewidth=1.0, zorder=3
        )
        ax.add_patch(hdr)
        ax.text(
            x0 + w / 2, 3.01, title,
            ha='center', va='center', fontsize=10.5, fontweight='bold',
            color='white', zorder=4
        )

        y_positions = [2.36, 1.90, 1.44, 0.98]
        for y, txt in zip(y_positions, lines):
            ax.text(
                x0 + 0.16, y, txt,
                ha='left', va='center', fontsize=8.8, color='#0F172A', zorder=4
            )

        pill = FancyBboxPatch(
            (x0 + 0.14, 0.34), w - 0.28, 0.38,
            boxstyle='round,pad=0.03,rounding_size=0.08',
            facecolor='white', edgecolor=accent, linewidth=0.9, zorder=3
        )
        ax.add_patch(pill)
        ax.text(
            x0 + w / 2, 0.53, footer,
            ha='center', va='center', fontsize=8.4, fontweight='bold',
            color=accent, zorder=4
        )

    for x_start, x_end in [(3.94, 4.41), (8.20, 8.67)]:
        arr = FancyArrowPatch(
            (x_start, 1.75), (x_end, 1.75),
            arrowstyle='Simple,tail_width=4,head_width=11,head_length=9',
            facecolor=SLATE, edgecolor=SLATE, zorder=5
        )
        ax.add_patch(arr)

    fig.savefig(out_path, dpi=300)
    plt.close(fig)


def make_guard_and_pruning(out_path: Path) -> None:
    """Two-panel body figure: label-guarded reverse scan and unclipped pruning tradeoff."""
    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(11.4, 4.45), gridspec_kw={'width_ratios': [1.08, 1.0]}
    )
    fig.subplots_adjust(left=0.065, right=0.975, top=0.86, bottom=0.15, wspace=0.28)

    # Panel (a): GJS Lemma 1 instance (eps = 0.1) showing why M_2 guard rescues weight
    items = ['a\n(w=1.0)', 'b\n(w=1.1)', 'c\n(w=0.2)', 'd\n(w=0.3)']
    w1 = [1.0, 1.1, 0.1, 0.1]
    w2 = [1.0, 0.1, 0.2, 0.3]
    x = np.arange(len(items))
    width = 0.34

    bars1 = ax1.bar(
        x - width / 2, w1, width, label=r'Matroid $M_1$ label $w_1$',
        color=NAVY, edgecolor='white', linewidth=0.7, zorder=3
    )
    bars2 = ax1.bar(
        x + width / 2, w2, width, label=r'Matroid $M_2$ label $w_2$',
        color=TEAL, edgecolor='white', linewidth=0.7, zorder=3
    )
    ax1.grid(axis='y', color=GRID, linestyle='--', linewidth=0.7, zorder=0)
    ax1.set_xticks(x)
    ax1.set_xticklabels(items, fontsize=8.8)
    ax1.set_ylabel(r'Assigned label height (with $\varepsilon = 0.1$)', fontsize=9.2)
    ax1.set_ylim(0, 1.65)
    ax1.set_title('(a) Label-guarded reverse scan on GJS Lemma 1', fontsize=10.2,
                  fontweight='bold', color=NAVY, pad=9)

    for b in bars1:
        h = b.get_height()
        ax1.text(b.get_x() + b.get_width() / 2, h + 0.025, f'{h:.1f}',
                 ha='center', va='bottom', fontsize=7.8, color=NAVY, fontweight='bold')
    for b in bars2:
        h = b.get_height()
        ax1.text(b.get_x() + b.get_width() / 2, h + 0.025, f'{h:.1f}',
                 ha='center', va='bottom', fontsize=7.8, color=TEAL, fontweight='bold')

    ax1.annotate(
        r'$M_2$-guard: $a \in Q^{(2)}(c)$' '\n' r'$\{d,a\}$ spans $c$ in $M_2$',
        xy=(2 + width / 2, 0.31),
        xytext=(1.42, 0.88),
        fontsize=7.9,
        color=CRIMSON,
        fontweight='bold',
        ha='left',
        bbox=dict(boxstyle='round,pad=0.28', fc='#FEF2F2', ec=CRIMSON, lw=0.8),
        arrowprops=dict(arrowstyle='->', color=CRIMSON, lw=1.2,
                        connectionstyle='arc3,rad=-0.16'),
        zorder=5,
    )

    ax1.text(
        0.98, 0.96,
        'Naive reverse greedy: {d, c}  (weight 0.5)\n'
        'Label-guarded scan:  {d, a}  (weight 1.3 = g(S))',
        transform=ax1.transAxes,
        ha='right', va='top',
        fontsize=7.7,
        bbox=dict(boxstyle='round,pad=0.35', fc=LIGHT_BG, ec=SLATE, lw=0.8),
        zorder=5,
    )
    ax1.legend(loc='upper left', fontsize=7.9, frameon=True, facecolor='white',
               edgecolor=GRID)
    ax1.spines['top'].set_visible(False)
    ax1.spines['right'].set_visible(False)

    # Panel (b): Exchange-chain pruning ratio alpha*k/(1 - alpha^{-L}) vs L (unclipped!)
    Ls = np.arange(1, 16)
    configs = [
        (2, 1.25, NAVY, 'o', r'$k=2,\ \alpha=5/4$ (asymptote $2.50$)'),
        (3, 1.25, TEAL, 's', r'$k=3,\ \alpha=5/4$ (asymptote $3.75$)'),
        (4, 1.25, AMBER, '^', r'$k=4,\ \alpha=5/4$ (asymptote $5.00$)'),
    ]
    for k_val, alpha, col, mk, lbl in configs:
        q = alpha ** (-Ls)
        ratios = (alpha * k_val) / (1.0 - q)
        ax2.plot(Ls, ratios, marker=mk, markersize=4.3, linewidth=1.8,
                 color=col, label=lbl, zorder=4)
        ax2.axhline(alpha * k_val, color=col, linestyle=':', linewidth=1.0,
                    alpha=0.75, zorder=2)

    # Point cleanly to the k=4 curve at L=5 from the open middle-right whitespace (no curve crossings)
    q_mark = 1.25 ** (-5)
    r_mark = (1.25 * 4) / (1.0 - q_mark)
    ax2.annotate(
        r'$q = \alpha^{-L}$ decays geometrically'
        '\n'
        r'($\leq rL$ live records, $\leq rL+1$ peak)',
        xy=(5, r_mark + 0.35),
        xytext=(6.6, 13.8),
        fontsize=7.9,
        color=NAVY,
        bbox=dict(boxstyle='round,pad=0.32', fc=LIGHT_BG, ec=NAVY, lw=0.8),
        arrowprops=dict(arrowstyle='->', color=NAVY, lw=1.15,
                        connectionstyle='arc3,rad=-0.16'),
        zorder=5,
    )

    ax2.grid(color=GRID, linestyle='--', linewidth=0.7, zorder=0)
    ax2.set_xlabel(r'Chain tail length $L$ (stores $\leq rL$ records)', fontsize=9.2)
    ax2.set_ylabel(r'Guaranteed ratio $\alpha k / (1 - \alpha^{-L})$', fontsize=9.2)
    ax2.set_xlim(0.6, 15.4)
    ax2.set_ylim(1.0, 27.0)
    ax2.set_xticks([1, 3, 5, 7, 9, 11, 13, 15])
    ax2.set_yticks([5, 10, 15, 20, 25])
    ax2.set_title(r'(b) Bounded-memory ratio convergence to $\alpha k$', fontsize=10.2,
                  fontweight='bold', color=NAVY, pad=9)
    ax2.legend(loc='upper right', fontsize=7.6, frameon=True, facecolor='white',
               edgecolor=GRID)
    ax2.spines['top'].set_visible(False)
    ax2.spines['right'].set_visible(False)

    fig.savefig(out_path, dpi=300)
    plt.close(fig)


def make_submodular_and_sharpness(out_path: Path) -> None:
    """Two-panel figure: submodular approximation factors vs k and rank-1 mass loss sharpness."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.15))
    fig.subplots_adjust(left=0.065, right=0.975, top=0.86, bottom=0.16, wspace=0.28)

    ks = np.arange(1, 9)
    linear_opt = ks.astype(float)
    mono_opt = ks + 1 + 2 * np.sqrt(ks)
    gen_opt = ks + 2 + 2 * np.sqrt(ks + 1)
    ck_4k = 4.0 * ks

    ax1.plot(ks, ck_4k, linestyle='--', marker='d', markersize=4.5,
             color=SLATE, linewidth=1.4, label=r'Chakrabarti–Kale $4k$ (monotone)')
    ax1.plot(ks, gen_opt, marker='^', markersize=5.2,
             color=AMBER, linewidth=2.0,
             label=r'General submodular $k + 2 + 2\sqrt{k+1}$')
    ax1.plot(ks, mono_opt, marker='s', markersize=5.0,
             color=TEAL, linewidth=2.0,
             label=r'Monotone submodular $k + 1 + 2\sqrt{k}$')
    ax1.plot(ks, linear_opt, marker='o', markersize=5.0,
             color=NAVY, linewidth=2.0,
             label=r'Linear modular-flat packing $k$ (sharp)')

    ax1.grid(color=GRID, linestyle='--', linewidth=0.7)
    ax1.set_xlabel(r'Maximum block rank $k$', fontsize=9.2)
    ax1.set_ylabel('Unpruned approximation ratio (factor $C = 1$)', fontsize=9.2)
    ax1.set_xticks(ks)
    ax1.set_ylim(0, 34)
    ax1.set_title('(a) Optimized unpruned guarantees',
                  fontsize=10.2, fontweight='bold', color=NAVY, pad=9)
    ax1.legend(loc='upper left', fontsize=7.8, frameon=True, facecolor='white',
               edgecolor=GRID)
    ax1.spines['top'].set_visible(False)
    ax1.spines['right'].set_visible(False)

    # Panel (b): Rank-1 geometric mass-loss sharpness for alpha=2, L=1..6
    Ls = np.arange(1, 7)
    q_exact = 2.0 ** (-Ls)
    beta_tight = 2.0001
    beta_wide = 2.3
    loss_tight = beta_tight ** (-Ls)
    loss_wide = beta_wide ** (-Ls)

    ax2.semilogy(Ls, q_exact, color=NAVY, linewidth=2.1, marker='o', markersize=5.5,
                 label=r'Supremum bound $q = \alpha^{-L}$ ($\alpha = 2$)')
    ax2.semilogy(Ls, loss_tight, color=CRIMSON, linewidth=1.6, linestyle='--',
                 marker='x', markersize=6.5,
                 label=r'Fixed $\beta = 2.0001$: $\beta^{-L}$ (near $q$ at small $L$)')
    ax2.semilogy(Ls, loss_wide, color=TEAL, linewidth=1.6, linestyle='-.',
                 marker='s', markersize=4.5,
                 label=r'Fixed $\beta = 2.3$: $\beta^{-L}$ ($(\alpha/\beta)^L \to 0$)')

    ax2.grid(which='both', color=GRID, linestyle='--', linewidth=0.6)
    ax2.set_xlabel(r'Chain tail length $L$', fontsize=9.2)
    ax2.set_ylabel(r'Discarded mass fraction $W_{\mathrm{del}} / W$', fontsize=9.2)
    ax2.set_xticks(Ls)
    ax2.set_title(r'(b) Strict approach of $\beta^{-L}$ to $q = \alpha^{-L}$ ($\beta \downarrow \alpha$)',
                  fontsize=10.2, fontweight='bold', color=NAVY, pad=9)
    ax2.legend(loc='lower left', fontsize=7.6, frameon=True, facecolor='white',
               edgecolor=GRID)
    ax2.spines['top'].set_visible(False)
    ax2.spines['right'].set_visible(False)

    # Inset: relative gap (q - beta^{-L}) / q = 1 - (alpha/beta)^L > 0.
    ins = ax2.inset_axes([0.63, 0.60, 0.35, 0.31])
    gap_tight = 1.0 - (2.0 / beta_tight) ** Ls
    gap_wide = 1.0 - (2.0 / beta_wide) ** Ls
    ins.semilogy(Ls, gap_wide, color=TEAL, linewidth=1.3, linestyle='-.',
                 marker='s', markersize=3.2)
    ins.semilogy(Ls, gap_tight, color=CRIMSON, linewidth=1.3, linestyle='--',
                 marker='x', markersize=4.2)
    ins.set_title(r'Relative gap $1 - (\alpha/\beta)^L$', fontsize=7.4,
                  color=NAVY, pad=3)
    ins.set_xticks(Ls)
    ins.tick_params(labelsize=6.6, length=2.5, pad=1.5)
    ins.grid(which='major', color=GRID, linestyle='--', linewidth=0.5)
    ins.set_facecolor('white')

    fig.savefig(out_path, dpi=300)
    plt.close(fig)


def main() -> None:
    fig_dir = Path(__file__).resolve().parent
    _configure_style()
    make_hero_banner(fig_dir / 'hero_graphic.png')
    make_guard_and_pruning(fig_dir / 'guard_and_pruning.png')
    make_submodular_and_sharpness(fig_dir / 'submodular_sharpness.png')
    print('Figures generated in', fig_dir)


if __name__ == '__main__':
    main()
