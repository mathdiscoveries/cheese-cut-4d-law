#!/usr/bin/env python3
"""Page-1 hero graphic, drawn at 1:1 print scale (6.50in x 1.74in, 300 DPI).

Three panels: the question, the two-sided bound, and the window that the
bound leaves for (N^4(n) - (8/3)n^3)/n^2. The vertical axis of the third
panel reaches 7.2, so the upper curve is shown from its first point, 53/8
at n = 4. Every label is at least 8 pt at print size. The middle panel
draws the two-sided bound from the one expression SANDWICH. Writes
hero_graphic.png and the receipt hero_graphic.out.
Run: python3 make_hero_graphic.py
"""
# Standard Library
import pathlib
import re
from fractions import Fraction as Q

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, Rectangle

HERE = pathlib.Path(__file__).resolve().parent
NAVY, DARK, GOLD = '#1B4F72', '#163A54', '#D49B1A'
MUTED, TINT, AMBER = '#4A5568', '#EDF3F7', '#FDF6E7'
WIDTH, HEIGHT, DPI = 6.50, 1.74, 300
# The two-sided bound of Theorem 1 as one expression, so that the claims
# ledger reads each of its two comparisons with both sides.  The middle
# panel draws it on three lines, split at the relation signs.
SANDWICH = (r'\frac{8}{3}n^3 + n^2 - \frac{26}{3}n + 7 \leq N^4(n) \leq '
            r'\frac{8}{3}n^3 + 2n^2 + 24n - 22')


def lower(n):
    return Q(8, 3) * n**3 + n**2 - Q(26, 3) * n + 7


def upper(n):
    return Q(8, 3) * n**3 + 2 * n**2 + 24 * n - 22


def coeff(bound, n):
    """(bound(n) - (8/3) n^3) / n^2, the visible second-order coefficient."""
    return (bound(n) - Q(8, 3) * n**3) / n**2


def panel(fig, x, w, face, edge):
    ax = fig.add_axes([x, 0.04, w, 0.92])
    ax.set_xlim(0, 1)
    ax.set_ylim(0, 1)
    ax.axis('off')
    ax.add_patch(FancyBboxPatch((0.01, 0.02), 0.98, 0.96,
                                boxstyle='round,pad=0,rounding_size=0.03',
                                fc=face, ec=edge, lw=0.9))
    return ax


def draw_question(fig):
    ax = panel(fig, 0.005, 0.292, TINT, NAVY)
    ax.text(0.5, 0.875, 'The question', ha='center', va='center',
            fontsize=8.6, fontweight='bold', color=NAVY)
    side = 0.128
    g = fig.add_axes([0.022, 0.235, side, side * WIDTH / HEIGHT])
    k = 5
    g.set_xlim(0, k)
    g.set_ylim(0, k)
    g.set_aspect('equal')
    g.axis('off')
    slope, icpt = Q(-13, 20), Q(87, 20)
    for i in range(k):
        for j in range(k):
            corners = [slope * (i + a) + icpt - (j + b)
                       for a in (0, 1) for b in (0, 1)]
            cut = min(corners) < 0 < max(corners)
            g.add_patch(Rectangle((i, j), 1, 1, fc=GOLD if cut else 'white',
                                  ec=MUTED, lw=0.5, alpha=0.9))
    g.plot([0, k], [float(icpt), float(slope * k + icpt)], color=DARK,
           lw=1.3, clip_on=True)
    rows = ['How many', 'unit cells of', '$[0,n]^4$ can', 'one hyperplane',
            'meet?']
    for r, row in enumerate(rows):
        ax.text(0.755, 0.715 - 0.125 * r, row, ha='center', va='center',
                fontsize=8.0, color='#1A1A1A')
    ax.text(0.277, 0.125, '(2D sketch)', ha='center', va='center',
            fontsize=8.0, color=MUTED)


def draw_bound(fig):
    ax = panel(fig, 0.304, 0.372, AMBER, GOLD)
    ax.text(0.5, 0.875, 'Two-sided bound, every $n \\geq 4$', ha='center',
            va='center', fontsize=8.6, fontweight='bold', color=DARK)
    low, sign_low, mid, sign_high, high = re.split(r' (\\[lg]eq) ', SANDWICH)
    ax.text(0.5, 0.665, '$%s$' % low, ha='center', va='center',
            fontsize=10.5, color='#1A1A1A')
    ax.text(0.5, 0.475, '$%s\\; %s\\; %s$' % (sign_low, mid, sign_high),
            ha='center', va='center', fontsize=10.5, color=NAVY)
    ax.text(0.5, 0.285, '$%s$' % high, ha='center', va='center',
            fontsize=10.5, color='#1A1A1A')
    ax.text(0.5, 0.095, 'upper bound holds for every $n \\geq 1$',
            ha='center', va='center', fontsize=8.0, color=MUTED)


def draw_coefficient(fig):
    ax = panel(fig, 0.683, 0.312, TINT, NAVY)
    ax.text(0.5, 0.875, r'$(N^4(n) - \frac{8}{3}n^3)\,/\,n^2$', ha='center',
            va='center', fontsize=8.8, color=NAVY)
    p = fig.add_axes([0.735, 0.275, 0.238, 0.455])
    ns = sorted(set(int(round(10**(e / 40))) for e in range(24, 161)))
    lo = [float(coeff(lower, n)) for n in ns]
    hi = [float(coeff(upper, n)) for n in ns]
    p.fill_between(ns, lo, hi, color=GOLD, alpha=0.28, lw=0)
    p.plot(ns, hi, color=DARK, lw=1.3)
    p.plot(ns, lo, color=NAVY, lw=1.3)
    p.set_xscale('log')
    p.set_xlim(4, 10**4)
    p.set_ylim(-1.2, 7.2)
    p.set_yticks([0, 1, 2, 4, 6])
    p.set_xticks([10, 100, 1000])
    p.set_xticklabels(['10', r'$10^2$', r'$10^3$'])
    p.tick_params(labelsize=8.0, length=2.5, pad=1.5, colors='#1A1A1A')
    p.minorticks_off()
    for side in ('top', 'right'):
        p.spines[side].set_visible(False)
    p.axhline(1, color=MUTED, lw=0.5, ls=(0, (3, 2)))
    p.axhline(2, color=MUTED, lw=0.5, ls=(0, (3, 2)))
    p.text(110, 3.3, 'upper bound', fontsize=8.0, color=DARK, ha='left')
    p.text(110, -0.55, 'lower bound', fontsize=8.0, color=NAVY, ha='left')
    p.set_facecolor('white')
    ax.text(0.585, 0.085, 'grid size $n$ (log scale)',
            ha='center', va='center', fontsize=8.0, color='#1A1A1A')
    return ns, lo, hi


def main():
    fig = plt.figure(figsize=(WIDTH, HEIGHT), dpi=DPI)
    draw_question(fig)
    draw_bound(fig)
    draw_coefficient(fig)
    out = HERE / 'hero_graphic.png'
    fig.savefig(out, dpi=DPI, facecolor='white')
    lines = [
        'hero_graphic.png: %.2f in x %.2f in at %d DPI, aspect %.3f' %
        (WIDTH, HEIGHT, DPI, WIDTH / HEIGHT),
        'smallest font size used: 8.0 pt at 1:1 print scale',
        'coefficient curves, exact: (bound - (8/3)n^3)/n^2',
    ]
    for n in (4, 10, 100, 1000, 10000):
        lines.append('n = %5d: lower %s, upper %s' %
                     (n, coeff(lower, n), coeff(upper, n)))
    (HERE / 'hero_graphic.out').write_text('\n'.join(lines) + '\n',
                                           encoding='utf-8')
    print('\n'.join(lines))
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
