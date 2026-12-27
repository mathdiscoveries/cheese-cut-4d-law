#!/usr/bin/env python3
"""Figure 2: the proved window for N^4(n), exact rational data.

Panel (a): bounds divided by n^3 for n = 1..12 (points only; the best
upper bound is the least of three proved bounds). The four markers of one
grid size are drawn at separate horizontal positions inside a band centred
on the integer tick, so that equal or nearly equal values stay visible.
Panel (b): the quantity (bound - (8/3) n^3)/n^2 for n = 4..10^4.
Writes bounds_window.png and the receipt bounds_window.out.
Run: python3 make_bounds_window.py
"""
# Standard Library
import pathlib
from fractions import Fraction as Q

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt

HERE = pathlib.Path(__file__).resolve().parent
NAVY, DARK, GOLD = '#1B4F72', '#163A54', '#D49B1A'
MUTED, GREEN, INK = '#4A5568', '#1E6B45', '#1A1A1A'
WIDTH, HEIGHT, DPI = 7.10, 2.75, 300
EXACT = {1: 1, 2: 15, 3: 63}
# Horizontal positions inside the band of one grid size: lower bound or
# exact value, diagonal lines, volume bound, upper bound E.
OFFSETS = (-0.36, -0.12, 0.12, 0.36)
BAND = '#F2F4F6'


def lower(n):
    return Q(8, 3) * n**3 + n**2 - Q(26, 3) * n + 7


def upper_e(n):
    return Q(8, 3) * n**3 + 2 * n**2 + 24 * n - 22


def upper_d(n):
    return Q(8, 3) * n**3 + 6 * n**2 - 8 * n + 3


def diag(n):
    return Q(n**4 - (n - 1)**4)


def coeff(bound, n):
    return (bound(n) - Q(8, 3) * n**3) / n**2


def style(ax):
    for side in ('top', 'right'):
        ax.spines[side].set_visible(False)
    ax.tick_params(labelsize=8.0, length=3, colors=INK)


def main():
    fig, (a, b) = plt.subplots(1, 2, figsize=(WIDTH, HEIGHT), dpi=DPI,
                               gridspec_kw={'width_ratios': [1.5, 1]})
    fig.subplots_adjust(left=0.065, right=0.985, top=0.90, bottom=0.165,
                        wspace=0.24)
    ns = list(range(1, 13))
    series = [
        ('$n^4-(n-1)^4$ (diagonal lines)', diag, MUTED, 's', OFFSETS[1]),
        (r'$\frac{8}{3}n^3+6n^2-8n+3$', upper_d, GOLD, '^', OFFSETS[2]),
        (r'$\frac{8}{3}n^3+2n^2+24n-22$', upper_e, DARK, 'v', OFFSETS[3]),
    ]
    for n in ns[::2]:
        a.axvspan(n - 0.5, n + 0.5, color=BAND, lw=0, zorder=0)
    for label, f, color, marker, dx in series:
        a.plot([n + dx for n in ns], [float(f(n) / n**3) for n in ns],
               ls='none', marker=marker, ms=3.4, mfc='white', mec=color,
               mew=1.0, label=label)
    lo_ns = [n for n in ns if n >= 4]
    a.plot([n + OFFSETS[0] for n in lo_ns],
           [float(lower(n) / n**3) for n in lo_ns], ls='none',
           marker='o', ms=3.4, color=NAVY, label='lower bound $F_4(n)$')
    a.plot([n + OFFSETS[0] for n in EXACT],
           [EXACT[n] / n**3 for n in EXACT], ls='none',
           marker='D', ms=3.6, color=GREEN, label='exact, $n \\leq 3$')
    a.axhline(8 / 3, color=MUTED, lw=0.6, ls=(0, (3, 2)))
    a.set_xlim(0.5, 12.5)
    a.set_ylim(0.6, 7.4)
    a.set_yticks([1, 2, 8 / 3, 4, 5, 6, 7])
    a.set_yticklabels(['1', '2', r'$\frac{8}{3}$', '4', '5', '6', '7'])
    a.set_xticks(ns)
    a.set_xlabel('grid size $n$', fontsize=8.5, labelpad=2)
    a.set_ylabel('bound divided by $n^3$', fontsize=8.5, labelpad=2)
    a.set_title('(a) Proved bounds for small $n$', fontsize=9.0,
                color=NAVY, fontweight='bold', pad=4)
    a.legend(fontsize=7.8, frameon=False, loc='upper right',
             handletextpad=0.3, borderaxespad=0.0, labelspacing=0.35)
    style(a)

    grid = sorted(set(int(round(10**(e / 40))) for e in range(24, 161)))
    lo = [float(coeff(lower, n)) for n in grid]
    hi_e = [float(coeff(upper_e, n)) for n in grid]
    hi_d = [float(coeff(upper_d, n)) for n in grid]
    hi_g = [float(coeff(diag, n)) for n in grid]
    best = [min(x, y, z) for x, y, z in zip(hi_e, hi_d, hi_g)]
    b.fill_between(grid, lo, best, color=GOLD, alpha=0.25, lw=0)
    b.plot(grid, hi_g, color=MUTED, lw=1.0, ls=(0, (1, 1.5)))
    b.plot(grid, hi_d, color=GOLD, lw=1.2, ls=(0, (4, 2)))
    b.plot(grid, hi_e, color=DARK, lw=1.4)
    b.plot(grid, lo, color=NAVY, lw=1.4)
    b.axhline(1, color=MUTED, lw=0.5, ls=(0, (3, 2)))
    b.axhline(2, color=MUTED, lw=0.5, ls=(0, (3, 2)))
    b.set_xscale('log')
    b.set_xlim(4, 10**4)
    b.set_ylim(-1.2, 8.2)
    b.set_yticks([0, 1, 2, 4, 6, 8])
    b.set_xlabel('grid size $n$ (log scale)', fontsize=8.5, labelpad=2)
    b.set_ylabel(r'$(\mathrm{bound} - \frac{8}{3}n^3)\,/\,n^2$',
                 fontsize=8.5, labelpad=2)
    b.set_title(r'(b) Window for $(N^4(n)-\frac{8}{3}n^3)/n^2$', fontsize=9.0,
                color=NAVY, fontweight='bold', pad=4)
    b.text(700, 6.3, r'$\frac{8}{3}n^3+6n^2-8n+3$', fontsize=7.8,
           color='#8A5A00', ha='center')
    b.text(700, 2.45, r'$\frac{8}{3}n^3+2n^2+24n-22$', fontsize=7.8,
           color=DARK, ha='center')
    b.text(700, 0.22, 'lower bound $F_4(n)$', fontsize=7.8, color=NAVY,
           ha='center')
    b.text(14.5, 7.3, 'diagonal lines', fontsize=7.8, color=MUTED,
           ha='left')
    b.text(300, 1.36, 'proved window', fontsize=7.8, color='#8A5A00',
           ha='center')
    style(b)
    out = HERE / 'bounds_window.png'
    fig.savefig(out, dpi=DPI, facecolor='white')
    lines = ['bounds_window.png: %.2f in x %.2f in at %d DPI' %
             (WIDTH, HEIGHT, DPI),
             'panel (a): n, exact or F4, diagonal, D, E (all exact)']
    for n in ns:
        lo_n = EXACT.get(n, lower(n) if n >= 4 else None)
        lines.append('%2d %s %s %s %s' %
                     (n, lo_n, diag(n), upper_d(n), upper_e(n)))
    lines.append('panel (a) marker offsets inside each band (lower or'
                 ' exact, diagonal, D, E): %s' % (OFFSETS,))
    lines.append('panel (b): n, then (bound - (8/3)n^3)/n^2 for the lower'
                 ' bound, E, D and the diagonal bound')
    for n in (4, 8, 10, 100, 1000, 10000):
        lines.append('%5d %s %s %s %s' %
                     (n, coeff(lower, n), coeff(upper_e, n),
                      coeff(upper_d, n), coeff(diag, n)))
    (HERE / 'bounds_window.out').write_text('\n'.join(lines) + '\n',
                                            encoding='utf-8')
    print('\n'.join(lines[:2]))
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
