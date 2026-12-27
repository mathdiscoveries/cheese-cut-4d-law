#!/usr/bin/env python3
"""Discovery and proof architecture schematic (Section 1, Draft 3).

Columns: (i) what was found, (ii) how it was found, (iii) how each part
was proved. Rows proved in the Lean kernel carry a filled navy tag, and
the open conjecture row carries a flat borderless tag. All 11 proved
claims (including Corollary 11) are formalized in pure-kernel Lean 4.
Drawn at 7.10in x 3.72in, 300 DPI.
Writes discovery_architecture.png and discovery_architecture.out.
Run: python3 make_discovery_architecture.py
"""
# Standard Library
import pathlib

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, Rectangle

HERE = pathlib.Path(__file__).resolve().parent
NAVY, DARK, GOLD = '#1B4F72', '#163A54', '#D49B1A'
MUTED, TINT, PANEL, INK = '#4A5568', '#EDF3F7', '#F2F4F6', '#1A1A1A'
WIDTH, HEIGHT, DPI = 7.10, 3.72, 300
V = 3.72 / HEIGHT
COLS = [(0.008, 0.312), (0.328, 0.366), (0.702, 0.290)]
HEADS = ['(i) What was found', '(ii) How it was found',
         '(iii) How it was proved']
LEAN, OPEN = 'lean', 'open'
ROWS = [
    (LEAN,
     ['Lower bound, every $n \\geq 4$:',
      '$N^4(n) \\geq F_4(n) = (8n^3+3n^2-26n+21)/3$'],
     ['Explicit hyperplane $(n-1)(x_1+x_2+x_3)+n\\,x_4$',
      '$= 2n(n-1)+\\frac{1}{2}$: four full diagonal layers',
      'of cells plus two partial layers'],
     ['lemmaA_hyperplane_count', 'lower_bound_F4_all_n']),
    (LEAN,
     ['Upper bound, every $n \\geq 1$:',
      '$N^4(n) \\leq \\frac{8}{3}n^3 + 2n^2 + 24n - 22$'],
     ['After coordinate reflections, at most one cell',
      'of each diagonal line is met; missed lines are',
      'bounded below by volumes; three cases'],
     ['maxCutCount4_le_theoremE', 'zo02_4D_sandwich']),
    (LEAN,
     ['Exact values: $N^4(1)=1$, $N^4(2)=15$,',
      '$N^4(3)=63$, one more than $F_4(3)=62$'],
     ['Diagonal-line bound $n^4-(n-1)^4$ and explicit',
      'cuts; at $n=3$ at least two lines are missed'],
     ['maxCutCount4_1, maxCutCount4_2,', 'maxCutCount4_3']),
    (LEAN,
     ['Density bound, $v_1,\\ldots,v_4 > 0$, real $y$:',
      '$f_v = u_{v_1} * (u_{v_2} * (u_{v_3} * u_{v_4}))$ satisfies',
      '$f_v(y) \\leq \\frac{8}{3}\\,/\\,(v_1+v_2+v_3+v_4)$'],
     ['Convolution keeps symmetric unimodal',
      'densities; equalizing two weights never',
      'lowers the central density'],
     ['theoremV_bound_4']),
    (LEAN,
     ['Corollary 11, every $n \\geq 4$, for',
      '$R(n) = (N^4(n)-\\frac{8}{3}n^3)/n^2$:',
      '$1-\\frac{26}{3n}+\\frac{7}{n^2} \\leq R(n) \\leq'
      ' 2+\\frac{24}{n}-\\frac{22}{n^2}$'],
     ['Subtract $\\frac{8}{3}n^3$ in Theorem 1, divide by $n^2$,',
      'take $O(n^2)$ and $\\liminf/\\limsup$ in $[1,2]$.',
      'Does not establish convergence of $R(n)$.'],
     ['secondOrderRatio_bounds', 'asymptotic_window']),
    (OPEN,
     ['Conjecture 12: $N^4(n) = F_4(n)$',
      'for every $n \\geq 4$'],
     ['Evidence only: best count over integer',
      'normals with entries up to 10 equals',
      '$F_4(n)$ for $n = 4,\\ldots,7$'],
     ['not proved; only $F_4(n) \\leq N^4(n)$ is proved']),
]


TAGS = {LEAN: ('Lean Kernel', 0.116), OPEN: ('Unsettled', 0.098)}


def tag(ax, x, y, kind):
    """Tier tag: navy for Lean kernel, flat borderless for open."""
    label, w = TAGS[kind]
    h = 0.033 * V
    if kind == OPEN:
        ax.add_patch(Rectangle((x, y - h / 2), w, h, fc=PANEL, ec='none'))
        color = MUTED
    else:
        ax.add_patch(FancyBboxPatch(
            (x, y - h / 2), w, h,
            boxstyle='round,pad=0,rounding_size=0.006', fc=NAVY,
            ec=DARK, lw=0.5))
        color = 'white'
    ax.text(x + w / 2, y, label, ha='center', va='center', fontsize=7.2,
            fontweight='bold', color=color)
    return w


def main():
    fig = plt.figure(figsize=(WIDTH, HEIGHT), dpi=DPI)
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(0, 1)
    ax.set_ylim(0, 1)
    ax.axis('off')
    top, head_h, foot_h = 1 - 0.008 * V, 0.072 * V, 0.092 * V
    for (x, w), head in zip(COLS, HEADS):
        ax.add_patch(Rectangle((x, top - head_h), w, head_h, fc=NAVY,
                               ec='none'))
        ax.text(x + w / 2, top - head_h / 2, head, ha='center', va='center',
                fontsize=9.0, fontweight='bold', color='white')
    body_top = top - head_h - 0.012 * V
    row_h = (body_top - foot_h - 0.012 * V) / len(ROWS)
    step = 0.0375 * V
    for r, (kind, found, how, decls) in enumerate(ROWS):
        y1 = body_top - r * row_h
        y0 = y1 - row_h + 0.010 * V
        mid = (y0 + y1) / 2
        face = TINT if kind == LEAN else 'white'
        for x, w in COLS:
            ax.add_patch(Rectangle((x, y0), w, y1 - y0, fc=face,
                                   ec=MUTED if kind == OPEN else NAVY,
                                   lw=0.6,
                                   ls=(0, (3, 2)) if kind == OPEN else '-'))
        for (x, w), lines in zip(COLS[:2], (found, how)):
            start = mid + step * (len(lines) - 1) / 2
            for k, line in enumerate(lines):
                ax.text(x + 0.010, start - k * step, line, ha='left',
                        va='center', fontsize=7.6, color=INK)
        x, w = COLS[2]
        start = mid + step * len(decls) / 2
        tag(ax, x + 0.010, start, kind)
        for k, line in enumerate(decls):
            ax.text(x + 0.010, start - (k + 1) * step, line, ha='left',
                    va='center', fontsize=7.0, color=INK,
                    family='monospace' if kind == LEAN else None)
        for a, b in zip(COLS[:2], COLS[1:]):
            ax.annotate('', xy=(b[0] - 0.001, mid),
                        xytext=(a[0] + a[1] + 0.001, mid),
                        arrowprops=dict(arrowstyle='-|>', color=GOLD,
                                        lw=1.0, mutation_scale=7))
    ax.text(0.008, 0.066 * V,
            'Lean rows: library CheeseCut4D (Lean 4 with Mathlib); the axioms'
            ' of all 144 public theorems and lemmas were audited;',
            ha='left', va='center',
            fontsize=7.4, color=MUTED)
    ax.text(0.008, 0.026 * V,
            'axioms used: propext, Classical.choice, Quot.sound only. Here'
            ' $u_a$ is the uniform density on $[-a/2, a/2]$. All 11 proved'
            ' claims are in Lean.', ha='left', va='center',
            fontsize=7.4, color=MUTED)
    out = HERE / 'discovery_architecture.png'
    fig.savefig(out, dpi=DPI, facecolor='white')
    lines = [
        'discovery_architecture.png: %.2f in x %.2f in at %d DPI' %
        (WIDTH, HEIGHT, DPI),
        'rows: %d in the Lean kernel tier, %d unsettled' %
        tuple(sum(k == kind for k, *_ in ROWS) for kind in (LEAN, OPEN)),
        'smallest font size used: 7.0 pt at 1:1 print scale',
    ]
    for kind, found, _, decls in ROWS:
        lines.append('%s | %s | %s' % (kind, ' '.join(found),
                                       ' '.join(decls)))
    (HERE / 'discovery_architecture.out').write_text(
        '\n'.join(lines) + '\n', encoding='utf-8')
    print('\n'.join(lines))
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
