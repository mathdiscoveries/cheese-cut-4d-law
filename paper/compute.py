"""Hermetic exact replay of every computed number in this draft.

Explicit two-sided bounds for the 4D cheese-cut count N^4(n). Integer and
Fraction arithmetic only: no float enters any count, bound or comparison.
Every number that the manuscript prints through a value macro is emitted
here, and the Section 1 box runs verbatim, line for line, inside
`instant_box`. Replay ranges and search parameters are inputs, tagged
`input_param:`; everything else is derived.
"""

# Standard Library
from fractions import Fraction as Q
from itertools import product
from math import comb
from math import factorial
from math import floor
from math import gcd

# First Party
from ouropen_emit import Emitter
from ouropen_emit import format_tex_int

# Replay ranges and search parameters (inputs, printed as input_param).
REPLAY_MAX = 2000  # F_4 integrality and the layer formula, n <= REPLAY_MAX
LOWER_REPLAY_MAX = 12  # cell enumeration of the Prop. 6 hyperplane
SEARCH_ENTRY_MAX = 10  # coprime positive normals with entries <= this
SEARCH_N = range(2, 8)  # grid sizes of the evidence search
CASE3_SUM = 60  # integer weight vectors of this sum for the Case 3 grid
TABLE_N = range(1, 13)  # rows of Table 1
# Linear coefficient of the unclaimed working-note bound of Remark 13.
REMARK_LINEAR = 2816


def instant_box():
    """Section 1 box, verbatim line for line."""
    from itertools import product
    for n in range(4, 9):
        v = (n - 1, n - 1, n - 1, n)
        # offset t = 2n(n-1) + 1/2; t2 holds 2t, an integer
        t2 = 4 * n * (n - 1) + 1
        d = [sum(a * c for a, c in zip(v, z))
             for z in product(range(n), repeat=4)]
        cut = sum(2 * x < t2 < 2 * (x + sum(v)) for x in d)
        assert 3 * cut == 8 * n**3 + 3 * n**2 - 26 * n + 21


def f4(n):
    """F_4(n) of equation (1) as an exact rational."""
    return Q(8 * n**3 + 3 * n**2 - 26 * n + 21, 3)


def upper_e(n):
    return Q(8, 3) * n**3 + 2 * n**2 + 24 * n - 22


def upper_d(n):
    return Q(8, 3) * n**3 + 6 * n**2 - 8 * n + 3


def diag(n):
    return n**4 - (n - 1)**4


def cut_count(n, v, t):
    """Cells of [0,n]^4 met by v.x = t, by Lemma 4 (v >= 0, t rational)."""
    w = sum(v)
    out = 0
    for z in product(range(n), repeat=4):
        a = sum(vi * zi for vi, zi in zip(v, z))
        out += a < t < a + w
    return out


def layer_formula(n):
    """Layer count in the proof of Proposition 6."""
    full = sum(
        comb(s + 3, 3) - 4 * comb(s - n + 3, 3)
        for s in range(2 * n - 4, 2 * n))
    return full + comb(n - 2, 2) + comb(n - 1, 2)


def best_integer_cut(n, v):
    """Largest count over generic offsets for a normal v of four positive
    integers (other normals are not handled).

    A hyperplane meets an open cell for an open set of offsets, so a generic
    integer offset can be moved slightly without changing the count; it
    suffices to test offsets in some (k, k+1). The values v.z are integers,
    so such an offset meets exactly the cells with k - W + 1 <= v.z <= k.
    The histogram of v.z is the product of the four one-dimensional
    histograms.
    """
    hist = [1]
    for vi in v:
        step = [0] * ((n - 1) * vi + 1)
        for j in range(n):
            step[j * vi] = 1
        out = [0] * (len(hist) + len(step) - 1)
        for i, hi in enumerate(hist):
            if hi:
                for j, sj in enumerate(step):
                    if sj:
                        out[i + j] += hi * sj
        hist = out
    w = sum(v)
    pref = [0]
    for c in hist:
        pref.append(pref[-1] + c)
    top = len(hist) - 1
    return max(pref[min(k, top) + 1] - pref[max(k - w + 1, 0)]
               for k in range(top + w))


def central_density(k):
    """f_v(0) for k equal weights 1/k (Irwin-Hall density at its centre)."""
    x = Q(k, 2)
    ih = sum((-1)**j * comb(k, j) * (x - j)**(k - 1)
             for j in range(floor(x) + 1)) / factorial(k - 1)
    return k * ih


def case3_ok(v):
    """Ratio and eta bounds of Step E5 for one ordered weight vector."""
    v1, v2, v3, v4 = (Q(x) for x in v)
    w = v1 + v2 + v3 + v4
    ratio_ok = (w / v4 <= 4 and w / v3 <= 6 and v4 / v1 <= 5
                and v4 / v2 <= 5 and v3 / v1 <= 4 and v3 / v2 <= 4
                and max(v3 / v4, v1 / v4, v2 / v4, v1 / v3, v2 / v3) <= 1
                and 2 * w * (1 / v4 + 1 / v3) <= 20)
    # eta_l = (slope) h + (constant); check both parts against Step E5.
    etas = [
        (v3 / (8 * v4) + v4 / (8 * v2), v3 / (16 * v2) + v4 / (16 * v2)),
        (v3 / (8 * v4) + v4 / (8 * v1), v3 / (16 * v1) + v4 / (16 * v1)),
        (v1 / (8 * v4) + v2 / (8 * v4), v1 / (16 * v4) + v2 / (16 * v4)),
        (v1 / (8 * v3) + v2 / (8 * v3), v1 / (16 * v3) + v2 / (16 * v3)),
    ]
    caps = [(Q(3, 4), Q(9, 16))] * 2 + [(Q(1, 4), Q(1, 8))] * 2
    eta_ok = all(a <= ca and b <= cb for (a, b), (ca, cb) in zip(etas, caps))
    return ratio_ok and eta_ok


def main():
    e = Emitter()
    instant_box()
    e.check('instant_box', True, 'Section 1 box ran verbatim for n = 4..8')

    # F_4 integrality, the divisibility identity and the layer formula.
    e.emit('replay_max', REPLAY_MAX, note='input_param: replay range')
    e.check('f4_integer', all(f4(n).denominator == 1
                              for n in range(1, REPLAY_MAX + 1)))
    e.check('f4_identity', all(
        8 * n**3 + 3 * n**2 - 26 * n + 21 == 3 * (2 * n**3 + n**2 - 8 * n + 7)
        + 2 * (n - 1) * n * (n + 1) for n in range(1, REPLAY_MAX + 1)))
    e.check('layer_formula', all(layer_formula(n) == f4(n)
                                 for n in range(4, REPLAY_MAX + 1)))
    e.check('f4_n1_n3', f4(1) == 2 and f4(3) == 62)

    # Witness hyperplanes of Propositions 7, 8 and Theorem 3.
    wit = {
        1: cut_count(1, (1, 1, 1, 1), 2),
        2: cut_count(2, (1, 1, 1, 1), Q(7, 2)),
        3: cut_count(3, (1, 2, 2, 2), Q(21, 2)),
    }
    for n, key in ((1, 'wit_n1'), (2, 'wit_n2'), (3, 'wit_n3')):
        e.emit(key, wit[n], note=f'cells met by the n = {n} witness')
    e.check('diag_exact_small', wit[1] == diag(1) and wit[2] == diag(2))
    e.check('n3_lines', wit[3] == diag(3) - 2)

    # Proposition 6 hyperplane: exactly F_4(n) cells.
    e.emit('lower_replay_max', LOWER_REPLAY_MAX,
           note='input_param: enumeration range of the Prop. 6 hyperplane')
    e.check('lower_hyperplane', all(
        cut_count(n, (n - 1, n - 1, n - 1, n), 2 * n * (n - 1) + Q(1, 2))
        == f4(n) for n in range(2, LOWER_REPLAY_MAX + 1)))

    # Polynomial identities of Section 3 and Section 4 (checked on a range).
    rng = range(1, REPLAY_MAX + 1)
    e.check('gap', all(upper_e(n) - f4(n) == n**2 + Q(98, 3) * n - 29
                       for n in rng))
    e.check('d4', all((n**4 - (n - 1)**4) - 4 * (n - 1)**3
                      == 6 * n**2 - 8 * n + 3 for n in rng))
    e.check('case2', all(
        Q(5, 2) * n**3 + 6 * n**2 - 8 * n + 3
        == upper_e(n) - Q((n - 8)**3 + 362, 6) for n in rng))
    e.check('case2_pos', all((n - 8)**3 + 362 > 0 for n in rng))
    e.check('case3_final', all(
        Q(8, 3) * n**3 + 2 * (n - 1)**2 + 28 * (n - 1) + Q(15, 4)
        == upper_e(n) - Q(1, 4) for n in rng))
    e.check('case1', all(2 * n**3 <= upper_e(n) for n in rng))
    e.check('diag_vs_e', all(
        3 * diag(n) - 3 * upper_e(n) == 4 * n**3 - 24 * n**2 - 60 * n + 63
        for n in rng))
    e.check('diag_vs_e_shift', all(
        4 * (8 + m)**3 - 24 * (8 + m)**2 - 60 * (8 + m) + 63
        == 4 * m**3 + 72 * m**2 + 324 * m + 95 for m in rng))
    e.check('d_vs_e', all(upper_d(n) - upper_e(n) == 4 * (n - 4)**2 - 39
                          for n in rng))
    e.check('d_vs_e_sign', [n for n in range(1, 50)
                            if upper_d(n) < upper_e(n)] == list(range(1, 8)))
    e.check('e_least_from_8', all(
        upper_e(n) + 1 < min(diag(n), upper_d(n))
        for n in range(8, REPLAY_MAX + 1)))
    e.check('e1', upper_e(1) == Q(20, 3))
    e.check('window_residue', all(
        upper_e(n) - f4(n) - (floor(upper_e(n)) - f4(n))
        == [0, Q(2, 3), Q(1, 3)][n % 3] for n in range(8, REPLAY_MAX + 1)))
    e.check('cor_window_consts', 1 - Q(26, 12) > -8 and 2 + Q(24, 4) <= 8)

    # Central densities for 2, 3 and 4 equal weights.
    e.check('central_densities', [central_density(k) for k in (2, 3, 4)]
            == [2, Q(9, 4), Q(8, 3)])
    e.check('far_field', Q(9, 4) / Q(9, 10) == Q(5, 2))

    # Case 3 grid of admissible integer weight vectors.
    grid = [
        v for v in product(range(1, CASE3_SUM), repeat=3)
        if v[0] <= v[1] <= v[2] and CASE3_SUM - sum(v) >= v[2]
        and 10 * v[0] >= CASE3_SUM and 2 * (CASE3_SUM - sum(v)) < CASE3_SUM
    ]
    grid = [(a, b, c, CASE3_SUM - a - b - c) for a, b, c in grid]
    e.check('case3_grid', all(case3_ok(v) for v in grid))
    e.emit('case3_sum', CASE3_SUM, note='input_param: weight sum of grid')
    e.emit('case3_points', len(grid), note='Case 3 grid points checked')

    # Table 1.
    rows = []
    for n in TABLE_N:
        low = wit[n] if n <= 3 else int(f4(n))
        least = min(diag(n), floor(upper_d(n)), floor(upper_e(n)))
        window = 0 if n <= 3 else least - low
        rows.append(' & '.join(
            format_tex_int(x) for x in
            (n, low, diag(n), floor(upper_d(n)), floor(upper_e(n)), window))
                    + r' \\')
    e.emit_table('bounds_rows', '\n'.join(rows))

    # Real gap and integer window at n = 10.
    n = max(TABLE_N) - 2
    gap = upper_e(n) - f4(n)
    e.emit('gap10', gap,
           tex=r'\tfrac{%d}{%d}' % (gap.numerator, gap.denominator),
           note='real gap E(10) - F_4(10)')
    e.emit('window10', floor(upper_e(n)) - int(f4(n)),
           note='integer window at n = 10')

    # Evidence search over integer normals (not a proof).
    normals = [
        v for v in product(range(1, SEARCH_ENTRY_MAX + 1), repeat=4)
        if v[0] <= v[1] <= v[2] <= v[3] and gcd(*v) == 1
    ]
    maxima = [max(best_integer_cut(n, v) for v in normals) for n in SEARCH_N]
    e.check('search_matches_f4', all(
        m == f4(n) for n, m in zip(SEARCH_N, maxima) if n >= 4))
    e.check('search_matches_exact', maxima[:2] == [wit[2], wit[3]])
    e.check('search_attained', all(
        best_integer_cut(n, (n - 1, n - 1, n - 1, n)) == f4(n)
        for n in SEARCH_N if n >= 4))
    e.emit('search_entry_max', SEARCH_ENTRY_MAX,
           note='input_param: largest normal entry searched')
    e.emit('search_normals', len(normals), note='ordered coprime normals')
    text = ', '.join(format_tex_int(m) for m in maxima[:-1])
    e.emit('search_maxima', ', '.join(str(m) for m in maxima),
           tex=text + ' and ' + format_tex_int(maxima[-1]),
           note='largest counts for n = 2..7')

    # Remark 13: first n where the unclaimed bound beats Theorem 2.
    n = 1
    while Q(8, 3) * n**3 + n**2 + REMARK_LINEAR * n >= upper_e(n):
        n += 1
    e.emit('crossover', n, note='first n with the Remark 13 bound below E(n)')
    e.save()


if __name__ == '__main__':
    main()
