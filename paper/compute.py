"""Hermetic finite checks for the EW-tableau zero-column paper (Draft 4).

Every computed number printed in Sections 1 and 4 is produced here and
emitted through `ouropen_emit.Emitter`.  The script reads only its
declared inputs (`ewcore.py` and `trust-boundary.json`), never the
manuscript.

First, the introductory example is evaluated.  Second, tableaux of sizes one
through eight are enumerated cell by cell from Definition 1 and checked
against the three label sets, the inverse DE map and the Eulerian rows.
Third, the joint class counts and their two sensitivity controls are
tabulated, and the word-side comparison is extended to size nine.  Fourth,
the source and largest-letter decompositions, the added-column identity and
the two orientation formulas are tested on small label sets and graphs.
"""

# Standard Library
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from math import factorial
from pathlib import Path
import json

# First Party
import ewcore as ew
from ouropen_emit import Emitter

SIZES = range(1, 9)
CLASS_SIZES = range(3, 9)
WORD_SIZE = 9
STEP_SIZES = range(1, 7)
GRAPH_SIZES = range(2, 6)
MATRIX_SIZE = 5


def mask(labels):
    return sum(1 << (v - 1) for v in labels)


@cache
def distributions(n):
    """Read words right to left, keeping the defining sets as bit masks.

    Returns the counters of (X, Y) through the word formulas for X and Y,
    of (AT, BDB), of (AT, DB) and of (AB, BDB).
    """
    alphabet = (1 << n) - 1
    tableau, law, descent, ascent = (Counter() for _ in range(4))

    def extend(unused, head, mins, maxs, db, at, bdb, ab):
        if not unused:
            tableau[alphabet & ~(db | mins), db & ~maxs] += 1
            law[at, bdb] += 1
            descent[at, db] += 1
            ascent[ab, bdb] += 1
            return
        available = unused
        used = alphabet ^ unused
        while available:
            bit = available & -available
            available ^= bit
            # Prepending a letter changes only the adjacency with head.
            less = bit < head
            extend(
                unused ^ bit,
                bit,
                mins | bit if not used & (bit - 1) else mins,
                maxs | bit if used < bit else maxs,
                db | head if bit > head else db,
                at | head if less else at,
                bdb | head if bit > head << 1 else bdb,
                ab | bit if less else ab,
            )

    for first in range(n):
        bit = 1 << first
        extend(alphabet ^ bit, bit, bit, bit, 0, 0, 0, 0)
    return tableau, law, descent, ascent


def differences(left, right):
    keys = left.keys() | right.keys()
    return sum(left[k] != right[k] for k in keys), len(keys)


def joint_matrix(n):
    counts = Counter()
    for (x, y), many in distributions(n)[0].items():
        counts[x.bit_count(), y.bit_count()] += many
    return [[counts[j, k] for k in range(n)] for j in range(n)]


def check_tableaux(n):
    """Enumerate cell fillings independently of the word formulas."""
    labels = range(1, n + 1)
    literal, marginal = Counter(), Counter()
    words, images = set(), set()
    ok = True
    for tab in ew.tableaux(n):
        x, z, y, _ = ew.stats(labels, tab)
        p = ew.psi(n, tab)
        ok &= sorted(p) == list(labels)
        tau = ew.foata_cut(p)
        ok &= ew.value_sets(tau) == (set(tab[0]), x, z)
        de = ew.de_map(p)
        ok &= all(de[tau[i] - 1] == i for i in labels)
        words.add(tuple(p))
        images.add(tuple(tau[i] for i in labels))
        literal[mask(x), mask(y)] += 1
        marginal[len(x)] += 1
    ok &= literal == distributions(n)[0] == distributions(n)[1]
    ok &= [marginal[k] for k in range(n)] == [ew.eulerian(n, k)
                                               for k in range(n)]
    ok &= sum(literal.values()) == len(words) == len(images) == factorial(n)
    return ok


def check_complements(n):
    """Both complement translations of Ma, Qi, Yeh and Yeh and their law."""

    def reflect(values):
        return frozenset(n + 1 - v for v in values)

    word_counts, cycle_counts = Counter(), Counter()
    ok = True
    for p in permutations(range(1, n + 1)):
        steps = tuple(zip(p, p[1:]))
        big = frozenset(b for a, b in steps if b >= a + 2)
        des = ew.descent_bottoms(p)
        suc = frozenset(b for a, b in steps if b == a + 1)
        later = list(enumerate(p[1:], 2))
        exc = frozenset(v for i, v in later if v > i)
        drop = frozenset(v for i, v in later if v < i)
        fix = frozenset(v for i, v in later if v == i)
        word_counts[big, des, suc] += 1
        cycle_counts[exc, drop, fix] += 1
        comp = tuple(n + 1 - v for v in p)
        ok &= reflect(big) == ew.big_descent_bottoms(comp)
        ok &= reflect(des) == ew.ascent_tops(comp)
        rho = dict(enumerate(reversed(comp), 1))
        deficiency, excedance, _ = ew.value_sets(rho)
        ok &= reflect(exc) == deficiency - {rho[n]}
        ok &= reflect(drop) == excedance
    return ok and word_counts == cycle_counts


def pairs(labels):
    labels = tuple(labels)
    for assignment in product(('C', 'R', '-'), repeat=len(labels)):
        yield (
            tuple(v for v, a in zip(labels, assignment) if a == 'C'),
            tuple(v for v, a in zip(labels, assignment) if a == 'R'),
        )


@cache
def der(cols, rows):
    labels = sorted(cols + rows)
    return sum(not ew.stats(labels, t)[1] for t in ew.fillings(cols, rows))


def core_counts(cols, rows, d):
    c1 = c2 = 0
    for t in ew.fillings(cols, rows):
        _, z, _, w = ew.stats(sorted(cols + rows), t)
        c1 += not w and all(d < c for c in z)
        c2 += not z and all(r < d for r in w)
    return c1, c2


@cache
def ferrers_beta(cols, rows):
    return ew.beta(*ew.ferrers_graph(cols, rows))


def with_label(labels, v):
    return tuple(sorted((*labels, v)))


def step_sweep(n):
    """Steps 2 to 4 and the two easy cases on all disjoint pairs."""
    labels = range(1, n + 1)
    triples = corrected = added = 0
    ok = True
    tab, law, *_ = distributions(n)
    for a, b in pairs(labels):
        outside = set(labels) - set(a) - set(b)
        if n in outside:
            added += 1
            ok &= der(a, b) == ew.bipolar_count(
                *ew.ferrers_graph(with_label(a, n), b), n, 0)
        if n not in a:
            expected = der(a, b) if n in outside else 0
            ok &= tab[mask(a), mask(b)] == law[mask(a), mask(b)] == expected
            continue
        a1 = tuple(v for v in a if v != n)
        left = right = 0
        for d in outside:
            triples += 1
            remainder = ferrers_beta(a, b)
            corrected += bool(remainder)
            c1, c2 = core_counts(a, b, d)
            terms = (der(with_label(a1, d), b), der(a1, with_label(b, d)),
                     der(a1, b))
            ok &= terms == (ferrers_beta(with_label(a, d), b),
                            ferrers_beta(a, with_label(b, d)), remainder)
            ok &= c2 == terms[0] and c1 == terms[1] + terms[2]
            left += c1 + c2
            right += sum(terms)
        ok &= left == tab[mask(a), mask(b)] and right == law[mask(a), mask(b)]
    return ok, triples, corrected, added


def graph_sweep(m):
    """Both orientation formulas on every connected labelled graph."""
    vs = tuple(range(m))
    pool = tuple(combinations(vs, 2))
    graphs = adjacent = dominated = 0
    ok = True
    for size in range(m - 1, len(pool) + 1):
        for edges in combinations(pool, size):
            if ew.components(vs, edges) != 1:
                continue
            graphs += 1
            nbr = {v: set() for v in vs}
            for u, v in edges:
                nbr[u].add(v)
                nbr[v].add(u)
            orientations = ew.bipolar_table(vs, edges)
            beta = ew.beta(vs, edges)
            for u in vs:
                for v in vs:
                    got = orientations.get((frozenset([u]), frozenset([v])), 0)
                    if v in nbr[u]:
                        adjacent += 1
                        ok &= got == beta
                    elif u != v and nbr[u] and nbr[u] <= nbr[v]:
                        dominated += 1
                        rest = tuple(x for x in vs if x != u)
                        sub = tuple(edge for edge in edges if u not in edge)
                        ok &= got == beta + ew.beta(rest, sub)
    return ok, graphs, adjacent, dominated


def triangle():
    vertices = tuple(range(3))
    edges = tuple(combinations(vertices, 2))
    common, *rest = vertices
    return (ew.bipolar_count(vertices, edges, common, common),
            ew.beta(vertices, edges),
            ew.beta(rest, tuple(combinations(rest, 2))))


def tex_set(values):
    return r'\{' + ','.join(str(v) for v in sorted(values)) + r'\}'


def tex_tuple(values):
    return '(' + ', '.join(str(v) for v in values) + ')'


def box_example():
    """The Python box of Section 1, line for line."""
    p = (1, 5, 8, 7, 3, 4, 2, 6)
    rows = {b for a, b in zip(p, p[1:]) if a > b}
    X = {a for i, a in enumerate(p) if a not in rows
         and any(b < a for b in p[i+1:] if b in rows)}
    ends = [i+1 for i, a in enumerate(p) if a == min(p[i:])]
    parts = [p[i:j] for i, j in zip([0] + ends, ends)]
    rises = {b for q in parts for a, b in
             zip(q, q[1:] + q[:1]) if a < b}
    assert rises == X
    return p, X, rises


def emit_example(e):
    p, x, rises = box_example()
    falling, rising, fixed = ew.value_sets(ew.foata_cut(p))
    e.check('box_rises_equal_x', rising == x == rises,
            'Python box of Section 1')
    e.emit('ex_rise', tex_set(rising), tex=tex_set(rising))
    e.emit('ex_fall', tex_set(falling), tex=tex_set(falling))
    e.emit('ex_fix', tex_set(fixed), tex=tex_set(fixed))


def emit_tableaux(e):
    rows = []
    for n in SIZES:
        e.check(f'tableaux_n{n}', check_tableaux(n),
                'three sets, inverse DE, Eulerian row, n! words')
        e.check(f'complements_n{n}', check_complements(n),
                'complement translations and the triple law')
        row = [ew.eulerian(n, k) for k in range(n)]
        cells = r',\,'.join(str(v) for v in row)
        rows.append(rf'\textit{{{n}}} & ${cells}$ & {factorial(n)} \\')
    e.emit_table('eulerian_rows', '\n'.join(rows))
    e.emit('sweep_first', SIZES[0])
    e.emit('sweep_last', SIZES[-1])
    e.emit('point_total', sum(factorial(n) for n in SIZES))


def emit_classes(e):
    rows = []
    for n in CLASS_SIZES:
        left, *others = distributions(n)
        cells = ' & '.join('$%d/%d$' % differences(left, other)
                           for other in others)
        rows.append(rf'\textbf{{{n}}} & {cells} \\')
    e.emit_table('class_rows', '\n'.join(rows))
    e.emit('class_first', CLASS_SIZES[0], auxiliary=True)
    e.emit('class_last', CLASS_SIZES[-1], auxiliary=True)
    matrix = joint_matrix(MATRIX_SIZE)
    body = r' \\ '.join(' & '.join(str(v) for v in row) for row in matrix)
    e.emit_table('count_matrix', body)
    e.emit('matrix_size', MATRIX_SIZE)
    e.check('matrix_total', sum(map(sum, matrix)) == factorial(MATRIX_SIZE))
    left, law, *_ = distributions(WORD_SIZE)
    differ, union = differences(left, law)
    e.check('word_law_n9', differ == 0, 'word form of the set-valued law at size nine')
    e.emit('word_size', WORD_SIZE)
    e.emit('word_classes', union)
    e.emit('word_differ', differ)
    e.emit('word_perms', factorial(WORD_SIZE))


def emit_steps(e):
    sweeps = [step_sweep(n) for n in STEP_SIZES]
    for n, sweep in zip(STEP_SIZES, sweeps):
        e.check(f'steps_n{n}', sweep[0], 'decompositions on all pairs')
    _, triples, corrected, added = zip(*sweeps)
    e.emit('step_first', STEP_SIZES[0])
    e.emit('step_last', STEP_SIZES[-1])
    e.emit('triples', tex_tuple(triples), tex=tex_tuple(triples))
    e.emit('corrections', tex_tuple(corrected), tex=tex_tuple(corrected))
    e.emit('added_pairs', sum(added))
    graphs = [graph_sweep(m) for m in GRAPH_SIZES]
    for m, sweep in zip(GRAPH_SIZES, graphs):
        e.check(f'graphs_m{m}', sweep[0], 'adjacent and dominated formulas')
    _, orders, adjacent, dominated = zip(*graphs)
    e.emit('graph_first', GRAPH_SIZES[0])
    e.emit('graph_last', GRAPH_SIZES[-1])
    e.emit('graph_total', sum(orders))
    e.emit('graph_orders', tex_tuple(orders), tex=tex_tuple(orders))
    e.emit('adjacent_pairs', sum(adjacent))
    e.emit('dominated_pairs', sum(dominated))
    same, beta_g, beta_rest = triangle()
    e.check('triangle_counterexample', same != beta_g + beta_rest)
    e.emit('tri_count', same)
    e.emit('tri_beta', beta_g)
    e.emit('tri_rest', beta_rest)


def emit_coverage(e):
    with open(Path(__file__).resolve().parent / 'trust-boundary.json', encoding='utf-8') as fh:
        manifest = json.load(fh)
    claims = manifest['claims']
    main = [c for c in claims if c['in_main']]
    lean = [c for c in main if c['tier'] == 'lean_kernel']
    e.emit('main_lean', len(lean))
    e.emit('main_total', len(main))
    e.emit('main_pct', int(f'{len(lean) / len(main):.0%}'.rstrip('%')))
    e.emit('main_cert', sum('cert' in c['tier'] for c in main))
    e.emit('main_written', sum(c['tier'] == 'written' for c in main))
    e.emit('stmt_total', len(claims))
    e.emit('stmt_lean', sum(c['tier'] == 'lean_kernel' for c in claims))


def main():
    e = Emitter()
    emit_example(e)
    emit_tableaux(e)
    emit_classes(e)
    emit_steps(e)
    emit_coverage(e)
    e.save()


if __name__ == '__main__':
    main()
