"""EW-tableau fillings, word maps and Eulerian numbers."""
# Standard Library
from itertools import combinations, permutations, product


# ---------------------------------------------------------------- tableaux
def fillings(cols, rows):
    """EW-tableaux with column labels `cols` and non-top row labels `rows`.

    Definition 1 read literally: every non-top row has a cell holding 0, and
    no four cells at the corners of a rectangle hold 0 on one diagonal and 1
    on the other.  Rows are filled in increasing label order; each new row is
    tested against every earlier row.
    """
    cols, rows = sorted(cols), sorted(rows)
    reach = {r: [c for c in cols if c > r] for r in rows}
    if any(not reach[r] for r in rows):
        return
    options = {r: [bits for bits in product((0, 1), repeat=len(reach[r]))
                   if 0 in bits] for r in rows}

    def clash(upper, lower, lower_row):
        """Forbidden rectangle between an earlier row and the new row."""
        shared = reach[lower_row]
        offset = len(reach[upper[0]]) - len(shared)
        up = upper[1][offset:]
        for i, j in combinations(range(len(shared)), 2):
            if up[i] != up[j] and lower[i] != lower[j] and up[i] == lower[j]:
                return True
        return False

    def extend(k, chosen):
        if k == len(rows):
            cells = {}
            for r, bits in chosen:
                cells.update({(r, c): b for c, b in zip(reach[r], bits)})
            yield tuple(rows), cells
            return
        r = rows[k]
        for bits in options[r]:
            if not any(clash(prev, bits, r) for prev in chosen):
                yield from extend(k + 1, chosen + [(r, bits)])

    yield from extend(0, [])


def tableaux(n):
    """All EW-tableaux of size n: labels 1..n, the label n always a column.

    Size 0 has no label: its diagram is the top row alone, without a cell.
    """
    labels = range(1, n + 1)
    for k in range(max(n, 1)):
        for rows in combinations(range(1, n), k):
            yield from fillings(set(labels) - set(rows), rows)


def columns(n, rows):
    return [c for c in range(1, n + 1) if c not in rows]


def stats(labels, tableau):
    """(X, Z, Y, W): zero-columns, all-1 columns, rows with a 1, all-0 rows."""
    rows, cells = tableau
    cols = [c for c in labels if c not in rows]
    x = {c for c in cols if any(cells[r, c] == 0 for r in rows if r < c)}
    y = {r for r in rows if any(cells[r, c] == 1 for c in cols if r < c)}
    return (frozenset(x), frozenset(set(cols) - x), frozenset(y),
            frozenset(set(rows) - y))


def psi_passes(n, tableau):
    """The passes of Definition 7 of Selig, Smith and Steingrimsson.

    Free columns in increasing order, then free rows in decreasing order,
    until no label remains; a pass that writes nothing is left out.
    """
    rows, cells = tableau
    cols_left, rows_left, passes = set(columns(n, rows)), set(rows), []
    while cols_left or rows_left:
        free_cols = sorted(c for c in cols_left if all(
            cells[r, c] == 0 for r in rows_left if r < c))
        cols_left -= set(free_cols)
        free_rows = sorted((r for r in rows_left if all(
            cells[r, c] == 1 for c in cols_left if r < c)), reverse=True)
        rows_left -= set(free_rows)
        if not free_cols and not free_rows:
            raise ValueError('no progress')
        passes += [tuple(q) for q in (free_cols, free_rows) if q]
    return passes


def psi(n, tableau):
    """The word of Definition 7: the passes written one after the other."""
    return tuple(x for q in psi_passes(n, tableau) for x in q)


# ------------------------------------------------------------ permutations
def descent_bottoms(p):
    return frozenset(b for a, b in zip(p, p[1:]) if a > b)


def ascent_tops(p):
    return frozenset(b for a, b in zip(p, p[1:]) if a < b)


def big_descent_bottoms(p):
    return frozenset(b for a, b in zip(p, p[1:]) if a >= b + 2)


def rtl_minima(p):
    return frozenset(x for i, x in enumerate(p) if all(x < y
                                                       for y in p[i + 1:]))



def pieces(p):
    """Cut the word after each right-to-left minimum."""
    out, start, minima = [], 0, rtl_minima(p)
    for i, x in enumerate(p):
        if x in minima:
            out.append(p[start:i + 1])
            start = i + 1
    return out


def foata_cut(p):
    """The permutation whose cycles are the pieces of p, as a dict."""
    tau = {}
    for piece in pieces(p):
        for a, b in zip(piece, piece[1:] + piece[:1]):
            tau[a] = b
    return tau


def value_sets(tau):
    """(deficiency values, excedance values, fixed points) of a dict."""
    return (frozenset(y for x, y in tau.items() if y < x),
            frozenset(y for x, y in tau.items() if y > x),
            frozenset(y for x, y in tau.items() if y == x))


def de_map(p):
    """The map DE of Proposition 6 of Selig, Smith and Steingrimsson."""
    n, a = len(p), (0,) + tuple(p)
    out = [0] * (n + 1)
    for i in range(1, n + 1):
        if any(a[i] > a[j] for j in range(i + 1, n + 1)):
            out[a[i + 1]] = a[i]
        else:
            k = max(j for j in range(i) if a[j] < a[i])
            out[a[k + 1]] = a[i]
    return tuple(out[1:])


def eulerian(n, k):
    """The recurrence of the Lean definition `eulerianNumber`."""
    if n == 0:
        return 1 if k == 0 else 0
    if k == 0:
        return 1
    m, j = n - 1, k - 1
    return (j + 2) * eulerian(m, j + 1) + max(m - j, 0) * eulerian(m, j)


def components(vertices, edges):
    """Number of connected components of the graph (vertices, edges)."""
    parent = {v: v for v in vertices}

    def find(v):
        while parent[v] != v:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v

    count = len(parent)
    for u, v in edges:
        ru, rv = find(u), find(v)
        if ru != rv:
            parent[ru] = rv
            count -= 1
    return count


def chi_derivative_at_one(vertices, edges):
    """chi'(1) from Whitney's expansion chi(x) = sum (-1)^|S| x^k(S)."""
    edges = list(edges)
    total = 0
    for size in range(len(edges) + 1):
        for subset in combinations(edges, size):
            total += (-1) ** size * components(vertices, subset)
    return total


def beta(vertices, edges):
    """b(G) = (-1)^|V| chi'(1), the Lean definition `betaInv`."""
    vertices = list(vertices)
    return (-1) ** len(vertices) * chi_derivative_at_one(vertices, edges)


def bipolar_table(vertices, edges):
    """Counts of acyclic orientations by (set of sources, set of sinks)."""
    vertices, edges = list(vertices), list(edges)
    table = {}
    for flips in product((0, 1), repeat=len(edges)):
        arcs = [(v, u) if f else (u, v) for (u, v), f in zip(edges, flips)]
        indeg = {v: 0 for v in vertices}
        outs = {v: [] for v in vertices}
        for u, v in arcs:
            indeg[v] += 1
            outs[u].append(v)
        sources = frozenset(v for v in vertices if indeg[v] == 0)
        sinks = frozenset(v for v in vertices if not outs[v])
        stack, seen, deg = list(sources), 0, dict(indeg)
        while stack:
            u = stack.pop()
            seen += 1
            for v in outs[u]:
                deg[v] -= 1
                if deg[v] == 0:
                    stack.append(v)
        if seen == len(vertices):
            key = (sources, sinks)
            table[key] = table.get(key, 0) + 1
    return table


def bipolar_count(vertices, edges, source, sink):
    """Acyclic orientations with only source `source` and only sink `sink`."""
    required = (frozenset([source]), frozenset([sink]))
    return sum(count for pair, count in bipolar_table(vertices, edges).items()
               if pair == required)


def ferrers_graph(cols, rows):
    """The Ferrers graph: vertex 0 is the top row; r - c whenever r < c."""
    cols, rows = sorted(cols), sorted(rows)
    edges = [(0, c) for c in cols]
    edges += [(r, c) for r in rows for c in cols if r < c]
    return [0] + sorted(cols + rows), edges
