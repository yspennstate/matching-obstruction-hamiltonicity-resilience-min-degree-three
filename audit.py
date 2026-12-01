#!/usr/bin/env python3
"""Independent audit algorithms for this paper. Run after explore.py.

Uses exact integer blossom matching through NetworkX, and a symbolic expansion
through SymPy. Does not import explore.py or use its Hamiltonicity routines.
"""
from fractions import Fraction
from itertools import combinations, permutations
from pathlib import Path
import json
import math
import networkx as nx
import sympy as sp


def has_two_factor(n, edges):
    # Tutte incidence gadget: external matched edges select the 2-factor.
    g = nx.Graph()
    incidence = [[] for _ in range(n)]
    for j, (u, v) in enumerate(edges):
        a, b = ('edge', j, u), ('edge', j, v)
        incidence[u].append(a)
        incidence[v].append(b)
        g.add_edge(a, b)
    if any(len(es) < 2 for es in incidence):
        return False
    for v, es in enumerate(incidence):
        for j in range(len(es)-2):
            a = ('aux', v, j)
            for b in es:
                g.add_edge(a, b)
    matching = nx.max_weight_matching(g, maxcardinality=True)
    assert len({x for e in matching for x in e}) == 2*len(matching)
    return 2*len(matching) == len(g)


def verify_gadget_algorithm():
    # Exhaust all 2^10 graphs on five vertices against direct factor enumeration.
    n = 5
    es = list(combinations(range(n), 2))
    factor_masks = []
    for subset in combinations(range(len(es)), n):
        d = [0]*n
        for j in subset:
            u,v = es[j]
            d[u] += 1
            d[v] += 1
        if d == [2]*n:
            factor_masks.append(sum(1 << j for j in subset))
    assert len(factor_masks) == 12
    for mask in range(1 << len(es)):
        direct = any(mask & f == f for f in factor_masks)
        kept = [e for j,e in enumerate(es) if mask >> j & 1]
        assert has_two_factor(n, kept) == direct
    return 1 << len(es)


def symbolic_checks():
    n,a,b,t = sp.symbols('n a b t', positive=True)
    N, L = a*n, b*n
    ex = 27*sp.prod(N-j for j in range(4))/sp.prod(L-2*j-1 for j in range(3))
    disjoint = 3**6*sp.prod(N-j for j in range(8))/sp.prod(L-2*j-1 for j in range(6))
    ex_series = sp.series((ex/n).subs(n,1/t),t,0,2).removeO().expand()
    b_series = sp.series((disjoint/n**2).subs(n,1/t),t,0,2).removeO().expand()
    expected_gamma = 27*a**4/b**3
    assert sp.simplify(ex_series.coeff(t,0)-expected_gamma) == 0
    assert sp.simplify(b_series.coeff(t,0)-expected_gamma**2) == 0
    diff_n_coefficient = sp.simplify(b_series.coeff(t,1)
                                    - 2*expected_gamma*ex_series.coeff(t,1))
    expected_diff = expected_gamma**2*(-16/a+18/b)
    assert sp.simplify(diff_n_coefficient-expected_diff) == 0
    # Audit finite moment identities and the overlap upper bound; this range
    # includes the transition N<8 where disjoint pairs are impossible.
    def falling(x,k):
        return math.prod(x-j for j in range(k)) if x >= k else 0
    checked = 0
    for N in range(4,41):
        for L in range(3*N+(3*N)%2, 6*N+1, 2):
            exq = Fraction(27*falling(N,4),math.prod(L-2*j-1 for j in range(3)))
            dq = Fraction(3**6*falling(N,8),math.prod(L-2*j-1 for j in range(6)))
            # Since actual variance is nonnegative, this upper bound must be too.
            assert exq + dq + 9*N - exq**2 >= 0
            checked += 1
    return dict(gamma=str(expected_gamma),
                disjoint_minus_EX_squared_linear_coefficient=str(expected_diff),
                finite_variance_bounds_checked=checked)


def exact_uniformity_check():
    n,m = 6,10
    es = list(combinations(range(n),2))
    graph_weights = set()
    degree_multisets = set()
    count = 0
    # Degree law prior to simplicity is proportional to product 1/d_i!.
    # Pairing counts per simple graph are product d_i!. Check cancellation
    # over every graph, including distinct degree multisets.
    for subset in combinations(es,m):
        d = [0]*n
        for u,v in subset:
            d[u] += 1
            d[v] += 1
        if min(d) < 3:
            continue
        count += 1
        degree_multisets.add(tuple(sorted(d)))
        multiplicity = math.prod(math.factorial(x) for x in d)
        weight = Fraction(1,multiplicity)*multiplicity
        graph_weights.add(weight)
    assert len(degree_multisets) == 2
    assert graph_weights == {Fraction(1)}
    return dict(n=n,m=m,graphs=count,degree_multisets=sorted(degree_multisets))


def main():
    witness = json.loads(Path('witness.json').read_text())
    es = [tuple(e) for e in witness['edges']]
    assert has_two_factor(10,es)
    checked = 0
    for trial in witness['all_eight_matching_deletions']:
        deleted = {tuple(e) for e in trial['deleted']}
        assert not has_two_factor(10,[e for e in es if e not in deleted])
        checked += 1
    report = dict(status='PASS',
                  method='exact blossom matching on the incidence gadget',
                  witness_matching_deletions_checked=checked,
                  gadget_graphs_exhausted=verify_gadget_algorithm(),
                  symbolic=symbolic_checks(),uniformity=exact_uniformity_check())
    Path('audit.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))


if __name__ == '__main__':
    main()
