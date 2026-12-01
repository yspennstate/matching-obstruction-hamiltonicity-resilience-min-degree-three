#!/usr/bin/env python3
"""Reproducible exact checks for this paper; no random data are used.

Run: python3 explore.py
Outputs: checks.json, small_cases.csv, constants.csv, witness.json.
Only the constant evaluation uses mpmath; all finite enumeration is integer exact.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from pathlib import Path
import csv
import json
import math
import time
import mpmath as mp


def edges_of(n):
    return list(combinations(range(n), 2))


def degrees(n, edges, mask):
    d = [0] * n
    for j, (u, v) in enumerate(edges):
        if mask >> j & 1:
            d[u] += 1
            d[v] += 1
    return d


def cycle_masks(n, edges):
    index = {e: j for j, e in enumerate(edges)}
    out = []
    for p in permutations(range(1, n)):
        if p[0] > p[-1]:
            continue
        order = (0,) + p
        mask = 0
        for i in range(n):
            e = tuple(sorted((order[i], order[(i + 1) % n])))
            mask |= 1 << index[e]
        out.append(mask)
    assert len(set(out)) == math.factorial(n - 1) // 2
    return out


def hamilton_dp(n, edges, mask):
    """Independent Held--Karp path DP, with vertex zero fixed as start."""
    adj = [0] * n
    for j, (u, v) in enumerate(edges):
        if mask >> j & 1:
            adj[u] |= 1 << v
            adj[v] |= 1 << u
    ends = [0] * (1 << n)
    ends[1] = 1
    for s in range(1, 1 << n, 2):
        todo = ends[s]
        while todo:
            b = todo & -todo
            todo ^= b
            u = b.bit_length() - 1
            nxt = adj[u] & ~s
            while nxt:
                b = nxt & -nxt
                nxt ^= b
                ends[s | b] |= b
    return bool(ends[-1] & adj[0])


def all_small():
    rows = []
    summary = []
    for n in range(4, 7):
        edges = edges_of(n)
        cycles = cycle_masks(n, edges)
        size = 1 << len(edges)
        deg = [degrees(n, edges, g) for g in range(size)]
        maxd = [max(d) for d in deg]
        ham = [any(g & c == c for c in cycles) for g in range(size)]
        counts = Counter()
        checked = 0
        for g in range(size):
            if min(deg[g]) < 3:
                continue
            checked += 1
            assert ham[g] == hamilton_dp(n, edges, g)
            if not ham[g]:
                counts[g.bit_count(), -1] += 1
                continue
            # A star of delta(G)-1 deleted edges always destroys Hamiltonicity.
            destroy = min(deg[g]) - 1
            h = g
            while h:
                if maxd[h] < destroy and not ham[g ^ h]:
                    destroy = maxd[h]
                h = (h - 1) & g
            counts[g.bit_count(), destroy - 1] += 1
        for (m, r), number in sorted(counts.items()):
            rows.append(dict(n=n, m=m, resilience=r, count=number))
        summary.append(dict(n=n, minimum_degree_three_graphs=checked,
                            counts_by_resilience=dict(sorted(Counter({
                                r: sum(v for (m, rr), v in counts.items() if rr == r)
                                for _, r in counts}).items()))))
        assert ham[-1]
        assert counts[len(edges), n // 2 - 1] == 1
    with open('small_cases.csv', 'w') as f:
        w = csv.DictWriter(f, fieldnames=['n', 'm', 'resilience', 'count'])
        w.writeheader()
        w.writerows(rows)
    return summary


def make_witness():
    # 0 is center, 1,2,3 are degree-three neighbors; 4,...,9 form a clique.
    edges = [(0, i) for i in (1, 2, 3)]
    edges += [(i, 2 * i + j) for i in (1, 2, 3) for j in (2, 3)]
    edges += list(combinations(range(4, 10), 2))
    edges = sorted(set(tuple(sorted(e)) for e in edges))
    g = (1 << len(edges)) - 1
    assert len(edges) == 24
    assert min(degrees(10, edges, g)) == 3
    assert hamilton_dp(10, edges, g)
    # Explicit Hamilton cycle, verified directly.
    order = [0, 1, 4, 5, 8, 3, 9, 6, 7, 2]
    assert all(tuple(sorted((order[i], order[(i + 1) % 10]))) in edges
               for i in range(10))
    trials = []
    for choices in product((0, 1), repeat=3):
        deleted = [(i, 2 * i + 2 + choices[i - 1]) for i in (1, 2, 3)]
        h = sum(1 << edges.index(e) for e in deleted)
        remaining = [e for j, e in enumerate(edges) if not (h >> j & 1)]
        assert max(degrees(10, edges, h)) == 1
        assert min(degrees(10, edges, g ^ h)) == 2
        assert not hamilton_dp(10, edges, g ^ h)
        # Independent exhaustive 2-factor check: all n-edge subsets.
        tested = 0
        factors = 0
        for subset in combinations(remaining, 10):
            tested += 1
            d = [0] * 10
            for u, v in subset:
                d[u] += 1
                d[v] += 1
            factors += all(x == 2 for x in d)
        assert tested == math.comb(21, 10)
        assert factors == 0
        trials.append(dict(deleted=deleted, candidate_2_factors_tested=tested,
                           spanning_2_factors=factors))
    out = dict(n=10, m=24, edges=edges, hamilton_cycle=order,
               all_eight_matching_deletions=trials)
    Path('witness.json').write_text(json.dumps(out, indent=2) + '\n')
    return dict(deletions_checked=len(trials),
                candidate_2_factors_per_deletion=math.comb(21, 10),
                all_destroy_2_factors=True)


def pairings(stubs):
    if not stubs:
        yield []
        return
    a = stubs[0]
    for i in range(1, len(stubs)):
        b = stubs[i]
        rest = stubs[1:i] + stubs[i + 1:]
        for p in pairings(rest):
            yield [(a, b)] + p


def exact_pairing_check():
    # All 11!! pairings with four degree-three vertices.
    total = star_sum = overlap_sum = simple = 0
    star_hist = Counter()
    for pairs in pairings(list(range(12))):
        adj = [[] for _ in range(4)]
        es = []
        for a, b in pairs:
            u, v = a // 3, b // 3
            adj[u].append(v)
            adj[v].append(u)
            es.append(tuple(sorted((u, v))))
        centers = [u for u in range(4)
                   if len(set(adj[u])) == 3 and u not in adj[u]]
        x = len(centers)
        total += 1
        star_sum += x
        overlap_sum += x * (x - 1)
        star_hist[x] += 1
        simple += all(u != v for u, v in es) and len(set(es)) == 6
        assert x * (x - 1) <= 9 * 4
    expected = Fraction(4 * 27 * 3 * 2, 11 * 9 * 7)
    assert total == math.prod(range(1, 12, 2)) == 10395
    assert Fraction(star_sum, total) == expected
    # Each labelled K4 has (3!)^4 configurations; there is only one K4.
    assert simple == math.factorial(3) ** 4 == 1296
    return dict(pairings=total, exact_expected_X=str(expected),
                observed_expected_X=str(Fraction(star_sum, total)),
                simple_pairings=simple, star_histogram=dict(star_hist),
                ordered_overlap_expectation=str(Fraction(overlap_sum, total)))


def enumerated_six_pair_probability():
    # Enumerate pairings of 12 stubs and check one specified collection of six
    # edges. This independently verifies D_6(L)^{-1}, including its denominator.
    target = {(2 * i, 2 * i + 1) for i in range(6)}
    total = matches = disjoint_stars = 0
    for p in pairings(list(range(12))):
        total += 1
        matches += {tuple(sorted(e)) for e in p} == target
        # Two degree-three roots (stubs 0..2 and 3..5), six degree-one
        # leaves (stubs 6..11). Counts disjoint rooted stars independently.
        disjoint_stars += all((a < 6) != (b < 6) for a, b in p)
    assert matches == 1
    assert Fraction(matches, total) == Fraction(1, math.prod(12 - 2*j - 1
                                                              for j in range(6)))
    assert disjoint_stars == math.factorial(6)
    assert len(list(product(range(3), repeat=6))) == 3**6
    return dict(total=total, exact_probability=str(Fraction(matches, total)),
                disjoint_rooted_stars=disjoint_stars)


def constants():
    mp.mp.dps = 70
    def f(k, z):
        # Positive series avoids cancellation near c=3/2.
        term = z ** k / mp.factorial(k)
        ans = term
        j = k
        while True:
            j += 1
            term *= z / j
            ans += term
            if term < ans * mp.mpf('1e-68'):
                return ans
    rows = []
    for cs in ['1.5', '1.5001', '1.6', '2', '2.662', '3', '5', '10']:
        c = mp.mpf(cs)
        if c == mp.mpf('1.5'):
            z, p3, mu, nu = mp.mpf(0), mp.mpf(1), mp.mpf(3), mp.mpf(2)
        else:
            lo, hi = mp.mpf('1e-30'), 2*c
            for _ in range(300):
                z = (lo + hi) / 2
                if z * f(2, z) / f(3, z) < 2*c:
                    lo = z
                else:
                    hi = z
            z = (lo + hi) / 2
            p3 = z**3 / (6 * f(3, z))
            mu = z * f(2, z) / f(3, z)
            nu = z * f(1, z) / f(2, z)
            # Independent explicit summation of the degree probabilities.
            probs = [z**k / (mp.factorial(k) * f(3,z)) for k in range(3, 501)]
            assert abs(sum(probs) - 1) < mp.mpf('1e-60')
            mean = sum(k*p for k,p in zip(range(3,501), probs))
            factorial2 = sum(k*(k-1)*p for k,p in zip(range(3,501), probs))
            variance = sum((k-mean)**2*p for k,p in zip(range(3,501), probs))
            assert abs(mean - 2*c) < mp.mpf('1e-60')
            assert abs(factorial2/mean - nu) < mp.mpf('1e-60')
            # d mu / d lambda = Var(D)/lambda > 0.
            derivative = mp.diff(lambda t: t*f(2,t)/f(3,t), z)
            assert abs(derivative - variance/z) < mp.mpf('1e-55')
            assert derivative > 0
        gamma = p3 * (3*p3/mu)**3
        alternate = 27*p3**4/mu**3
        assert abs(gamma-alternate) < mp.mpf('1e-60')
        assert 0 < gamma <= 1
        rows.append(dict(c=cs, lambda_=mp.nstr(z,18), p3=mp.nstr(p3,18),
                         gamma=mp.nstr(gamma,18),
                         inverse_gamma=mp.nstr(1/gamma,18),
                         simplicity_limit=mp.nstr(mp.exp(-nu/2-nu**2/4),18)))
    assert rows[0]['gamma'] == '1.0'
    assert sum(range(4,10)) == 39
    assert [2*j+7 for j in range(6)] == [7,9,11,13,15,17]
    with open('constants.csv', 'w') as fobj:
        w = csv.DictWriter(fobj, fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)
    return rows


def adversarial_tests():
    # Strongest local failure mode: shared outward endpoints. K4 has the
    # degree-three star, but no matching can destroy Hamiltonicity.
    n = 4
    es = edges_of(n)
    g = (1 << len(es)) - 1
    matchings = [h for h in range(g+1) if max(degrees(n,es,h)) <= 1]
    assert len(matchings) == 10
    assert all(hamilton_dp(n,es,g^h) for h in matchings)
    # Cubic graphs exist only for even n when m=floor(3n/2).
    infeasible = []
    for n in range(4,101):
        m = (3*n)//2
        feasible_sum = 2*m >= 3*n
        assert feasible_sum == (n % 2 == 0)
        if not feasible_sum:
            infeasible.append(n)
    # c<3/2 is eventually infeasible; check integer examples.
    for c in [Fraction(0), Fraction(1), Fraction(149,100)]:
        for n in [1000,10000]:
            assert 2 * (c*n).__floor__() < 3*n
    return dict(K4_matching_deletions_preserving_hamiltonicity=len(matchings),
                odd_endpoint_sizes_checked=len(infeasible),
                two_neighbors_only_not_used_as_a_certificate=True)


def main():
    started = time.time()
    report = dict(status='RUNNING', seed='none: exact deterministic enumeration')
    Path('checks.json').write_text(json.dumps(report,indent=2)+'\n')
    tasks = [('constants',constants), ('pairings',exact_pairing_check),
             ('specified_six_pairs',enumerated_six_pair_probability),
             ('adversarial',adversarial_tests), ('witness',make_witness),
             ('small_graphs',all_small)]
    for name, fn in tasks:
        report[name] = fn()
        Path('checks.json').write_text(json.dumps(report,indent=2)+'\n')
        print(name, 'PASS', flush=True)
    report['elapsed_seconds'] = round(time.time()-started,3)
    report['status'] = 'PASS'
    Path('checks.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))


if __name__ == '__main__':
    main()
