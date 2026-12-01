#!/usr/bin/env python3
"""Independent this paper checks. No imports or execution of this paper's programs.

Run: python3 independent_audit.py > independent_audit.txt
Requires mpmath. Uses exact integer enumeration, a direct 2-factor constraint
solver, and integer-weight sampling of the exact conditioned graph model.
Sampling checks are diagnostics; the referee report supplies the proof audit.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from pathlib import Path
import hashlib
import json
import math
import random
import time
import mpmath as mp

ROOT = Path(__file__).resolve().parent
SEED = 2870419


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def factor_exists(n, edges):
    """Solve binary edge constraints sum_{e containing v} x_e=2 directly.

    This does not use Hamiltonicity DP or a matching/incidence reduction.
    Propagate forced 0/1 edges; branch on a remaining edge if necessary.
    """
    es = tuple(sorted(edges))
    incident = [tuple(j for j, e in enumerate(es) if v in e) for v in range(n)]

    def solve(state):
        while True:
            changed = False
            for ids in incident:
                selected = sum(state[j] == 1 for j in ids)
                undecided = [j for j in ids if state[j] == -1]
                if selected > 2 or selected + len(undecided) < 2:
                    return False
                value = 0 if selected == 2 else 1 if selected + len(undecided) == 2 else None
                if value is not None:
                    for j in undecided:
                        state[j] = value
                        changed = True
            if not changed:
                break
        if -1 not in state:
            return True
        # Prefer a vertex with few undecided incident edges.
        options = [[j for j in ids if state[j] == -1] for ids in incident]
        j = min((x for x in options if x), key=len)[0]
        for value in (1, 0):
            child = state.copy()
            child[j] = value
            if solve(child):
                return True
        return False

    return solve([-1] * len(es))


def adjacency(n, es):
    adj = [set() for _ in range(n)]
    for u, v in es:
        adj[u].add(v)
        adj[v].add(u)
    return adj


def clean_centers(n, es):
    adj = adjacency(n, es)
    found = []
    for v in range(n):
        us = sorted(adj[v])
        if len(us) != 3 or any(len(adj[u]) != 3 for u in us):
            continue
        outer = [sorted(adj[u] - {v}) for u in us]
        vertices = [v] + us + [x for pair in outer for x in pair]
        if len(set(vertices)) == 10:
            found.append((v, us, outer))
    return found


def check_deletion(n, es, deleted):
    touched = [x for e in deleted for x in e]
    require(len(deleted) == 3 and len(set(touched)) == 6, 'not a three-edge matching')
    require(set(deleted) <= set(es), 'deleted nonexistent edge')
    kept = set(es) - set(deleted)
    require(min(map(len, adjacency(n, kept))) >= 2, 'minimum degree lost')
    require(not factor_exists(n, kept), 'a 2-factor survived the gadget deletion')


def exhaustive_graphs():
    rows = []
    solver_checked = 0
    for n in (4, 5, 6):
        es = list(combinations(range(n), 2))
        emask = {e: 1 << j for j, e in enumerate(es)}
        factors = []
        for ids in combinations(range(len(es)), n):
            ds = Counter(x for j in ids for x in es[j])
            if len(ds) == n and all(d == 2 for d in ds.values()):
                factors.append(sum(1 << j for j in ids))
        cycles = []
        for p in permutations(range(1, n)):
            if p[0] > p[-1]:
                continue
            order = (0,) + p
            cycles.append(sum(emask[tuple(sorted((order[i], order[(i+1) % n])))]
                              for i in range(n)))
        # Enumerate matchings of the COMPLETE graph, including empty matching.
        matchings = []
        for k in range(n // 2 + 1):
            for ids in combinations(range(len(es)), k):
                if len({x for j in ids for x in es[j]}) == 2*k:
                    matchings.append(sum(1 << j for j in ids))
        count = zero = cubic_star = naive_counterexamples = 0
        for mask in range(1 << len(es)):
            kept = [e for j, e in enumerate(es) if mask >> j & 1]
            direct_factor = any(mask & f == f for f in factors)
            require(factor_exists(n, kept) == direct_factor, '2-factor solver disagreement')
            solver_checked += 1
            adj = adjacency(n, kept)
            if min(map(len, adj)) < 3:
                continue
            count += 1
            require(any(mask & f == f for f in cycles), 'small graph not Hamiltonian')
            bad_matching = any(mask & h == h and not any((mask ^ h) & f == f for f in cycles)
                               for h in matchings)
            zero += bad_matching
            star = any(len(adj[v]) == 3 and all(len(adj[u]) == 3 for u in adj[v])
                       for v in range(n))
            cubic_star += star
            naive_counterexamples += star and not bad_matching
        require((count, zero) == {4: (1, 0), 5: (26, 15), 6: (1858, 1302)}[n],
                'small integer-resilience count disagreement')
        rows.append(dict(n=n, graphs_min_degree_3=count, zero_resilience=zero,
                         degree3_stars=cubic_star,
                         degree3_star_but_all_matching_deletions_Hamiltonian=naive_counterexamples,
                         complete_graph_matchings=len(matchings), two_factor_masks=len(factors)))
    return dict(all_simple_graph_solver_comparisons=solver_checked, rows=rows)


def gadget_tests(rng):
    base = {(0, i) for i in (1, 2, 3)}
    base |= {(i, x) for i, pair in enumerate(((4, 5), (6, 7), (8, 9)), 1) for x in pair}
    outer_edges = list(combinations(range(4, 10), 2))
    variants = [set(outer_edges)]
    for _ in range(120):
        # A six-cycle ensures every outward endpoint has degree at least three.
        extra = {tuple(sorted((i, 4 + (i-3) % 6))) for i in range(4, 10)}
        extra |= {e for e in outer_edges if rng.random() < 0.45}
        variants.append(extra)
    deletions = 0
    for extra in variants:
        es = base | extra
        require(min(map(len, adjacency(10, es))) >= 3, 'bad witness')
        require(factor_exists(10, es), 'starting witness lacks a 2-factor')
        require(any(v == 0 for v, _, _ in clean_centers(10, es)), 'missing clean root')
        for chosen in product((4, 5), (6, 7), (8, 9)):
            check_deletion(10, es, {(i, x) for i, x in enumerate(chosen, 1)})
            deletions += 1
    return dict(graph_variants=len(variants), matching_deletions=deletions,
                K4_is_counterexample_to_unqualified_star_shortcut=True)


def excess_law(lam):
    # Weight of D=3+j relative to D=3. Positive recurrence avoids cancellation.
    weights = [mp.mpf(1)]
    for j in range(1, 2000):
        weights.append(weights[-1] * lam / (j + 3))
        if j > lam + 30 and weights[-1] < mp.fsum(weights) * mp.mpf('1e-90'):
            break
    z = mp.fsum(weights)
    ps = [w/z for w in weights]
    mean = mp.fsum((j+3)*p for j, p in enumerate(ps))
    factorial2 = mp.fsum((j+3)*(j+2)*p for j, p in enumerate(ps))
    variance = mp.fsum((j+3-mean)**2*p for j, p in enumerate(ps))
    return ps, mean, factorial2, variance


def numerical_constants():
    mp.mp.dps = 100
    rows = []
    for cs in ('1.5', '1.500000000001', '1.5001', '1.6', '2', '2.662', '3', '5', '10', '25'):
        target = 2*mp.mpf(cs)
        if target == 3:
            lam, p3, nu, gamma = mp.mpf(0), mp.mpf(1), mp.mpf(2), mp.mpf(1)
        else:
            lo, hi = mp.mpf(0), target
            for _ in range(340):
                mid = (lo+hi)/2
                if excess_law(mid)[1] < target:
                    lo = mid
                else:
                    hi = mid
            lam = (lo+hi)/2
            ps, mean, f2moment, var = excess_law(lam)
            # Separate exponential generating-function evaluation of paper formulas.
            f1 = mp.expm1(lam)
            f2 = f1 - lam
            f3 = f2 - lam**2/2
            require(abs(mean-target) < mp.mpf('1e-80'), 'incorrect mean root')
            require(abs(lam*f2/f3-target) < mp.mpf('1e-65'), 'paper mean formula')
            p3 = ps[0]
            require(abs(p3-lam**3/(6*f3)) < mp.mpf('1e-65'), 'paper p3 formula')
            nu = f2moment/mean
            require(abs(nu-lam*f1/f2) < mp.mpf('1e-65'), 'paper nu formula')
            deriv = mp.diff(lambda x: excess_law(x)[1], lam)
            require(deriv > 0 and abs(deriv-var/lam) < mp.mpf('1e-70'), 'mean derivative')
            gamma = 27*p3**4/target**3
            # Root probability times three size-biased neighbour probabilities.
            require(abs(gamma-p3*(3*p3/target)**3) < mp.mpf('1e-90'), 'gamma prefactor')
        simple = mp.exp(-nu/2-nu**2/4)
        rows.append({k: mp.nstr(v, 23) for k, v in
                     dict(c=mp.mpf(cs), lambda_=lam, p3=p3, nu=nu, gamma=gamma,
                          simplicity_limit=simple).items()})
    require(rows[0]['gamma'] == '1.0', 'cubic gamma')
    return rows


def all_pairings(pool):
    if not pool:
        yield ()
        return
    a, rest = pool[0], pool[1:]
    for j, b in enumerate(rest):
        for tail in all_pairings(rest[:j] + rest[j+1:]):
            yield ((a, b),) + tail


def pairing_stats(ds, pairs):
    owner = [v for v, d in enumerate(ds) for _ in range(d)]
    nbr = [[] for _ in ds]
    es = []
    for a, b in pairs:
        u, v = owner[a], owner[b]
        nbr[u].append(v)
        nbr[v].append(u)
        es.append(tuple(sorted((u, v))))
    stars = [v for v, d in enumerate(ds) if d == 3 and v not in nbr[v]
             and len(set(nbr[v])) == 3 and all(ds[u] == 3 for u in nbr[v])]
    sets = [{v, *nbr[v]} for v in stars]
    disjoint = sum(a.isdisjoint(b) for i, a in enumerate(sets) for j, b in enumerate(sets) if i != j)
    require(len(stars)*(len(stars)-1)-disjoint <= 9*len(stars), 'star overlap bound')
    simple = all(u != v for u, v in es) and len(set(es)) == len(es)
    return len(stars), disjoint, simple, es


def falling(a, k):
    return math.prod(range(a-k+1, a+1)) if a >= k else 0


def theoretical_moments(ds):
    n3, length = ds.count(3), sum(ds)
    ex = Fraction(27*falling(n3, 4), math.prod(length-2*j-1 for j in range(3)))
    b = Fraction(729*falling(n3, 8), math.prod(length-2*j-1 for j in range(6)))
    return ex, b


def pairing_tests(rng):
    rows = []
    for ds in ([3]*4, [3]*4+[1]*2):
        total = sx = sb = simple = 0
        for pairs in all_pairings(tuple(range(sum(ds)))):
            x, b, s, _ = pairing_stats(ds, pairs)
            total += 1
            sx += x
            sb += b
            simple += s
        ex, b = theoretical_moments(ds)
        require(Fraction(sx, total) == ex, 'exact first moment')
        require(Fraction(sb, total) == b, 'exact disjoint contribution')
        if ds == [3]*4:
            require(simple == math.factorial(3)**4, 'K4 pairing multiplicity')
        rows.append(dict(degrees=ds, pairings=total, EX=str(ex), B=str(b), simple=simple))
    sampled = []
    for ds in ([3]*100, [3]*70+[4]*30, [3]*40+[5]*60):
        xs, bs, ss = [], [], []
        pool = list(range(sum(ds)))
        for _ in range(4000):
            rng.shuffle(pool)
            x, b, s, _ = pairing_stats(ds, zip(pool[::2], pool[1::2]))
            xs.append(x)
            bs.append(b)
            ss.append(s)
        ex, b = theoretical_moments(ds)
        def stats(values, exact):
            mean = sum(values)/len(values)
            se = math.sqrt(sum((x-mean)**2 for x in values)/(len(values)-1)/len(values))
            # Loose reproducible smoke check; never used as a theorem proof.
            require(abs(mean-float(exact)) <= 8*se+0.02, 'sampled pairing moment outlier')
            return dict(empirical=mean, exact=float(exact), standard_error=se)
        sampled.append(dict(n=len(ds), L=sum(ds), X=stats(xs, ex), B=stats(bs, b),
                            empirical_simplicity=sum(ss)/len(ss)))
    return dict(exhaustive=rows, sampled=sampled)


class ExactConditionedSampler:
    """W[v,t] counts allocations of 3v+t labelled positions to v boxes, >=3 each.

    W[v,t]=sum_j binom(3v+t,3+j) W[v-1,t-j]. Degree-vector probability
    telescopes to L!/(W[n,E] product d_i!), exactly the sum-conditioned
    truncated Poisson law. Pair uniformly; reject nonsimple outcomes.
    """
    def __init__(self, n, m):
        self.n, self.m, self.extra = n, m, 2*m-3*n
        require(self.extra >= 0, 'empty conditioned model')
        self.w = [[0]*(self.extra+1) for _ in range(n+1)]
        self.w[0][0] = 1
        for v in range(1, n+1):
            for t in range(self.extra+1):
                self.w[v][t] = sum(math.comb(3*v+t, 3+j)*self.w[v-1][t-j]
                                   for j in range(t+1))

    def sample_degrees(self, rng):
        ds, t = [], self.extra
        for v in range(self.n, 0, -1):
            ticket = rng.randrange(self.w[v][t])
            for j in range(t+1):
                weight = math.comb(3*v+t, 3+j)*self.w[v-1][t-j]
                if ticket < weight:
                    ds.append(3+j)
                    t -= j
                    break
                ticket -= weight
        require(sum(ds) == 2*self.m and min(ds) >= 3, 'degree sampling failed')
        return ds

    def simple(self, rng):
        attempts = 0
        while True:
            attempts += 1
            ds = self.sample_degrees(rng)
            pool = list(range(2*self.m))
            rng.shuffle(pool)
            _, _, simple, es = pairing_stats(ds, zip(pool[::2], pool[1::2]))
            if simple:
                return ds, set(es), attempts


def conditioned_tests(rng):
    # Verify exact telescoping weights on all degree vectors for n=6,m=10.
    sampler = ExactConditionedSampler(6, 10)
    weight_sum = 0
    vectors = 0
    for ds in product(range(3, 6), repeat=6):
        if sum(ds) != 20:
            continue
        t, weight = 2, Fraction(1)
        for v, d in zip(range(6, 0, -1), ds):
            j = d-3
            weight *= Fraction(math.comb(3*v+t, d)*sampler.w[v-1][t-j], sampler.w[v][t])
            t -= j
        expected = Fraction(math.factorial(20), sampler.w[6][2]*math.prod(math.factorial(d) for d in ds))
        require(weight == expected, 'sum-conditioned law differs')
        weight_sum += weight
        vectors += 1
    require(weight_sum == 1, 'degree law not normalized')
    # Exact finite simple probability and a check against rejection sampling.
    all_edges = list(combinations(range(6), 2))
    graph_count = sum(min(map(len, adjacency(6, es))) >= 3
                      for es in combinations(all_edges, 10))
    per_graph_probability = Fraction(math.factorial(20),
        sampler.w[6][2] * math.prod(range(1, 20, 2)))
    exact_simple = graph_count * per_graph_probability
    require(graph_count == 537 and 0 < exact_simple < 1, 'finite simple probability')
    accepted = 0
    for _ in range(8000):
        ds = sampler.sample_degrees(rng)
        pool = list(range(20))
        rng.shuffle(pool)
        accepted += pairing_stats(ds, zip(pool[::2], pool[1::2]))[2]
    sd = math.sqrt(float(exact_simple)*(1-float(exact_simple))/8000)
    require(abs(accepted/8000-float(exact_simple)) < 8*sd, 'finite rejection frequency')
    rows = []
    deletions = 0
    for n, m, repetitions in ((10, 15, 80), (40, 60, 80), (100, 150, 80),
                              (40, 64, 80), (80, 136, 80), (80, 160, 80)):
        s = ExactConditionedSampler(n, m)
        attempts = with_clean = total_clean = 0
        for _ in range(repetitions):
            ds, es, tries = s.simple(rng)
            attempts += tries
            require(len(es) == m and len(ds) == n, 'wrong sample model')
            centers = clean_centers(n, es)
            with_clean += bool(centers)
            total_clean += len(centers)
            if centers:
                _, us, outer = centers[0]
                deleted = {tuple(sorted((u, pair[0]))) for u, pair in zip(us, outer)}
                check_deletion(n, es, deleted)
                deletions += 1
        rows.append(dict(n=n, m=m, samples=repetitions, pairing_attempts=attempts,
                         empirical_simplicity=repetitions/attempts,
                         samples_with_clean_center=with_clean,
                         mean_clean_centers=total_clean/repetitions))
    return dict(exact_degree_vectors=vectors,
                finite_uniformity=dict(n=6, m=10, simple_graphs=graph_count,
                    per_graph_probability_before_simplicity=str(per_graph_probability),
                    exact_simplicity_probability=str(exact_simple),
                    sampled_simplicity_probability=accepted/8000, trials=8000),
                uniform_simple_samples=rows,
                sampled_matching_obstructions_checked=deletions,
                odd_cubic_model_empty=all(2*((3*n)//2) < 3*n for n in range(5, 100, 2)))


def source_integrity():
    return dict(standalone=True)


def main():
    rng = random.Random(SEED)
    start = time.monotonic()
    print('Independent audit; seed =', SEED, flush=True)
    print('Finite checks and samples do not prove an asymptotic theorem.', flush=True)
    report = {'seed': SEED}
    for name, fn in [('constants', numerical_constants),
                     ('all_small_graphs', exhaustive_graphs),
                     ('gadget', lambda: gadget_tests(rng)),
                     ('pairings', lambda: pairing_tests(rng)),
                     ('exact_conditioned_model', lambda: conditioned_tests(rng))]:
        result = fn()
        report[name] = result
        print(name, 'PASS', json.dumps(result, sort_keys=True), flush=True)
    report['status'] = 'PASS'
    report['elapsed_seconds'] = round(time.monotonic()-start, 3)
    (ROOT/'independent_audit_report.json').write_text(json.dumps(report, indent=2)+'\n')
    print('ALL CHECKS PASS; seconds =', report['elapsed_seconds'], flush=True)


if __name__ == '__main__':
    main()
