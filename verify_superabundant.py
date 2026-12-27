#!/usr/bin/env python3
"""Numerical supplement to 'Bounds for superabundant numbers not divisible
by a prescribed integer', Sections 4 and 6. Python 3.9+, standard library.

Run: python3 verify_superabundant.py
Save tables, exceptional sets and witnesses: add --output results
No input files or internet connection are needed. Adapted from verify.py:
witnesses are generated here rather than read from a separate data file.
"""
import argparse
from collections import Counter
from csv import writer
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
import math

def check(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


LIMIT = 656997434900151301756800
PRIMES = [r for r in range(2, 1001)
          if all(r % d for d in range(2, math.isqrt(r) + 1))]
TARGETS = list(range(2, 51)) + [81, 759]


def floorlog(x, r):
    """Largest integer e >= 0 with r**e <= x, using integers only."""
    e = 0
    while x >= r:
        x //= r
        e += 1
    return e


def factor(n):
    result = []
    for r in PRIMES:
        e = 0
        while n % r == 0:
            n //= r
            e += 1
        if e:
            result.append((r, e))
        if n == 1:
            break
    if n != 1:
        raise ValueError('Prime list insufficient for the requested input')
    return result


def sigma(n):
    return math.prod((r**(e+1)-1)//(r-1) for r, e in factor(n))


def canonical_numbers(limit):
    """All contiguous-prime, nonincreasing-exponent integers up to limit."""
    def visit(i, previous, n, sig):
        yield n, sig
        if i == len(PRIMES):
            raise ValueError('Prime list insufficient')
        r = PRIMES[i]
        power = sigpower = 1
        for e in range(1, previous + 1):
            power *= r
            sigpower += power
            if n * power > limit:
                break
            yield from visit(i+1, e, n*power, sig*sigpower)
    yield from visit(0, floorlog(limit, 2), 1, 1)


def exceptional_candidates(q, a):
    """A finite superset of all SA integers not divisible by q**a.

    The coverage proof uses Sections 2 and 3 of the manuscript.
    Bounds and floors are evaluated by exact integer powers, not logarithms.
    """
    if q**a > PRIMES[-1]:
        raise ValueError('Enlarge PRIMES before changing the target range')
    yield 1, 1
    for n, sig in [(4, 7), (36, 91)]:
        if n % q**a:
            yield n, sig
    for j, p in enumerate(PRIMES):
        if p >= q**a:
            break
        rs = PRIMES[:j+1]
        caps = [floorlog(p**3-1, r) for r in rs]
        caps[-1] = 1  # The two exceptions were included separately.
        if q <= p:
            for i, r in enumerate(rs):
                if r < q:
                    caps[i] = min(caps[i], floorlog(q**(a+1)-1, r))
                elif r == q:
                    caps[i] = min(caps[i], a-1)
                else:
                    caps[i] = min(caps[i], a-1,
                                  1+floorlog(q**(a-1), r))
        lows = [floorlog(p, r) for r in rs]

        def visit(i, previous, n, sig, chosen):
            if i == len(rs):
                yield n, sig
                return
            r = rs[i]
            for e in range(lows[i], min(previous, caps[i])+1):
                if i and r**e >= 2**(chosen[0]+2):
                    continue
                if any(abs(floorlog(t**k, r)-e) > 1
                       for t, k in zip(rs[:i], chosen)):
                    continue
                yield from visit(i+1, e, n*r**e,
                                 sig*((r**(e+1)-1)//(r-1)), chosen+[e])
        yield from visit(0, caps[0], 1, 1, [])


def H(p):
    return p * math.prod(r**floorlog(p**3-1, r)
                        for r in PRIMES if r < p)


def W(q):
    predecessors = [r for r in PRIMES if r < q]
    return max([1] + ([4] if q > 2 else []) +
               ([36] if q > 3 else []) +
               ([H(predecessors[-1])] if predecessors else []))


def V(q, a, refined=False):
    if a < 2:
        raise ValueError('V is defined for a >= 2')
    E = a-1 if q == 2 else floorlog(q**(a+1)-1, 2)
    result = 1
    for r in PRIMES:
        if r >= q**a:
            break
        if r < q:
            e = floorlog(q**(a+1)-1, r)
        elif r == q:
            e = a-1
        else:
            e = min(a-1, 1+floorlog(q**(a-1), r))
        if refined and r != q:
            e = min(e, E, floorlog(2**(E+2)-1, r))
        result *= r**e
    return result


def small_log_bounds(x):
    """Rational enclosure of log(x) for 1 <= x <= 2.

    Use log(x) = 2 sum z**(2j+1)/(2j+1), z=(x-1)/(x+1).
    The remainder is at most 2*z**97/(97*(1-z*z)).
    """
    x = Fraction(x)
    z = (x-1)/(x+1)
    power, total = z, Fraction(0)
    for j in range(48):
        total += 2*power/(2*j+1)
        power *= z*z
    return total, total + 2*power/(97*(1-z*z))


LOG2 = small_log_bounds(Fraction(2))


@lru_cache(None)
def log_bounds(x):
    x = Fraction(x)
    if x < 1:
        raise ValueError('This routine expects x >= 1')
    j = 0
    while x >= 2:
        x /= 2
        j += 1
    lo, hi = small_log_bounds(x)
    return lo+j*LOG2[0], hi+j*LOG2[1]


@lru_cache(None)
def F_bounds(r, k):
    denominator = sum(r**j for j in range(1, k+1))
    lo, hi = log_bounds(Fraction(denominator+1, denominator))
    lr, hr = log_bounds(Fraction(r))
    return lo/hr, hi/lr


def ca_lower(q, a):
    """The smallest CA maximizer at epsilon=F(q,a).

    All comparisons are certified rational interval comparisons. The known
    equality (r,k)=(q,a) is handled symbolically. An unresolved comparison
    raises an exception rather than being resolved by numerical guessing.
    """
    el, eh = F_bounds(q, a)
    n = 1
    for r in PRIMES:
        k = 1
        while True:
            if (r, k) == (q, a):
                break
            lo, hi = F_bounds(r, k)
            if hi < el:
                break
            if lo <= eh:
                raise ArithmeticError('Increase interval precision')
            k += 1
        e = k-1
        if not e:
            # F(r,1) decreases with r, so all subsequent primes are excluded.
            check(dict(factor(n)).get(q, 0) == a-1, (q, a, n))
            return n
        n *= r**e
    raise ValueError('Prime list insufficient to finish the CA construction')


def texfactor(n):
    return r'\cdot '.join(str(r) if e == 1 else f'{r}^{{{e}}}'
                          for r, e in factor(n)) or '1'


def sweep(bound):
    """Propose witnesses by crossing CA thresholds f(r,k) in descending order.

    Approximate ordering is only a search heuristic. No CA property is
    assumed, and no floating-point comparison certifies a witness.
    """
    events = []
    for r in PRIMES:
        denominator = r
        while denominator <= bound:
            events.append((math.log1p(1 / denominator) / math.log(r), r))
            denominator = r * (denominator + 1)
    m = 1
    for _, r in sorted(events, reverse=True):
        m *= r
        if m >= bound:
            break
        yield m, sigma(m)


def find_witness(n, sig, records, proposals):
    """Find m < n satisfying (6.2), or fail with the unresolved candidate."""
    for source, pool in [('record', records), ('sweep', proposals)]:
        for m, sm in reversed(pool):
            if m < n and sm*n >= sig*m:
                return m, sm, source
    # Replace a prime divisor r by an integer b < r. This may change
    # several exponents at once. Exhaustiveness is not required here.
    for r, _ in reversed(factor(n)):
        for b in range(r-1, 0, -1):
            m = (n // r) * b
            sm = sigma(m)
            if m < n and sm*n >= sig*m:
                return m, sm, 'exchange'
    raise ArithmeticError(f'No witness found for {n}')


def compute():
    rows = sorted(canonical_numbers(LIMIT))
    records = []
    best_n, best_sig = 1, 0
    for n, sig in rows:
        if sig*best_n > best_sig*n:
            records.append((n, sig))
            best_n, best_sig = n, sig
    check(len(rows) == 164620 and len(records) == 147, 'Prefix counts')
    check(records[-1][0] == LIMIT, 'Last record')
    recordset = {n for n, _ in records}

    # Independent direct check of all small integers.
    small_limit = 100000
    divisor_sums = [0]*(small_limit+1)
    for d in range(1, small_limit+1):
        for multiple in range(d, small_limit+1, d):
            divisor_sums[multiple] += d
    small_records = []
    bn, bs = 1, 0
    for n in range(1, small_limit+1):
        if divisor_sums[n]*bn > bs*n:
            small_records.append(n)
            bn, bs = n, divisor_sums[n]
    check(small_records == [n for n, _ in records if n <= small_limit],
          'Direct divisor-sum check')

    prime_powers = sorted({(q, a) for d in TARGETS for q, a in factor(d)})
    covers = {qa: dict(exceptional_candidates(*qa)) for qa in prime_powers}
    proposals = list(sweep(max(max(c) for c in covers.values())))
    exceptions, witnesses, certificates = {}, {}, []
    for (q, a), cover in covers.items():
        good = recordset.intersection(cover)
        check(good == {n for n in recordset if n % (q**a)}, (q, a, 'coverage'))
        for n, sig in cover.items():
            check(n % (q**a) and sig == sigma(n), (q, a, n, 'candidate'))
            if n in good or n in witnesses:
                continue
            m, sm, method = find_witness(n, sig, records, proposals)
            check(0 < m < n and sm == sigma(m) and sm*n >= sig*m,
                  (q, a, n, m, 'invalid witness'))
            witnesses[n] = (sig, m, sm, method)
        exceptions[q, a] = good
        lower = ca_lower(q, a)
        upper = W(q) if a == 1 else max(W(q), V(q, a, True))
        check(lower in good and lower <= max(good) <= upper, (q, a, 'bounds'))
        certificates.append((q, a, len(cover), len(good), max(good), lower, upper))

    table, sets = [], {}
    for d in TARGETS:
        fs = set().union(*(exceptions[q, a] for q, a in factor(d)))
        check(fs == {n for n in recordset if n % d}, (d, 'union'))
        sets[d] = sorted(fs)
        table.append((d, len(fs), max(fs)))
    check(len(covers[3, 4]) == 501, 'Candidate count for 81')
    for d, count, largest in [(9, 12, 1680), (81, 91, LIMIT), (759, 60, 48886437600)]:
        check((d, count, largest) in table, (d, 'example'))
    for q, a, expected in [(3, 2, 120), (3, 4, 2021649740510400), (23, 1, 6983776800)]:
        check(ca_lower(q, a) == expected, (q, a, 'CA lower bound'))
    check(W(23) == 55040281315035579763200000, 'W(23)')
    check(V(3, 4, True) == 14980875251196792767049442300247625456000,
          'Refined bound for 81')
    print(f'Canonical candidates: {len(rows)}; SA records: {len(records)}')
    print('q a candidates |F| M L upper')
    for row in certificates:
        print(*row)
    print('d |F(d)| M(d)')
    for row in table:
        print(*row)
    print('Distinct excluded integers:', len(witnesses),
          dict(Counter(w[-1] for w in witnesses.values())))
    print('Unresolved candidates: 0')
    return table, sets, records, witnesses, certificates


def export(out, table, sets, records, witnesses, certificates):
    out.mkdir(parents=True, exist_ok=True)

    def save(name, header, data):
        with (out / name).open('w', newline='', encoding='utf-8') as f:
            w = writer(f)
            w.writerow(header.split())
            w.writerows(data)

    def plain(n):
        return ' * '.join(f'{q}^{a}' for q, a in factor(n)) or '1'

    save('values_M.csv', 'n0 cardinality_F M_n0 factorization_M',
         ((d, c, m, plain(m)) for d, c, m in table))
    save('exceptions_81.csv', 'SA_index n sigma_n factorization',
         ((i, n, s, texfactor(n)) for i, (n, s) in enumerate(records, 1) if n % 81))
    save('exceptional_sets.csv', 'd n', ((d, n) for d in TARGETS for n in sets[d]))
    save('prime_powers.csv', 'q a candidates cardinality_F M L upper', certificates)
    save('witnesses.csv', 'n sigma_n m sigma_m method',
         ((n, *witnesses[n]) for n in sorted(witnesses)))
    with (out / 'table_M.tex').open('w', encoding='utf-8') as f:
        for d, count, m in table:
            if d <= 50:
                f.write(f'{d} & {count} & {m} ' + r'\\' + '\n')
    with (out / 'table_powers.tex').open('w', encoding='utf-8') as f:
        for q, a, _, _, m, _, _ in certificates:
            if q**a <= 50:
                label = str(q) if a == 1 else f'{q}^{{{a}}}'
                f.write(f'${label}$ & {m} & ${texfactor(m)}$ ' + r'\\' + '\n')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, help='write CSV and LaTeX files here')
    args = parser.parse_args()
    result = compute()
    if args.output is not None:
        export(args.output, *result)
