# The large-exponent argument

Write S = q + ... + q^a, n = M(q^a), p = P(n), with P the largest
prime factor. The target is log n ~ S/a jointly as q^a tends to
infinity. All logarithms are natural.

## 1. Why four intervals suffice

Exchange.lean compares the logarithmic gain of multiplying by distinct
primes with the logarithmic cost of removing distinct prime divisors.
The exponents of removed primes matter. If q r < s, the exchange
n → n q r / s and superabundance imply that the gain at q is less
than cost(s) − gain(r). Since q^a does not divide n, that gain is at
least 1/(S+1). It therefore suffices to make

    p a [cost(s) − gain(r)] ≤ b

for every fixed b > 1, eventually. This gives p a ≤ b(S+1);
aeSeven_verified supplies the needed upper bound on log n. The
lower bound is independent, from the least CA maximizer. Quantitative
and DirectLimits handle the complementary exponent ranges.

## 2. Choosing the auxiliary exponents

Choose 1 < c < b and max(1/2,1/c) < d < 1. Set t = a^(1/3),
i = floor(t²), j = i + floor(c t), T = 2t² and z = 1 + 1/T.
Both scaled differences

    a [1/(i−6) − 1/(j+12)]  and  a [1/i − 1/j]

tend to c. The first is eventually at most b; the second multiplied
by d is eventually at least one. This is indices in Indices.lean.
The bound log p ≥ d a log q in p_lower follows from the CA lower
bound and aeSeven_verified, without assuming the desired upper bound.

## 3. Intervals (open on the left, closed on the right)

| Set | Lower endpoint | Upper endpoint | Primes selected |
| --- | --- | --- | ---: |
| A | ((i−6)p)^(1/i) | ((i−4)p)^(1/i) | i−1 |
| B | p/z | p | 1 |
| C | p | zp | 1 |
| D | ((j+4)p)^(1/j) | ((j+8)p)^(1/j) | j |

Geometry.lean proves q times the upper endpoint of D is at most the
lower endpoint of A. In logarithms this follows from the second
scaled difference, log p ≥ d a log q, and
log(j+8)/j ≤ log(i−6)/i. For the latter comparison the proof uses
j−i ≥ t/4 and log(1+u) ≤ u. All four lower endpoints have logarithm
at least t/10 for large t. Prices.lean checks their widths and counts
against the short-interval theorem with k = 8. This theorem was derived
from MediumPNT in Quantitative.lean.

If all primes in A had valuation below i, adding A and removing B
would contradict superabundance. Likewise adding C and removing D
forces some prime in D to have valuation below j. Thus one may take
s in A with valuation at least i and r in D with valuation below j.
The endpoint bounds give cost(s) ≤ 1/((i−6)p) and
gain(r) ≥ 1/((j+12)p). The first scaled difference now proves the
required gap. See geom_ready, plan_pair and pairs_from_windows.

## 4. Dependency order and the uniform estimate

FinalLimits.lean imports Geometry, not Uniform. It proves WindowInput,
PairInput, Theorem 5.1 and Corollary 5.2. The joint limit has no
condition on relative growth of q and a. The theorem for general d uses
the existing finite-maximum transfer.

Only then does Uniform.lean use the upper limit for M. If a power q^a
is missing from a large SA integer m, then m ≤ M(q^a) and P(m) < q^a.
The PNT lower bound for log m in terms of P(m) implies
P(m) ≤ c S/a for every fixed c > 1, eventually and uniformly. Apply
this to a = v_q(m)+1. The inequalities f(q,a)(S/a) log(q^a) ≤ 1
and log P(m) ≤ log(q^a), together with P log(1+1/P) → 1, yield
AEexponents. The theorem original_transfer_verified reuses this result
in the old transfer lemma as a cross-check. There is no circular
dependency and no additional analytic hypothesis in the final statements.
