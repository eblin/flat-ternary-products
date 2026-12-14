# Prior art for the growth-rate theorem

**Assessment, 2026-12-14.** This search found no earlier statement of the four counts, their common exponential growth rate, or the quantitative truncated estimate. Priority remains open. The strongest distinction is the number of pairs surviving a simultaneous constraint on the first $m$ integer coefficients.

## What would count as a match?

The [definitions](../lean/FlatProducts/Defs.lean) allow ordered pairs of length-$m$ words in $\{-1,0,1\}$, including the zero polynomial and shorter polynomials padded with zeros. $T$ tests the integer product modulo $x^m$, and $F$ tests all $2m-1$ coefficients. $V$ and $B$ additionally require both constant terms to equal $1$.

The [unconditional result](../lean/FlatProducts/Rate.lean) proves the [eventual bound](../lean/FlatProducts/Growth.lean) $T(m)\le 3^m\exp(Cm\log\log m/\log m)$ for some fixed $C$, and all four $m$th-root limits equal $3$. A prior bound of $3^{m+o(m)}$ on $T$ would already imply all four limits by the [elementary inequalities](../lean/FlatProducts/Bounds.lean). Check the remainder separately. For independent uniform ternary words the probability of passing the truncated test is $T(m)/9^m$, so an upper bound of $3^{-m+o(m)}$ on that probability would also suffice.

## A known special case

[Michael Somos, OEIS A244629](https://oeis.org/A244629) (2014) counts ternary series with constant term $1$ whose reciprocal through degree $m-1$ is also ternary. For each such series the reciprocal is unique modulo $x^m$. Thus this is exactly the contribution of output $1$ to $V(m)$. At $m=3$ it accounts for 7 of the 47 pairs. Cite this precedent when introducing the truncated problem. The entry gives no upper bound on the sum over all outputs.

An independent enumeration reproduced the first 18 terms. For each admissible pair of prefixes of length $k$, choose $a_k$ and force $b_k=-a_k-\sum_{i=1}^{k-1}a_i b_{k-i}$. Retain the pair only if $b_k$ is ternary. The construction below gives the entry a lower bound of $3^{\lfloor m/2\rfloor}$.

## Why counting divisors falls short

[Berman and Roth, Theorem 4](https://arxiv.org/pdf/2004.03058) bound the number of monic divisors of a monic polynomial of degree at most $d$ over a fixed finite field by $\exp(O(d/\log d))$. Two observations explain the relevance and limits of this comparison.

- **Full products.** For each fixed nonzero flat product of degree at most $2m-2$, reduction modulo $3$ preserves degrees and distinguishes ternary words. A monic divisor of the reduced product's monic associate and a leading sign determine the first factor. The integer product then determines the second. This gives at most $2\exp(O(m/\log m))$ ordered representations per nonzero output. Summing over candidate outputs allows up to $3^{2m-1}$ choices of output. That estimate alone misses the desired exponential rate.
- **Truncated products.** Even one output can have exponentially many representations. Put $r=\lceil m/2\rceil$ and choose any ternary polynomial $H$ of degree less than $\lfloor m/2\rfloor$, including zero. Then $(1+x^rH)(1-x^rH)=1-x^{2r}H^2\equiv1\pmod{x^m}$. This gives $3^{\lfloor m/2\rfloor}$ distinct ordered normalized pairs. A uniform subexponential bound per output is impossible here.

These deductions are comparisons for this review. Berman and Roth study finite-field factorization.

## Other close results

- **Specific flat factorizations.** [Decker and Moree, Theorems 1–2](https://arxiv.org/pdf/1010.3938) give flatness of all monic divisors of $x^{p^e}-1$ for prime $p$, and all except two complementary divisors of $x^{pq}-1$ for primes $p<q$. These yield pairs with prescribed full product, without counting across arbitrary outputs.
- **Restricted multiples.** [Drungilas, Jankauskas and Šiurys, Theorem 2](https://arxiv.org/pdf/1609.07295) show that any ternary polynomial of degree at most 8 with nonzero constant term dividing a Newman polynomial also divides a Littlewood polynomial. The outputs respectively use digits $\{0,1\}$ with constant 1 and $\{-1,1\}$. The quotient need not be ternary or of bounded length. [Drungilas et al., Theorem 4](https://arxiv.org/pdf/1801.07179) count nine monic Littlewood polynomials of degree at most 12 with Newman multiples after excluding products of cyclotomic polynomials. They count eligible divisors once each.
- **Formal series.** [Cooper, Eichhorn and O’Bryant, Theorem 3.1](https://arxiv.org/pdf/math/0506496) obtain almost sure support density $1/2$ for the reciprocal of a binary series with constant 1 and independent subsequent bits with probabilities bounded away from 0 and 1. The product is fixed at 1 over $\mathbb F_2$, where parity discards the integer coefficient sizes essential to $T$.
- **Newman divisibility.** [Idris and Sac-Épée](https://reference-global.com/article/10.2478/candc-2026-0010) investigate which prescribed integer polynomials divide a Newman polynomial, including a search among examples of small Mahler measure. The existence test leaves the quotient unrestricted.
- **Balanced carries.** [Diaconis and Fulman](https://arxiv.org/abs/1309.5116) study balanced addition. Their paper is titled *Combinatorics of balanced carries*. The [draft bibliography](flat-products.tex) pairs that arXiv identifier with a different title.

## OEIS search

The [OEIS terms download](https://oeis.org/stripped.gz) dated 2026-12-14 contained 402,768 sequence rows. For each file, take the second column in order and search the entire download for six consecutive terms starting at file rows 1, 2, and 3. Match whole comma-delimited integers at any position in an entry. All 12 searches returned zero matches.

| Data | First index | First eight terms used |
| --- | ---: | --- |
| [V](../data/V.txt) | 1 | 1, 7, 47, 293, 1761, 10067, 55353, 293839 |
| [T](../data/T.txt) | 0 | 1, 9, 73, 545, 3785, 24849, 155297, 929553 |
| [F](../data/F.txt) | 1 | 9, 73, 505, 3065, 16561, 82017, 377585, 1623361 |
| [B](../data/B.txt) | 1 | 1, 7, 43, 243, 1193, 5567, 23983, 96783 |

The compressed file had SHA-256 `00f108d0886f7cc24a58e13b780341ea89cf1dd6dc1a51620688e1755c7cb9b7`. The download changes over time. A search of [OEIS names](https://oeis.org/names.gz) also identified [A352502](https://oeis.org/A352502) on balanced addition and [A363959](https://oeis.org/A363959) on maximum factor height. Neither counts admissible pairs. Short entries, supplementary tables, and different normalizations can evade a terms search.

## Literature search record

The [zbMATH Open API](https://api.zbmath.org/v1/document/_search) returned the following results on 2026-12-14. These are raw hit counts before relevance screening. Each response fit on one page of 100 records. The Littlewood query also retrieved unrelated Hall–Littlewood work.

| Search string | Hits |
| --- | ---: |
| `"Borwein polynomials"` | 7 |
| `"Littlewood polynomials" & "products"` | 20 |
| `"factorization" & "Newman polynomials"` | 8 |
| `"polynomials of height 1"` | 4 |
| `"polynomial multiples" & "coefficients"` | 5 |
| `"restricted coefficients" & "factorization"` | 2 |
| `"truncated products" & "polynomials"` | 1 |
| `"ternary polynomials" & "convolution"` | 0 |
| `"products of Littlewood polynomials"` | 0 |
| `"carry-free multiplication"` | 0 |

The web and arXiv searches included these queries.

- `"truncated" "height one" power series products polynomials coefficients -1 0 1 convolution pairs`
- `"truncated products" "Littlewood polynomials" convolution power series height`
- `"carry-free" "balanced ternary" multiplication pairs polynomials`
- `"products of" "Borwein polynomials" factors counting height`
- `Borwein polynomials Littlewood Newman multiples Drungilas arxiv`
- `"number of factorizations" finite fields polynomials arxiv products degree`
- `site:arxiv.org "coefficient convexity" divisors flat`

## Citation tracing

On 2026-12-14, a title screen of the [OpenAlex works index](https://openalex.org/works) covered the records below. The reference column counts linked works. The citing column counts records returned by the `cites:` filter on each ID, with up to 100 results per page. All responses fit on one page.

| Starting record | References | Citing works |
| --- | ---: | ---: |
| [Berman and Roth](https://openalex.org/W3015601126) | 19 | 1 |
| [Decker and Moree](https://openalex.org/W2151427757) | 11 | 5 |
| [Drungilas, Jankauskas and Šiurys](https://openalex.org/W2579880299) | 18 | 20 |
| [Drungilas et al.](https://openalex.org/W2784405918) | 14 | 5 |

After deduplication within each direction, the screen covered 52 references and 29 citing records. Three reference IDs required individual lookups. The Borwein paper's displayed citation count was 21, while the citing query returned 20. These numbers describe index coverage, including some irrelevant links. Only selected papers received a closer reading.

- **Prescribed factors.** [Mossinghoff](https://doi.org/10.1112/S1461157000000474) searches for restricted-coefficient multiples with prescribed factors. [El Otmani, Idris and Sac-Épée](https://arxiv.org/abs/2611.18323) study minimum degrees for multiples of powers of Lehmer's polynomial. [Idris and Sac-Épée](https://arxiv.org/abs/2607.15520) study existence of Newman and Littlewood multiples. None of these tasks requires counting all bounded ternary cofactors.
- **Nonnegative factors.** [Ghidelli](https://arxiv.org/abs/2209.09843) studies rigidity of nonnegative real factors of a binary polynomial. Negative coefficients change the question. For example, $(1+x)(1-x+x^2)=1+x^3$. [Ezerman, Meyer and Solé, Proposition 1](https://arxiv.org/pdf/1210.7593) relate carry-free decimal multiplication to a full convolution bounded by nine. Their digits are unsigned, and their equivalence alone gives no asymptotic for signed pairs.

## Equivalent formulations

These comparisons follow from the definitions. They are outside the current Lean proof.

**Aperiodic cross-correlation.** Reverse the second word, setting $g_j=b_{m-1-j}$, and extend both words by zero. With [Katz's convention, pp. 2–3](https://arxiv.org/pdf/1806.04707), $C_{a,g}(s)=\sum_j a_{j+s}g_j=c_{m-1+s}$. Thus $T$ counts pairs with absolute correlation at most one at every nonpositive shift. $F$ imposes that bound at every shift. A construction of a low-correlation family or a mean-square estimate for typical pairs does not bound the total number of exceptional pairs. The search included `"random power series" "product"`, `"small ball" "convolution" random polynomials`, and `"aperiodic crosscorrelation" "ternary"`.

**Small-ball probabilities.** Fix $a$ and let $L_a$ be the lower triangular Toeplitz matrix with entries $a_{i-j}$ below and on the diagonal. Then the event is $\|L_a b\|_\infty\le1$, which implies $\|L_a b\|_2\le\sqrt m$. [Rudelson and Vershynin, Theorem 1.5](https://arxiv.org/pdf/1402.4492) bound concentration for a fixed linear image using the integer part of $\|L_a\|_{\rm HS}^2/\|L_a\|_{\rm op}^2$. For the all-ones word the numerator is $m(m+1)/2$. Testing the operator on the normalized all-ones vector gives a squared norm of $(m+1)(2m+1)/6$, so the ratio is at most $3m/(2m+1)$. This application yields no growing exponent uniformly in $a$. An argument averaging over the first input would still be needed. [Meka, Nguyen and Vu](https://arxiv.org/abs/1507.00829) treat scalar polynomial anti-concentration. Applying a scalar estimate separately at each index cannot justify multiplying the probabilities of dependent tests.

**Terminology.** In [Balister et al.](https://arxiv.org/abs/1907.09464), flatness concerns the size of a Littlewood polynomial on the unit circle. Here it means coefficient height at most one. Use both terms explicitly in the paper so that readers can distinguish these problems.

**Monic inputs of exact degree.** Let $D_m$ denote the truncated count with both leading coefficients fixed at $+1$ in degree $m-1$ and arbitrary constants. This is local notation, separate from the circular count in the unified draft. Then
$$
4D_m\le T(m)\le14D_m.
$$
For $m\ge2$, fix both prefixes of length $m-1$ passing all previous tests. The two last digits $u,v$ must satisfy $|b_0u+a_0v+s|\le1$ for a fixed integer $s$. The following entries count all valid choices and, after the comma, those with both digits nonzero. Independent sign changes of the digits remove the signs of the nonzero constants.

| Number of nonzero constants | Absolute offset 0 | 1 | 2 | 3 |
| --- | --- | --- | --- | --- |
| 2 | 7, 2 | 6, 3 | 3, 1 | 1, 1 |
| 1 | 9, 4 | 6, 2 | 3, 2 | 0, 0 |
| 0 | 9, 4 | 9, 4 | 0, 0 | 0, 0 |

Larger offsets give no choices. At least $2/7$ of all valid choices have both digits nonzero. Flipping whole factors independently partitions these pairs into four equal classes, giving the inequalities. For $m=1$, $D_1=1$ and $T(1)=9$. Reversing both words identifies the analogous full monic count with $B(m)$. In the truncated case, reversal exchanges the two halves of the convolution, so $D_m$ can differ from $V(m)$.

**Normalization at the constant term.** For $m\ge1$,
$$
T(m)=(3+2m)3^{m-1}+4\sum_{s=0}^{m-1}(s+1)3^sV(m-s).
$$
The zero output comes from a zero first word or a first nonzero index $i$ in that word with the second word divisible by $x^{m-i}$. This contributes $3^m+\sum_{i<m}2\cdot3^{m-1-i}3^i$. Otherwise the two first nonzero indices sum to $s<m$. Remove their leading zeros, normalize signs, and retain $m-s$ digits of each word. The remaining $s$ digits are free. For full products the same removal and padding give
$$
4B(m)\le F(m)-(2\cdot3^m-1)\le4m^2 B(m).
$$
Thus bounds at the target exponential scale transfer within each pair of conventions, since polynomial losses fit inside the remainder. A full-product upper bound alone does not give the truncated upper bound.

## Additional sequence checks

Using the same OEIS snapshot, a second search tested three six-term windows from the first eight terms of each of ten variants. None of the 30 windows matched.

- The monic exact-degree counts $D_m$ start with $1,7,53,379,2535,16067,97163,564455$.
- The counts with both constants $+1$ and both last digits nonzero start with $1,2,16,110,682,3982,22150,118978$ for truncated products and $1,2,12,72,314,1454,5808,22176$ for full products.
- The seven other variants were $4V$, $4B$, $(V+1)/2$, $(B+1)/2$, $(T-2\cdot3^m+1)/4$, $(F-2\cdot3^m+1)/4$, and $B(m)-B(m-1)$ with $B(0)=0$. The unordered normalized counts use the fact that the only valid diagonal pair is $(1,1)$, since a first nonconstant nonzero digit would double in the square.

For the three enumerated variants, extend both words one digit at a time, discarding prefixes as soon as the new coefficient fails. For $D_m$, force the two final digits to $+1$. For the other two, start with constants $+1$ and check the last digits and any required tail coefficients. Counts through $m=8$ agreed with the stored $V,B$ totals before the final-digit filter. The normalization identity agrees with the stored $T$ through $m=17$, and the full inequalities hold through $m=14$.

## Remaining checks

- Ask a specialist to review the closest comparisons, especially the reciprocal sequence and the one-sided correlation formulation. Search MathSciNet through a subscribing institution. The public search page was reachable, but no MathSciNet result set was verified.
- Check references beyond the indexed links and repeat the literature search just before release. An exact-degree or normalized result can subsume the estimate even under a different name.
- Describe the theorem directly. The searches support a comparison with prior work but cannot establish priority.
