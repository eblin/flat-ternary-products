# Flat Ternary Polynomial Products (Lean 4)

A self-contained, zero-`sorry`, axiom-audited **Lean 4.28.0** formalization of the exponential growth rate of flat ternary polynomial products, accompanying the 5-page manuscript archived at Zenodo ([doi:10.5281/zenodo.25212777](https://doi.org/10.5281/zenodo.25212777)).

- **Author:** Eblin Lopez ([eblin@eblin.dev](mailto:eblin@eblin.dev), ORCID [0009-0007-5799-9512](https://orcid.org/0009-0007-5799-9512))
- **Preprint DOI:** [10.5281/zenodo.25212777](https://doi.org/10.5281/zenodo.25212777)
- **Novelty status:** Open / unconfirmed by a domain specialist. Prior-art searches across OEIS, zbMATH Open, OpenAlex, and arXiv are documented in `paper/novelty-review.md`; pointers to related or subsuming work are very welcome.

## Main result

Fix $M \ge 1$ and call a polynomial *flat* (coefficient height $\le 1$) if all its coefficients lie in $\{-1, 0, 1\}$. Among the $9^M$ ordered pairs $(A, B)$ of flat polynomials of degree $< M$:

- $T(M)$: pairs whose first $M$ integer product coefficients $c_0, \ldots, c_{M-1}$ lie in $\{-1,0,1\}$;
- $V(M)$: same with $a_0 = b_0 = 1$;
- $F(M)$: pairs whose full product ($c_0, \ldots, c_{2M-2}$) lies in $\{-1,0,1\}$;
- $B(M)$: same with $a_0 = b_0 = 1$.

The Lean development proves unconditionally:

1. **Quantitative truncated upper bound** (`FlatProducts.truncated_estimate` in `lean/FlatProducts/Rate.lean`):
   $$T(M) \le 3^M \exp\!\left(O\!\left(\frac{M \log\log M}{\log M}\right)\right).$$
2. **Common exponential growth rate** (`FlatProducts.growth_three` in `lean/FlatProducts/Rate.lean`):
   $$\lim_{M \to \infty} N(M)^{1/M} = 3 \quad \text{for every } N \in \{T, V, F, B\}.$$
3. **Minimum partner bound and $M = 8$ non-uniqueness counterexample** (`FlatProducts.minimum_partners` in `lean/FlatProducts/MinPartners.lean` and `FlatProducts.nonunique_minimum` in `lean/FlatProducts/Nonunique.lean`): every unit flat word of length $M \ge 3$ has at least $3$ truncated flat partners, and at $M = 8$ the minimizer is not unique even up to $x \mapsto -x$.

## Verify in Lean 4

Requires `elan` / Lean `v4.28.0` (pinned in `lean/lean-toolchain` and `lean/lake-manifest.json`):

```bash
cd lean
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

`lean/CheckAxioms.lean` prints the axioms of every headline theorem and enforces via `run_cmd` that **every** declaration in the `FlatProducts` namespace depends only on the three standard Lean axioms: `propext`, `Classical.choice`, and `Quot.sound` (zero `sorry`).

## Key files to inspect first

- `lean/FlatProducts/Defs.lean` (39 lines): definitions of `Digit`, `Word`, `conv`, `truncFlat`, `fullFlat`, `T`, `V`, `F`, `B`, and `partners`.
- `lean/FlatProducts/Rate.lean` (47 lines): unconditional main theorems `truncated_estimate` and `growth_three`.
- `lean/FlatProducts/Nonunique.lean`: Lean-verified $M = 8$ counterexample (`nonunique_minimum`).
- `lean/CheckAxioms.lean`: automated axiom allowlist audit.
- `paper/growth-rate.tex`: 5-page LaTeX manuscript mapping each proof step to its Lean declaration.
- `paper/novelty-review.md`: prior-art search record (OEIS, zbMATH Open, OpenAlex) and equivalent formulations.

## AI assistance disclosure

As detailed in `paper/growth-rate.tex`, this proof and Lean formalization were developed with frontier AI models (GPT-6.2 Astra, GPT-6.3 Astra, Claude Opus 5.5, Claude Fable 5.2, and Gemini 4 Neon) under human direction, with every formal claim machine-checked in Lean 4.28 against the standard axioms.

## Licenses

- **Lean 4 code and repository files:** [Apache License 2.0](LICENSE)
- **Manuscript (`paper/growth-rate.tex` and Zenodo PDF):** [CC-BY-4.0](https://creativecommons.org/licenses/by/4.0/)
