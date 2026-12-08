# Erdős Problem 617: Lean results on balanced colourings

Joint work of **MELBKIMT** and **Claude** (Anthropic).

[Erdős Problem #617](https://www.erdosproblems.com/617) (Erdős–Gyárfás, 1999) asks whether, for
every `r ≥ 3`, every `r`-colouring of the edges of `K_{r²+1}` has `r + 1` vertices whose induced
edges miss some colour. Equivalently: there is no colouring of `E(K_{r²+1})` into classes
`G_1, …, G_r` with independence number `α(G_k) ≤ r` for every `k` (a *balanced colouring*).
Affine planes give balanced colourings of `K_{r²}`, so `r² + 1` would be sharp.

Status as far as we know: proved for `r ≤ 10` (in Lean, by Cameron-Lyons); claimed for
`r = 11, 12` (computer-assisted) and for `r ≥ 2^143` (Lean, Sneiderman with GPT-6.2 Astra).
The general case is open.

## Main formal result

**Theorem 1** (`ErdosGyarfas.thm1_balanced_le`). If `r ≥ 2` and `c : Sym2 V → Fin r` colours the
pairs of a finite set `V` so that every `(r+1)`-subset sees all `r` colours, then
`|V| ≤ r² + ⌊r/2⌋`.

```lean
theorem thm1_balanced_le {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (hr : 2 ≤ r)
    (c : Sym2 V → Fin r) (h : ¬ HasMissing r c) : Fintype.card V ≤ r ^ 2 + r / 2
```

Here `HasMissing r c` says that some `(r+1)`-set misses some colour, exactly as in the
conclusion of the [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/617.lean).
The proof depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

* The bound is attained for `r = 2`: the pentagon colouring of `K_5` (`thm1_tight_two`).
* Method: Füredi's stability theorem is applied to the complement of every colour class. A part of
  size `r + b` must contain at least `b` edges of every other colour. Summing over all colours
  gives the bound. This is the sparsest-colour budget argument of Sneiderman's large-`r` notes,
  run at `N = r² + t` instead of `r² + 1`. As far as we know, the general-`N` bound had not been
  stated before. It is the best explicit bound we know on the order of a balanced `r`-colouring
  for `13 ≤ r < 2^143`; asymptotically Alon–Erdős–Gunderson–Molloy give `(1 + o(1)) r²`.
* At `N = r² + 1` the same count gives only a per-colour excess of `r − 1`. That is far from what
  the conjecture needs, so Theorem 1 is not progress on Problem 617 itself.

### Reusable lemmas in the same file

| Lean name | Content |
| --- | --- |
| `furedi` | **Füredi's stability theorem** (ordered-pair form, not in Mathlib): a `K_{p+1}`-free graph `G` on a finite set has a partition `f` into `p` parts with `#(adjacent pairs) + #(adjacent pairs inside parts) ≤ #(pairs in different parts)`. |
| `colour_stability` | The same for the complement of a colour class with no independent `(r+1)`-set. |
| `not_hasMissing_restrict` | Balancedness passes to restrictions. |
| `exists_free_subset` | The `n − e` lemma in colour form. |
| `missOn_ge`, `missIn_ge_general` | A set of `r + b` vertices contains `≥ (r − 1) b` pairs not of colour `k`, and the summed form over a partition. |
| `colorCount_lower` | A per-colour lower bound valid for every number of vertices. |

## Partial results (pen and paper)

[`docs/partial-results.md`](docs/partial-results.md) collects tools for the sparsest colour class of
a hypothetical counterexample: an alteration lemma, a switching lemma, and exclusion results for
spread and concentrated defects. Each item was re-derived by an independent adversarial review,
but none is formalized or peer-reviewed. Each is labelled with its status there.

## Build

```sh
lake exe cache get
lake build
```

Tested with Lean `v4.33.1` and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. To see the
axioms, add `#print axioms ErdosGyarfas.thm1_balanced_le` to a file that imports
`Erdos617Balanced`.

## Credits and references

* P. Erdős and A. Gyárfás, *Split and balanced colorings of complete graphs*, Discrete Math. 200
  (1999), 79–86.
* T. F. Bloom, Erdős Problem #617, https://www.erdosproblems.com/617.
* Z. Füredi, *A proof of the stability of extremal graphs, Simonovits' stability from Szemerédi's
  regularity*, J. Combin. Theory Ser. B 115 (2015), 66–71; arXiv:1501.03129.
* N. Alon, P. Erdős, D. S. Gunderson and M. Molloy, *A Ramsey-type problem and the Turán numbers*,
  J. Graph Theory 40 (2002), 120–129.
* Cameron-Lyons, `formal-math-lab`, directory `erdos/617-missing-colors`: Lean proofs for
  `r ≤ 10` and structural results.
* R. Sneiderman (GitHub `Robby955`), `erdos-617-fixed-cases`: fixed cases and the large-`r` cutoff
  notes and Lean development.

## License

MIT. See [LICENSE](LICENSE).
