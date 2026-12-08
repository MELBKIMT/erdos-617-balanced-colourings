# Partial results on the sparsest colour class (pen and paper)

Joint work of MELBKIMT and Claude (Anthropic). None of this is formalized or peer-reviewed. Each
item below was re-derived line by line by an independent adversarial review (also AI). Items
marked *conditional* depend on statements we read in other people's work but did not rebuild.

## Setting

Let `N = r² + 1` and suppose `E(K_N)` is coloured with classes `G_1, …, G_r` with `α(G_k) ≤ r` for
all `k`. Write `T(N, r) = r(r² − r + 2)/2` for the Turán minimum and `s_k = e(G_k) − T(N, r)`, so
`Σ_k s_k = r²(r − 1)/2` and the sparsest colour `J` has `s_J ≤ C(r, 2)`. Füredi stability gives a
partition `A_1, …, A_r` of the vertices with `μ ≤ s_J` non-`J` pairs inside parts ("defects").
With `X` the number of `J`-edges between parts and `Δ = Σ_i C(|A_i|, 2) − T(N, r) ≥ 0`, we have
the identity `s_J = Δ − μ + X`, hence `X ≤ 2 s_J − Δ ≤ r(r − 1)`. Unless stated otherwise the part
sizes are `(r + 1, r, …, r)`, i.e. `Δ = 0`.

## Results

1. **Rainbow lemma.** If `C` is a `k`-clique with `|C| = r`, every vertex outside `C` has at most
   one `k`-neighbour in `C`. So the `k`-edges between two disjoint `k`-cliques of size `r` form a
   matching. (Standard.)
2. **Alteration lemma.** If the `Q_i` are independent random `J`-independent subsets of the parts,
   then `α(G_J) ≥ E|⋃ Q_i| − E[#J-edges inside ⋃ Q_i]`. This also holds for mixtures and for
   two-stage residual choices.
3. **Caps.** For parts `A_j, A_k` with defects `μ_j, μ_k`:
   `e_J(A_j, A_k) ≤ μ_j + μ_k + |A_j||A_k| − (r − 1) T(|A_j| + |A_k|, r)`.
4. **Theorem P.** Suppose there are `c` pairwise `J`-independent defect edges in distinct parts
   whose endpoints have total cross `J`-degree at most `r(c − 1)`. Then some `(r+1)`-set misses
   colour `J`.
5. **Theorem R (adaptive residuals).** The same conclusion holds when the endpoints have at most
   `d` `J`-neighbours in every other part and `X < c(r − 2cd)²`. For `c = 2` this needs
   `d / r` below about `0.073`.
6. **Corollary S.** At most `r/2 + 1` parts contain a defect edge whose endpoints both have
   cross-degree at most `r/4`.
7. **Switching lemma.** Take any distribution on "valid" `(r+1)`-sets (independent inside every
   part) with uniform choices inside parts, and let `Y` count `J`-edges. If `Y ≥ 1` always, then
   `E[Y] ≥ 2 − P(Y = 1)`, and `P(Y = 1)` is bounded by domination events: swapping an endpoint of
   a unique edge forces the rest of the set to dominate that part. With a Chernoff bound: if every
   part has defect excess at most `κ r` with `κ < 1 − 1/√2`, a missing colour exists for
   `r ≥ r_0(κ)`. Here `r_0 ≈ 146` for `κ = 0.1` and `≈ 2179` for `κ = 0.2`; the numerical table is
   checked only for `κ ≤ 0.2`.
8. **Proposition Z.** A `J`-clique formed by `s ≥ s_0(r) ~ (6r²)^{1/3}` star centres (defect
   centres whose leaves have bounded cross-degree) is impossible.
9. **Proposition K.** Suppose all but `q` parts are `K_r` and their union `W` (`qr + 1` vertices)
   contains a `J`-independent `(q + 1)`-set. Then a missing colour exists for `r ≥ 3q + 12`. So in
   this shape a counterexample must violate the local statement "`α_J(W) ≥ q + 1`".
10. **Other colours (Theorems C2, C3).** These combine a König-type cell inequality for the
    partitions of two other colours with Füredi validity. The defect graph of `J` then has
    fractional matching number at most about `5 r^{1.5}`, so `J` is `r` cliques plus an
    `O(r^{1.5})` exterior, and the same holds for all but `r/c` colours. Defect structures with at
    least `η C(r, 2)` isolated defects are impossible for `r ≥ r(η)` (e.g. `157` for `η = 1/2`).
    This says nothing for `13 ≤ r ≤ 48`.
11. **Framework (conditional on Cameron-Lyons' Lean statements).** A counterexample of order `r`
    has a minimal obstruction of some rank `t` with `5 ≤ t ≤ ⌈r/2⌉`. Moreover, every below-average
    colour (`2 e(G_J) ≤ r(r² + 1)`) has a minimal obstruction of rank `5 … ⌊r/2⌋ + 1`. So the case
    `r = 11` reduces to excluding rank-5 obstructions of below-average colours.

## What is open

The remaining configurations are: `Δ > 0`; star-shaped defect parts with heavy centres; six or
more concentrated defective parts; and, for the other-colour route, all `13 ≤ r ≤ 48`. The
conjecture itself remains open for `13 ≤ r < 2^143`.
