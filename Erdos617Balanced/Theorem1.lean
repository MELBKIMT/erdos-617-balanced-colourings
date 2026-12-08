import Mathlib

/-!
# Erdős Problem 617 (Erdős–Gyárfás balanced colourings): an explicit order bound

**Theorem 1** (`thm1_balanced_le`). Let `r ≥ 2` and let `c : Sym2 V → Fin r` colour the pairs of
a finite set `V` so that every `(r+1)`-subset of `V` sees all `r` colours (`¬ HasMissing r c`).
Then `|V| ≤ r^2 + ⌊r/2⌋`.

Proof outline (ordered-pair counts throughout):
* restrict to exactly `N = r^2 + t` vertices, `t = ⌊r/2⌋ + 1` (`not_hasMissing_restrict`);
* for every colour `k`, Füredi's stability theorem for the `K_{r+1}`-free complement of colour
  class `k` gives a partition `f` into `r` parts with `missIn + sameCount ≤ colorCount c k`
  (`furedi`, `colour_stability`);
* a part `P` contains at least `2 (r-1) (|P| - r)` ordered pairs not of colour `k`
  (`missOn_ge`, from the `n - e` lemma `exists_free_subset`), and `|P| (|P| - 1)` same-part pairs;
  the per-part inequality `part_ineq` sums to
  `4 r N + r^2 ≤ colorCount c k + 3 r^3 + 2 N` (`colorCount_lower`);
* summing over the `r` colours contradicts `∑ k, colorCount c k = N (N - 1)` (`thm1_arith`).

The counting is the sparsest-colour budget argument of R. Sneiderman's large-`r` notes, run at
`N = r^2 + t` for all colours at once; the formalization of Füredi's stability theorem
(Z. Füredi, arXiv:1501.03129) in ordered-pair form is included because it is not in Mathlib.
`c5_not_hasMissing` / `thm1_tight_two` show the bound is attained for `r = 2` (pentagon colouring
of `K_5`).

Joint work of MELBKIMT and Claude (Anthropic).
-/

namespace ErdosGyarfas

open Finset

/-! ## Part 1: definitions, Füredi stability, colour stability -/

section Defs

variable {V : Type*} {r : ℕ}

/-- The colour class graph of colour `k`: `u ~ v` iff `u ≠ v` and the pair has colour `k`. -/
def colorGraph (c : Sym2 V → Fin r) (k : Fin r) : SimpleGraph V where
  Adj u v := u ≠ v ∧ c s(u, v) = k
  symm := ⟨fun u v h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem colorGraph_adj (c : Sym2 V → Fin r) (k : Fin r) (u v : V) :
    (colorGraph c k).Adj u v ↔ u ≠ v ∧ c s(u, v) = k := Iff.rfl

instance colorGraph_decRel [DecidableEq V] (c : Sym2 V → Fin r) (k : Fin r) :
    DecidableRel (colorGraph c k).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ c s(u, v) = k))

/-- The conclusion of the Erdos-Gyarfas statement for a colouring `c` on `V`. -/
def HasMissing (r : ℕ) (c : Sym2 V → Fin r) : Prop :=
  ∃ (S : Finset V) (k : Fin r), S.card = r + 1 ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → c s(u, v) ≠ k

/-- The ordered-pair count of colour `k`. -/
def colorCount [Fintype V] [DecidableEq V] (c : Sym2 V → Fin r) (k : Fin r) : ℕ :=
  ((Finset.univ : Finset (V × V)).filter (fun p => p.1 ≠ p.2 ∧ c s(p.1, p.2) = k)).card

end Defs

section Relabel

variable {V : Type*} {r : ℕ}

/-- The colour counts of a colouring of `V` sum to the number of ordered pairs of distinct
vertices. -/
theorem sum_colorCount [Fintype V] [DecidableEq V] (c : Sym2 V → Fin r) :
    ∑ k, colorCount c k = Fintype.card V * (Fintype.card V - 1) := by
  unfold colorCount
  have h := (Finset.card_eq_sum_card_fiberwise (f := fun p : V × V => c s(p.1, p.2))
    (s := (Finset.univ : Finset (V × V)).filter (fun p => p.1 ≠ p.2)) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _))
  have hoff : ((Finset.univ : Finset (V × V)).filter (fun p => p.1 ≠ p.2)) =
      (Finset.univ : Finset V).offDiag := by
    ext p; simp [Finset.mem_offDiag]
  rw [hoff, Finset.offDiag_card, Finset.card_univ] at h
  rw [Nat.mul_sub_one, h]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [← hoff, Finset.filter_filter]

end Relabel

section Graphs

variable {V : Type*} {r : ℕ}

/-- A set misses colour `k` iff it is an independent set of the colour class graph. -/
theorem misses_iff_isIndepSet (c : Sym2 V → Fin r) (k : Fin r) (S : Finset V) :
    (∀ u ∈ S, ∀ v ∈ S, u ≠ v → c s(u, v) ≠ k) ↔ (colorGraph c k).IsIndepSet (S : Set V) := by
  rw [SimpleGraph.isIndepSet_iff]
  constructor
  · intro h u hu v hv huv hadj
    exact h u hu v hv huv hadj.2
  · intro h u hu v hv huv hck
    exact h hu hv huv ⟨huv, hck⟩

/-- Sized version: an `n`-set missing colour `k` is an `n`-independent set of `G_k`. -/
theorem misses_iff_isNIndepSet (c : Sym2 V → Fin r) (k : Fin r) (S : Finset V) (n : ℕ) :
    (S.card = n ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → c s(u, v) ≠ k) ↔
      (colorGraph c k).IsNIndepSet n S := by
  rw [SimpleGraph.isNIndepSet_iff, misses_iff_isIndepSet]
  exact and_comm

/-- `HasMissing` in terms of independent sets of the colour class graphs. -/
theorem hasMissing_iff_exists_isNIndepSet (c : Sym2 V → Fin r) :
    HasMissing r c ↔ ∃ k : Fin r, ∃ S : Finset V, (colorGraph c k).IsNIndepSet (r + 1) S := by
  constructor
  · rintro ⟨S, k, hS, hmiss⟩
    exact ⟨k, S, (misses_iff_isNIndepSet c k S (r + 1)).mp ⟨hS, hmiss⟩⟩
  · rintro ⟨k, S, hS⟩
    obtain ⟨h1, h2⟩ := (misses_iff_isNIndepSet c k S (r + 1)).mpr hS
    exact ⟨S, k, h1, h2⟩

/-- A colouring has no `(r+1)`-set missing a colour iff every colour class graph has no
independent set of size `r + 1`. -/
theorem not_hasMissing_iff_indepSetFree (c : Sym2 V → Fin r) :
    ¬ HasMissing r c ↔ ∀ k : Fin r, (colorGraph c k).IndepSetFree (r + 1) := by
  rw [hasMissing_iff_exists_isNIndepSet]
  simp only [SimpleGraph.IndepSetFree, not_exists]

end Graphs

section Neighbourhood

variable {V : Type*} {r : ℕ} [DecidableEq V]

/-- Adding a vertex `v` all of whose pairs to `T` avoid colour `d` keeps `T` free of colour `d`. -/
theorem insert_misses {c : Sym2 V → Fin r} {d : Fin r} {T : Finset V} {v : V}
    (hT : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → c s(x, y) ≠ d)
    (hv : ∀ u ∈ T, c s(v, u) ≠ d) :
    ∀ x ∈ insert v T, ∀ y ∈ insert v T, x ≠ y → c s(x, y) ≠ d := by
  intro x hx y hy hxy
  rw [Finset.mem_insert] at hx hy
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · exact absurd rfl hxy
  · exact hv y hy
  · rw [Sym2.eq_swap]; exact hv x hx
  · exact hT x hx y hy hxy

end Neighbourhood

section Stability

open SimpleGraph

variable {W : Type*} [DecidableEq W]

omit [DecidableEq W] in
/-- Splitting a double sum over `U × U` along a predicate into four blocks. -/
theorem sum_sum_split (U : Finset W) (P : W → Prop) [DecidablePred P] (F : W → W → ℕ) :
    ∑ a ∈ U, ∑ b ∈ U, F a b =
      ∑ a ∈ U.filter P, ∑ b ∈ U.filter P, F a b +
      ∑ a ∈ U.filter P, ∑ b ∈ U.filter (fun x => ¬ P x), F a b +
      ∑ a ∈ U.filter (fun x => ¬ P x), ∑ b ∈ U.filter P, F a b +
      ∑ a ∈ U.filter (fun x => ¬ P x), ∑ b ∈ U.filter (fun x => ¬ P x), F a b := by
  have inner : ∀ a, ∑ b ∈ U, F a b =
      ∑ b ∈ U.filter P, F a b + ∑ b ∈ U.filter (fun x => ¬ P x), F a b :=
    fun a => (Finset.sum_filter_add_sum_filter_not U P (F a)).symm
  calc ∑ a ∈ U, ∑ b ∈ U, F a b
      = ∑ a ∈ U, (∑ b ∈ U.filter P, F a b + ∑ b ∈ U.filter (fun x => ¬ P x), F a b) :=
        Finset.sum_congr rfl (fun a _ => inner a)
    _ = ∑ a ∈ U.filter P, (∑ b ∈ U.filter P, F a b + ∑ b ∈ U.filter (fun x => ¬ P x), F a b) +
        ∑ a ∈ U.filter (fun x => ¬ P x),
          (∑ b ∈ U.filter P, F a b + ∑ b ∈ U.filter (fun x => ¬ P x), F a b) :=
        (Finset.sum_filter_add_sum_filter_not U P _).symm
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib]; ring

/-- Furedi's stability inequality (Furedi 2015), local form, ordered pairs: if `U` contains no
`(p+1)`-clique of `G`, the greedy max-degree partition `f` of `U` into `p` parts satisfies
`A + I ≤ X`, where `A` counts ordered adjacent pairs in `U`, `I` ordered adjacent pairs inside
parts and `X` ordered pairs in different parts. -/
theorem furedi_aux (G : SimpleGraph W) [DecidableRel G.Adj] (p : ℕ) :
    ∀ U : Finset W, (∀ S ⊆ U, ¬ G.IsNClique (p + 1) S) →
      ∃ f : W → ℕ, (∀ v ∈ U, f v < p) ∧
        ∑ a ∈ U, ∑ b ∈ U, ((if G.Adj a b then 1 else 0) +
          (if G.Adj a b ∧ f a = f b then 1 else 0)) ≤
        ∑ a ∈ U, ∑ b ∈ U, (if f a ≠ f b then 1 else 0) := by
  induction p with
  | zero =>
    intro U hU
    have hU0 : U = ∅ := by
      by_contra hne
      obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      exact hU {v} (Finset.singleton_subset_iff.mpr hv) (isNClique_singleton.mpr rfl)
    subst hU0
    exact ⟨fun _ => 0, by simp, by simp⟩
  | succ p ih =>
    intro U hU
    rcases U.eq_empty_or_nonempty with hU0 | hne
    · subst hU0
      exact ⟨fun _ => 0, by simp, by simp⟩
    obtain ⟨x, hxU, hxmax⟩ :=
      Finset.exists_max_image U (fun a => (U.filter (G.Adj a)).card) hne
    have hfree : ∀ S ⊆ U.filter (G.Adj x), ¬ G.IsNClique (p + 1) S := by
      intro S hS hcl
      apply hU (insert x S)
      · intro y hy
        rw [Finset.mem_insert] at hy
        rcases hy with rfl | hy
        · exact hxU
        · exact (Finset.mem_filter.mp (hS hy)).1
      · exact hcl.insert (fun b hb => (Finset.mem_filter.mp (hS hb)).2)
    obtain ⟨f', hf'lt, hf'⟩ := ih (U.filter (G.Adj x)) hfree
    set U' := U.filter (G.Adj x) with hU'def
    set V1 := U.filter (fun v => ¬ G.Adj x v) with hV1def
    let f : W → ℕ := fun v => if v ∈ U' then f' v else p
    have hfU' : ∀ v ∈ U', f v = f' v := fun v hv => if_pos hv
    have hfV1 : ∀ v ∈ V1, f v = p := by
      intro v hv
      have hv' : v ∉ U' := by
        intro h
        exact (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp h).2
      exact if_neg hv'
    refine ⟨f, ?_, ?_⟩
    · intro v hv
      by_cases hvU' : v ∈ U'
      · rw [hfU' v hvU']; exact Nat.lt_succ_of_lt (hf'lt v hvU')
      · have : v ∈ V1 := Finset.mem_filter.mpr ⟨hv, fun h => hvU' (Finset.mem_filter.mpr ⟨hv, h⟩)⟩
        rw [hfV1 v this]; exact Nat.lt_succ_self p
    · rw [sum_sum_split U (G.Adj x), sum_sum_split U (G.Adj x)]
      rw [← hU'def, ← hV1def]
      -- block U' × U'
      have hA : ∑ a ∈ U', ∑ b ∈ U', ((if G.Adj a b then 1 else 0) +
          (if G.Adj a b ∧ f a = f b then 1 else 0)) ≤
          ∑ a ∈ U', ∑ b ∈ U', (if f a ≠ f b then 1 else 0) := by
        have e1 : ∑ a ∈ U', ∑ b ∈ U', ((if G.Adj a b then 1 else 0) +
            (if G.Adj a b ∧ f a = f b then 1 else 0)) =
            ∑ a ∈ U', ∑ b ∈ U', ((if G.Adj a b then 1 else 0) +
            (if G.Adj a b ∧ f' a = f' b then 1 else 0)) := by
          refine Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => ?_))
          rw [hfU' a ha, hfU' b hb]
        have e2 : ∑ a ∈ U', ∑ b ∈ U', (if f a ≠ f b then 1 else 0) =
            ∑ a ∈ U', ∑ b ∈ U', (if f' a ≠ f' b then 1 else 0) := by
          refine Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => ?_))
          rw [hfU' a ha, hfU' b hb]
        rw [e1, e2]
        exact hf'
      -- block U' × V1
      have hB : ∑ a ∈ U', ∑ b ∈ V1, ((if G.Adj a b then 1 else 0) +
          (if G.Adj a b ∧ f a = f b then 1 else 0)) =
          ∑ a ∈ U', ∑ b ∈ V1, (if G.Adj a b then 1 else 0) := by
        refine Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => ?_))
        have hne : f a ≠ f b := by rw [hfU' a ha, hfV1 b hb]; exact (hf'lt a ha).ne
        simp [hne]
      have hB' : ∑ a ∈ U', ∑ b ∈ V1, (if f a ≠ f b then 1 else 0) = U'.card * V1.card := by
        rw [← smul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl (fun a ha => ?_)
        rw [Finset.card_eq_sum_ones]
        refine Finset.sum_congr rfl (fun b hb => ?_)
        have hne : f a ≠ f b := by rw [hfU' a ha, hfV1 b hb]; exact (hf'lt a ha).ne
        simp [hne]
      -- block V1 × U'
      have hC : ∑ a ∈ V1, ∑ b ∈ U', ((if G.Adj a b then 1 else 0) +
          (if G.Adj a b ∧ f a = f b then 1 else 0)) =
          ∑ a ∈ V1, ∑ b ∈ U', (if G.Adj a b then 1 else 0) := by
        refine Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => ?_))
        have hne : f a ≠ f b := by rw [hfV1 a ha, hfU' b hb]; exact (hf'lt b hb).ne'
        simp [hne]
      have hC' : ∑ a ∈ V1, ∑ b ∈ U', (if f a ≠ f b then 1 else 0) = V1.card * U'.card := by
        rw [← smul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl (fun a ha => ?_)
        rw [Finset.card_eq_sum_ones]
        refine Finset.sum_congr rfl (fun b hb => ?_)
        have hne : f a ≠ f b := by rw [hfV1 a ha, hfU' b hb]; exact (hf'lt b hb).ne'
        simp [hne]
      -- block V1 × V1
      have hD : ∑ a ∈ V1, ∑ b ∈ V1, ((if G.Adj a b then 1 else 0) +
          (if G.Adj a b ∧ f a = f b then 1 else 0)) =
          2 * ∑ a ∈ V1, ∑ b ∈ V1, (if G.Adj a b then 1 else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun a ha => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun b hb => ?_)
        have heq : f a = f b := by rw [hfV1 a ha, hfV1 b hb]
        by_cases hab : G.Adj a b <;> simp [hab, heq]
      have hD' : ∑ a ∈ V1, ∑ b ∈ V1, (if f a ≠ f b then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero (fun a ha => Finset.sum_eq_zero (fun b hb => ?_))
        have heq : f a = f b := by rw [hfV1 a ha, hfV1 b hb]
        simp [heq]
      -- symmetry of the cross blocks
      have hsymm : ∑ a ∈ U', ∑ b ∈ V1, (if G.Adj a b then 1 else 0) =
          ∑ a ∈ V1, ∑ b ∈ U', (if G.Adj a b then 1 else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
        simp only [G.adj_comm b a]
      -- the max-degree choice of `x`
      have hdeg : ∑ a ∈ V1, ∑ b ∈ U', (if G.Adj a b then 1 else 0) +
          ∑ a ∈ V1, ∑ b ∈ V1, (if G.Adj a b then 1 else 0) ≤ V1.card * U'.card := by
        rw [← Finset.sum_add_distrib, ← smul_eq_mul]
        apply Finset.sum_le_card_nsmul
        intro a ha
        have haU : a ∈ U := (Finset.mem_filter.mp ha).1
        have hsplit := Finset.sum_filter_add_sum_filter_not U (G.Adj x)
          (fun b => if G.Adj a b then 1 else 0)
        rw [← hU'def, ← hV1def] at hsplit
        rw [hsplit, ← Finset.card_filter]
        exact hxmax a haU
      rw [hB, hB', hC, hC', hD, hD']
      have hcomm : U'.card * V1.card = V1.card * U'.card := Nat.mul_comm _ _
      omega

/-- Furedi's stability theorem (ordered pairs): a `K_{p+1}`-free graph `G` on a finite
vertex set has a partition `f` into `p` parts with
`#(adjacent pairs) + #(adjacent pairs inside parts) ≤ #(pairs in different parts)`. -/
theorem furedi [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj] {p : ℕ}
    (h : G.CliqueFree (p + 1)) :
    ∃ f : W → ℕ, (∀ v, f v < p) ∧
      ∑ a, ∑ b, ((if G.Adj a b then 1 else 0) + (if G.Adj a b ∧ f a = f b then 1 else 0)) ≤
        ∑ a, ∑ b, (if f a ≠ f b then 1 else 0) := by
  obtain ⟨f, hf, hineq⟩ := furedi_aux G p Finset.univ (fun S _ => h S)
  exact ⟨f, fun v => hf v (Finset.mem_univ v), hineq⟩

end Stability

section ColourStability

open SimpleGraph

variable {V : Type*} {r : ℕ} [Fintype V] [DecidableEq V]

/-- Ordered pairs of distinct vertices in the same part of `f`. -/
def sameCount (f : V → ℕ) : ℕ :=
  ((Finset.univ : Finset (V × V)).filter (fun p => p.1 ≠ p.2 ∧ f p.1 = f p.2)).card

/-- Ordered pairs inside parts of `f` that do not have colour `k` (missing `k`-pairs). -/
def missIn (c : Sym2 V → Fin r) (k : Fin r) (f : V → ℕ) : ℕ :=
  ((Finset.univ : Finset (V × V)).filter
    (fun p => p.1 ≠ p.2 ∧ c s(p.1, p.2) ≠ k ∧ f p.1 = f p.2)).card

omit [DecidableEq V] in
/-- Double sums of indicators are filter cards on `V × V`. -/
theorem sum_sum_ite_eq_card (Q : V → V → Prop) [∀ a b, Decidable (Q a b)] :
    ∑ a, ∑ b, (if Q a b then 1 else 0) =
      ((Finset.univ : Finset (V × V)).filter (fun p => Q p.1 p.2)).card := by
  rw [Finset.card_filter, Fintype.sum_prod_type]

/-- Colour stability (Furedi for the complement of a colour class): if colour class `k`
has no independent `(r+1)`-set, there is a partition `f` into `r` parts with
`missIn + sameCount ≤ colorCount`. -/
theorem colour_stability (c : Sym2 V → Fin r) (k : Fin r)
    (h : (colorGraph c k).IndepSetFree (r + 1)) :
    ∃ f : V → ℕ, (∀ v, f v < r) ∧ missIn c k f + sameCount f ≤ colorCount c k := by
  have hc : (colorGraph c k)ᶜ.CliqueFree (r + 1) := (cliqueFree_compl _).mpr h
  obtain ⟨f, hf, hineq⟩ := furedi _ hc
  refine ⟨f, hf, ?_⟩
  have hcompl : ∀ a b, (colorGraph c k)ᶜ.Adj a b ↔ a ≠ b ∧ c s(a, b) ≠ k := by
    intro a b
    rw [compl_adj, colorGraph_adj]
    tauto
  have e1 : ∑ a, ∑ b, ((if (colorGraph c k)ᶜ.Adj a b then 1 else 0) +
      (if (colorGraph c k)ᶜ.Adj a b ∧ f a = f b then 1 else 0)) =
      ∑ a, ∑ b, (if a ≠ b ∧ c s(a, b) ≠ k then 1 else 0) +
      ∑ a, ∑ b, (if a ≠ b ∧ c s(a, b) ≠ k ∧ f a = f b then 1 else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    simp only [hcompl, and_assoc]
  have e2 : ∑ a, ∑ b, (if a ≠ b ∧ c s(a, b) ≠ k then 1 else 0) +
      ∑ a, ∑ b, (if a ≠ b ∧ c s(a, b) = k then 1 else 0) =
      ∑ a, ∑ b, (if a ≠ b ∧ f a = f b then 1 else 0) +
      ∑ a, ∑ b, (if f a ≠ f b then 1 else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    by_cases hab : a = b
    · subst hab; simp
    · by_cases hk : c s(a, b) = k <;> by_cases hfab : f a = f b <;> simp [hab, hk, hfab]
  rw [e1] at hineq
  have hK : colorCount c k = ∑ a, ∑ b, (if a ≠ b ∧ c s(a, b) = k then 1 else 0) := by
    rw [sum_sum_ite_eq_card]; rfl
  have hS : sameCount f = ∑ a, ∑ b, (if a ≠ b ∧ f a = f b then 1 else 0) := by
    rw [sum_sum_ite_eq_card]; rfl
  have hM : missIn c k f =
      ∑ a, ∑ b, (if a ≠ b ∧ c s(a, b) ≠ k ∧ f a = f b then 1 else 0) := by
    rw [sum_sum_ite_eq_card]; rfl
  rw [hK, hS, hM]
  omega

end ColourStability

/-! ## Part 2: new material for Theorem 1 -/

section Restrict

variable {V : Type*} {r : ℕ}

/-- Restriction of a colouring to (the subtype of) a finset. -/
def restrictColoring (c : Sym2 V → Fin r) (M : Finset V) : Sym2 M → Fin r :=
  fun e => c (Sym2.map Subtype.val e)

/-- Restrictions inherit the hypothesis: if no `(r+1)`-subset of `V` misses a colour, the same
holds for the restriction of `c` to any finset `M`. -/
theorem not_hasMissing_restrict {c : Sym2 V → Fin r} (h : ¬ HasMissing r c) (M : Finset V) :
    ¬ HasMissing r (restrictColoring c M) := by
  rintro ⟨T, k, hT, hmiss⟩
  apply h
  refine ⟨T.map (Function.Embedding.subtype _), k, by rw [Finset.card_map, hT], ?_⟩
  intro x hx y hy hxy
  rw [Finset.mem_map] at hx hy
  obtain ⟨x', hx', rfl⟩ := hx
  obtain ⟨y', hy', rfl⟩ := hy
  exact hmiss x' hx' y' hy' (fun he => hxy (by rw [he]))

end Restrict

section FreeSets

variable {V : Type*} {r : ℕ} [DecidableEq V]

/-- Ordered pairs of colour `k` inside a finset `M`. -/
def colorCountOn (c : Sym2 V → Fin r) (k : Fin r) (M : Finset V) : ℕ :=
  ((M ×ˢ M).filter (fun p => p.1 ≠ p.2 ∧ c s(p.1, p.2) = k)).card

/-- Ordered pairs of distinct vertices of `M` whose colour is not `k`. -/
def missOn (c : Sym2 V → Fin r) (k : Fin r) (M : Finset V) : ℕ :=
  ((M ×ˢ M).filter (fun p => p.1 ≠ p.2 ∧ c s(p.1, p.2) ≠ k)).card

/-- Monotonicity of `colorCountOn` in the finset. -/
theorem colorCountOn_mono (c : Sym2 V → Fin r) (k : Fin r) {M M' : Finset V} (h : M ⊆ M') :
    colorCountOn c k M ≤ colorCountOn c k M' := by
  unfold colorCountOn
  apply Finset.card_le_card
  intro p hp
  rw [Finset.mem_filter, Finset.mem_product] at hp ⊢
  exact ⟨⟨h hp.1.1, h hp.1.2⟩, hp.2⟩

/-- The `n - e` lemma, colour form: every finset `P` contains a subset `T` missing colour `k`
with `2 |P| ≤ 2 |T| + (ordered pairs of colour k inside P)`. Equivalently, a graph with `n`
vertices and `e` edges has an independent set of size at least `n - e`. -/
theorem exists_free_subset (c : Sym2 V → Fin r) (k : Fin r) (P : Finset V) :
    ∃ T ⊆ P, (∀ x ∈ T, ∀ y ∈ T, x ≠ y → c s(x, y) ≠ k) ∧
      2 * P.card ≤ 2 * T.card + colorCountOn c k P := by
  induction P using Finset.induction_on with
  | empty => exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
  | insert a P haP ih =>
    obtain ⟨T, hTP, hTfree, hTcard⟩ := ih
    have hmono := colorCountOn_mono c k (Finset.subset_insert a P)
    rw [Finset.card_insert_of_notMem haP]
    by_cases hnb : ∀ u ∈ T, c s(a, u) ≠ k
    · have haT : a ∉ T := fun h => haP (hTP h)
      refine ⟨insert a T, Finset.insert_subset_insert a hTP, insert_misses hTfree hnb, ?_⟩
      rw [Finset.card_insert_of_notMem haT]
      omega
    · push Not at hnb
      obtain ⟨u, huT, hu⟩ := hnb
      have huP : u ∈ P := hTP huT
      have hau : a ≠ u := fun h => haP (h ▸ huP)
      refine ⟨T, hTP.trans (Finset.subset_insert a P), hTfree, ?_⟩
      have h2 : colorCountOn c k P + 2 ≤ colorCountOn c k (insert a P) := by
        unfold colorCountOn
        have hn1 : (a, u) ∉ insert (u, a)
            ((P ×ˢ P).filter (fun p => p.1 ≠ p.2 ∧ c s(p.1, p.2) = k)) := by
          rw [Finset.mem_insert, not_or]
          refine ⟨fun h => hau (Prod.mk.inj h).1, fun h => ?_⟩
          rw [Finset.mem_filter, Finset.mem_product] at h
          exact haP h.1.1
        have hn2 : (u, a) ∉ (P ×ˢ P).filter (fun p => p.1 ≠ p.2 ∧ c s(p.1, p.2) = k) := by
          intro h
          rw [Finset.mem_filter, Finset.mem_product] at h
          exact haP h.1.2
        have hsub : insert (a, u) (insert (u, a)
            ((P ×ˢ P).filter (fun p => p.1 ≠ p.2 ∧ c s(p.1, p.2) = k))) ⊆
            ((insert a P) ×ˢ (insert a P)).filter (fun p => p.1 ≠ p.2 ∧ c s(p.1, p.2) = k) := by
          intro p hp
          rw [Finset.mem_insert, Finset.mem_insert] at hp
          rw [Finset.mem_filter, Finset.mem_product]
          rcases hp with rfl | rfl | hp
          · exact ⟨⟨Finset.mem_insert_self a P, Finset.mem_insert_of_mem huP⟩, hau, hu⟩
          · refine ⟨⟨Finset.mem_insert_of_mem huP, Finset.mem_insert_self a P⟩, hau.symm, ?_⟩
            rw [Sym2.eq_swap]; exact hu
          · rw [Finset.mem_filter, Finset.mem_product] at hp
            exact ⟨⟨Finset.mem_insert_of_mem hp.1.1, Finset.mem_insert_of_mem hp.1.2⟩, hp.2⟩
        have := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hn1, Finset.card_insert_of_notMem hn2] at this
        omega
      omega

/-- In a colouring without an `(r+1)`-set missing a colour, every finset `P` carries at least
`2 (|P| - r)` ordered pairs of every colour (truncated subtraction). -/
theorem colorCountOn_ge {c : Sym2 V → Fin r} (h : ¬ HasMissing r c) (k : Fin r)
    (P : Finset V) : 2 * (P.card - r) ≤ colorCountOn c k P := by
  obtain ⟨T, -, hTfree, hTcard⟩ := exists_free_subset c k P
  have hT : T.card ≤ r := by
    by_contra hlt
    push Not at hlt
    obtain ⟨T', hT'T, hT'⟩ := Finset.exists_subset_card_eq (show r + 1 ≤ T.card by omega)
    exact h ⟨T', k, hT', fun x hx y hy hxy => hTfree x (hT'T hx) y (hT'T hy) hxy⟩
  omega

/-- The non-`k` pairs inside `P` split by colour. -/
theorem missOn_eq_sum (c : Sym2 V → Fin r) (k : Fin r) (P : Finset V) :
    missOn c k P = ∑ l ∈ (Finset.univ : Finset (Fin r)).erase k, colorCountOn c l P := by
  unfold missOn colorCountOn
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p : V × V => c s(p.1, p.2))
    (t := (Finset.univ : Finset (Fin r)).erase k)]
  · refine Finset.sum_congr rfl (fun l hl => ?_)
    have hlk : l ≠ k := Finset.ne_of_mem_erase hl
    rw [Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro p _
    constructor
    · rintro ⟨⟨h1, -⟩, h3⟩
      exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨⟨h1, by rw [h3]; exact hlk⟩, h3⟩
  · intro p hp
    have hp' := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
    exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hp'.2.2, Finset.mem_univ _⟩)

/-- Lemma 7 (oversized sets): in a colouring without an `(r+1)`-set missing a colour, every
finset `P` contains at least `2 (r - 1) (|P| - r)` ordered pairs not of colour `k`. -/
theorem missOn_ge {c : Sym2 V → Fin r} (h : ¬ HasMissing r c) (k : Fin r) (P : Finset V) :
    2 * (r - 1) * (P.card - r) ≤ missOn c k P := by
  rw [missOn_eq_sum]
  have := Finset.card_nsmul_le_sum ((Finset.univ : Finset (Fin r)).erase k)
    (fun l => colorCountOn c l P) (2 * (P.card - r)) (fun l _ => colorCountOn_ge h l P)
  rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at this
  calc 2 * (r - 1) * (P.card - r) = (r - 1) * (2 * (P.card - r)) := by ring
    _ ≤ _ := this

end FreeSets

section Parts

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The `i`-th part of a partition `f : V → ℕ`. -/
def part (f : V → ℕ) (i : ℕ) : Finset V := (Finset.univ : Finset V).filter (fun v => f v = i)

omit [DecidableEq V] in
theorem mem_part {f : V → ℕ} {i : ℕ} {v : V} : v ∈ part f i ↔ f v = i := by
  simp [part]

omit [DecidableEq V] in
/-- Splitting a set of same-part ordered pairs along the parts. -/
theorem card_filter_eq_sum_parts (f : V → ℕ) {r : ℕ} (hf : ∀ v, f v < r)
    (Q : V × V → Prop) [DecidablePred Q] (hQ : ∀ p, Q p → f p.1 = f p.2) :
    ((Finset.univ : Finset (V × V)).filter Q).card =
      ∑ i ∈ Finset.range r, ((part f i ×ˢ part f i).filter Q).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p : V × V => f p.1) (t := Finset.range r)
    (fun p _ => Finset.mem_coe.mpr (Finset.mem_range.mpr (hf p.1)))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, mem_part]
  constructor
  · rintro ⟨hq, hi⟩
    exact ⟨⟨hi, (hQ p hq).symm.trans hi⟩, hq⟩
  · rintro ⟨⟨hi, -⟩, hq⟩
    exact ⟨hq, hi⟩

omit [Fintype V] in
/-- Ordered pairs of distinct elements of `P`. -/
theorem card_filter_ne (P : Finset V) :
    ((P ×ˢ P).filter (fun p => p.1 ≠ p.2)).card = P.card * (P.card - 1) := by
  have : (P ×ˢ P).filter (fun p => p.1 ≠ p.2) = P.offDiag := by
    ext p
    simp [Finset.mem_offDiag, and_assoc]
  rw [this, Finset.offDiag_card, Nat.mul_sub_one]

/-- `sameCount` as a sum over the parts. -/
theorem sameCount_eq_sum (f : V → ℕ) {r : ℕ} (hf : ∀ v, f v < r) :
    sameCount f = ∑ i ∈ Finset.range r, (part f i).card * ((part f i).card - 1) := by
  unfold sameCount
  rw [card_filter_eq_sum_parts f hf _ (fun p hp => hp.2)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← card_filter_ne]
  congr 1
  apply Finset.filter_congr
  intro p hp
  rw [Finset.mem_product, mem_part, mem_part] at hp
  constructor
  · exact fun h => h.1
  · exact fun h => ⟨h, hp.1.trans hp.2.symm⟩

/-- `missIn` as a sum over the parts. -/
theorem missIn_eq_sum {r : ℕ} (c : Sym2 V → Fin r) (k : Fin r) (f : V → ℕ)
    (hf : ∀ v, f v < r) :
    missIn c k f = ∑ i ∈ Finset.range r, missOn c k (part f i) := by
  unfold missIn
  rw [card_filter_eq_sum_parts f hf _ (fun p hp => hp.2.2)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  unfold missOn
  congr 1
  apply Finset.filter_congr
  intro p hp
  rw [Finset.mem_product, mem_part, mem_part] at hp
  constructor
  · exact fun h => ⟨h.1, h.2.1⟩
  · exact fun h => ⟨h.1, h.2, hp.1.trans hp.2.symm⟩

omit [DecidableEq V] in
/-- The part sizes add up to `|V|`. -/
theorem sum_card_part (f : V → ℕ) {r : ℕ} (hf : ∀ v, f v < r) :
    ∑ i ∈ Finset.range r, (part f i).card = Fintype.card V := by
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset V))
    (f := f) (t := Finset.range r) (fun v _ => Finset.mem_coe.mpr (Finset.mem_range.mpr (hf v)))]
  rfl

end Parts

section Theorem1

/-- The per-part inequality: for every part size `n` and every `M ≥ 2 (r-1) (n-r)`,
`n (n-1) + M + 3 r^2 ≥ (4 r - 2) n + r` (stated without subtraction on the right). -/
theorem part_ineq {r n M : ℕ} (hr : 1 ≤ r) (hM : 2 * (r - 1) * (n - r) ≤ M) :
    4 * r * n + r ≤ n * (n - 1) + M + 3 * r ^ 2 + 2 * n := by
  have hn : n * (n - 1) + n = n * n := by
    cases n with
    | zero => simp
    | succ m => rw [Nat.add_sub_cancel]; ring
  rcases le_or_gt n r with hle | hlt
  · obtain ⟨d, rfl⟩ : ∃ d, r = n + d := ⟨r - n, by omega⟩
    nlinarith [Nat.le_mul_self d, Nat.zero_le (n * d)]
  · obtain ⟨b, rfl⟩ : ∃ b, n = r + b := ⟨n - r, by omega⟩
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    have h1 : s + 1 - 1 = s := by omega
    have h2 : s + 1 + b - (s + 1) = b := by omega
    have h3 : s + 1 + b - 1 = s + b := by omega
    rw [h1, h2] at hM
    rw [h3] at hn ⊢
    nlinarith [Nat.le_mul_self b]

variable {V : Type*} {r : ℕ} [Fintype V] [DecidableEq V]

/-- Generalisation of the oversized-part count (first stated for `|V| = r^2 + 1`) to any number of
vertices: in a colouring without an `(r+1)`-set missing a colour, every partition into `r` parts
misses at least `2 (r - 1) (|V| - r^2)` ordered pairs of colour `k` inside its parts (parts of
size `r + b` contribute `2 (r - 1) b` each). -/
theorem missIn_ge_general {c : Sym2 V → Fin r} (h : ¬ HasMissing r c) (k : Fin r) (f : V → ℕ)
    (hf : ∀ v, f v < r) : 2 * (r - 1) * (Fintype.card V - r ^ 2) ≤ missIn c k f := by
  rw [missIn_eq_sum c k f hf]
  have h2 := Finset.sum_le_sum (fun i (_ : i ∈ Finset.range r) => missOn_ge h k (part f i))
  rw [← Finset.mul_sum] at h2
  have h3 : Fintype.card V - r ^ 2 ≤ ∑ i ∈ Finset.range r, ((part f i).card - r) := by
    have h4 : ∑ i ∈ Finset.range r, (part f i).card ≤
        ∑ i ∈ Finset.range r, (((part f i).card - r) + r) :=
      Finset.sum_le_sum (fun i _ => by omega)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
      sum_card_part f hf] at h4
    have hsq : r ^ 2 = r * r := sq r
    omega
  calc 2 * (r - 1) * (Fintype.card V - r ^ 2)
      ≤ 2 * (r - 1) * ∑ i ∈ Finset.range r, ((part f i).card - r) := Nat.mul_le_mul_left _ h3
    _ ≤ _ := h2

/-- Lower bound for every colour of a colouring without an `(r+1)`-set missing a colour, on any
number `N = |V|` of vertices: `colorCount c k ≥ (4 r - 2) N + r^2 - 3 r^3` (no subtraction). -/
theorem colorCount_lower (hr : 1 ≤ r) {c : Sym2 V → Fin r} (h : ¬ HasMissing r c) (k : Fin r) :
    4 * r * Fintype.card V + r ^ 2 ≤ colorCount c k + 3 * r ^ 3 + 2 * Fintype.card V := by
  obtain ⟨f, hf, hstab⟩ := colour_stability c k ((not_hasMissing_iff_indepSetFree c).mp h k)
  rw [sameCount_eq_sum f hf, missIn_eq_sum c k f hf] at hstab
  have hsum := sum_card_part f hf
  have hpart : ∀ i ∈ Finset.range r, 4 * r * (part f i).card + r ≤
      (part f i).card * ((part f i).card - 1) + missOn c k (part f i) + 3 * r ^ 2 +
        2 * (part f i).card :=
    fun i _ => part_ineq hr (missOn_ge h k (part f i))
  have htot := Finset.sum_le_sum hpart
  have e1 : ∑ i ∈ Finset.range r, (4 * r * (part f i).card + r) =
      4 * r * Fintype.card V + r * r := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_range,
      smul_eq_mul]
  have e2 : ∑ i ∈ Finset.range r, ((part f i).card * ((part f i).card - 1) +
      missOn c k (part f i) + 3 * r ^ 2 + 2 * (part f i).card) =
      ∑ i ∈ Finset.range r, (part f i).card * ((part f i).card - 1) +
      ∑ i ∈ Finset.range r, missOn c k (part f i) + r * (3 * r ^ 2) +
      2 * Fintype.card V := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.mul_sum, hsum]
  rw [e1, e2] at htot
  nlinarith

/-- The arithmetic of Theorem 1: with `N = r^2 + ⌊r/2⌋ + 1` the summed lower bounds exceed
`N (N - 1)`. -/
theorem thm1_arith {r N : ℕ} (hr : 2 ≤ r) (hN : N = r ^ 2 + (r / 2 + 1)) :
    N * (N - 1) + r * (3 * r ^ 3 + 2 * N) < r * (4 * r * N + r ^ 2) := by
  have hN1 : N - 1 = r ^ 2 + r / 2 := by omega
  rw [hN1, hN]
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' r
  · have hm : 2 * m / 2 = m := by omega
    have hm1 : 1 ≤ m := by omega
    rw [hm]
    nlinarith
  · have hm : (2 * m + 1) / 2 = m := by omega
    have hm1 : 1 ≤ m := by omega
    rw [hm]
    nlinarith

/-- Theorem 1 at exactly `r^2 + ⌊r/2⌋ + 1` vertices: no colouring without an `(r+1)`-set
missing a colour exists. -/
theorem thm1_exact (hr : 2 ≤ r) (hV : Fintype.card V = r ^ 2 + (r / 2 + 1))
    (c : Sym2 V → Fin r) (h : ¬ HasMissing r c) : False := by
  have hk : ∀ k ∈ (Finset.univ : Finset (Fin r)), 4 * r * Fintype.card V + r ^ 2 ≤
      colorCount c k + (3 * r ^ 3 + 2 * Fintype.card V) := by
    intro k _
    have := colorCount_lower (by omega) h k
    omega
  have htot := Finset.sum_le_sum hk
  have hL : ∑ k ∈ (Finset.univ : Finset (Fin r)), (4 * r * Fintype.card V + r ^ 2) =
      r * (4 * r * Fintype.card V + r ^ 2) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hR : ∑ k ∈ (Finset.univ : Finset (Fin r)),
      (colorCount c k + (3 * r ^ 3 + 2 * Fintype.card V)) =
      Fintype.card V * (Fintype.card V - 1) + r * (3 * r ^ 3 + 2 * Fintype.card V) := by
    rw [Finset.sum_add_distrib, sum_colorCount, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  rw [hL, hR] at htot
  have := thm1_arith hr hV
  omega

end Theorem1

/-- **Theorem 1** (Erdos Problem 617, partial result). If `r ≥ 2` and `c` colours the pairs of a
finite set `V` with `r` colours so that every `(r+1)`-subset of `V` sees all `r` colours, then
`|V| ≤ r^2 + ⌊r/2⌋`. -/
theorem thm1_balanced_le {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (hr : 2 ≤ r)
    (c : Sym2 V → Fin r) (h : ¬ HasMissing r c) : Fintype.card V ≤ r ^ 2 + r / 2 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
    (n := r ^ 2 + (r / 2 + 1)) (by rw [Finset.card_univ]; omega)
  have hcard : Fintype.card S = r ^ 2 + (r / 2 + 1) := by rw [Fintype.card_coe, hS]
  exact thm1_exact hr hcard (restrictColoring c S) (not_hasMissing_restrict h S)

/-! ## Sanity check: the hypothesis is satisfiable and Theorem 1 is tight at `r = 2` -/

/-- The pentagon colouring of `K_5` with 2 colours (colour 0 on the 5-cycle `i ~ i ± 1`). -/
def c5 : Sym2 (Fin 5) → Fin 2 :=
  Sym2.lift ⟨fun i j => if (i.val + 5 - j.val) % 5 = 1 ∨ (j.val + 5 - i.val) % 5 = 1 then 0 else 1,
    fun i j => by simp only [or_comm]⟩

/-- Every 3-subset of `K_5` sees both colours of the pentagon colouring (checked by `decide`). -/
theorem c5_not_hasMissing : ¬ HasMissing 2 c5 := by
  unfold HasMissing
  decide

/-- Tightness at `r = 2`: a colouring as in Theorem 1 exists on `r^2 + r/2 = 5` vertices. -/
theorem thm1_tight_two : ∃ c : Sym2 (Fin 5) → Fin 2,
    ¬ HasMissing 2 c ∧ Fintype.card (Fin 5) = 2 ^ 2 + 2 / 2 :=
  ⟨c5, c5_not_hasMissing, rfl⟩

end ErdosGyarfas
