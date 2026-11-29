/-
# Descent, part 2: Sadhu, Corollary 3.2 (descent bound)

Repeatedly delete an independent triple from an `s`-critical graph and pass to an
`(s-1)`-critical subgraph, until a `k`-critical graph `H_t` with `α(H_t) ≤ 2` remains.
With `E` the number of vertices deleted beyond the mandatory three per step:
`2m(G) ≥ 3(s(s-1) - k(k-1)) + (k-3)E + 2m(H_t)` and
`2m(G) ≥ 3(s(s-1) - k(k-1)) + E(2k-E-5) + 2m(H_t)`.
We package the terminal graph through Lemma 3.3 (`terminal`): `|H_t| = 2k - ℓ`,
`1 ≤ ℓ ≤ min(k, w)` and the edge bound for `m(H_t)`.
-/
import AlbertsonComb.Descent1

open Finset

set_option linter.unusedSectionVars false

namespace AlbertsonComb

universe u

lemma natCard_edgeSet {W : Type*} (G : SimpleGraph W) [Fintype G.edgeSet] :
    Nat.card G.edgeSet = #G.edgeFinset := by
  rw [SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card]

/-- Edges of an embedded graph are edges of `H` inside the image. -/
lemma two_edges_le_of_emb {V W : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] [Fintype W] [DecidableEq W] {J : SimpleGraph W} [DecidableRel J.Adj]
    (f : W → V) (hf : Function.Injective f) (hadj : ∀ a b, J.Adj a b → H.Adj (f a) (f b)) :
    2 * #J.edgeFinset ≤ ∑ v ∈ univ.image f, #((univ.image f).filter (H.Adj v)) := by
  rw [← J.sum_degrees_eq_twice_card_edges, sum_image (fun a _ b _ h => hf h)]
  refine sum_le_sum fun w _ => ?_
  rw [← J.card_neighborFinset_eq_degree]
  refine card_le_card_of_injOn f (by
    intro a ha
    simp only [coe_filter, mem_image, mem_univ, true_and, Set.mem_ofPred_eq]
    exact ⟨⟨a, rfl⟩, hadj w a (by simpa using ha)⟩) (fun a _ b _ h => hf h)

lemma descent_step_arith (t k E' e mt mJ mG : ℤ) (hkt : k ≤ t) (he : 0 ≤ e) (hE : 0 ≤ E')
    (hlin : 3 * (t * (t - 1) - k * (k - 1)) + (k - 3) * E' + 2 * mt ≤ 2 * mJ)
    (hquad : 3 * (t * (t - 1) - k * (k - 1)) + E' * (2 * k - E' - 5) + 2 * mt ≤ 2 * mJ)
    (hq : 6 * t + e * (2 * t - e - 5) ≤ 2 * (mG - mJ))
    (hl : 6 * t + (t - 3) * e ≤ 2 * (mG - mJ)) :
    3 * ((t + 1) * (t + 1 - 1) - k * (k - 1)) + (k - 3) * (E' + e) + 2 * mt ≤ 2 * mG ∧
    3 * ((t + 1) * (t + 1 - 1) - k * (k - 1)) + (E' + e) * (2 * k - (E' + e) - 5) + 2 * mt ≤
      2 * mG := by
  have h1 : 0 ≤ (t - k) * e := mul_nonneg (by linarith) he
  have h2 : 0 ≤ E' * e := mul_nonneg hE he
  constructor <;> nlinarith

/-- **Sadhu, Corollary 3.2 (descent bound)**, together with the terminal data of Lemma 3.3. -/
theorem descent (n : ℕ) : ∀ {W : Type u} [Fintype W] (G : SimpleGraph W) (s w : ℕ),
    Fintype.card W = n → IsCritical G s →
    (∀ t : Finset W, G.IsClique (t : Set W) → t.card ≤ w) →
    ∃ k E l mt : ℕ, 1 ≤ k ∧ k ≤ s ∧ 1 ≤ l ∧ l ≤ min k w ∧
      n = 3 * (s - k) + E + (2 * k - l) ∧
      (2 * k - l).choose 2 ≤ mt + ((k - l) * (min k w - l + 1) + (min k w - l + 1) / 2) ∧
      3 * ((s : ℤ) * (s - 1) - k * (k - 1)) + ((k : ℤ) - 3) * E + 2 * mt ≤
        2 * (Nat.card G.edgeSet : ℤ) ∧
      3 * ((s : ℤ) * (s - 1) - k * (k - 1)) + (E : ℤ) * (2 * k - E - 5) + 2 * mt ≤
        2 * (Nat.card G.edgeSet : ℤ) := by
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  intro W _ G s w hn h hω
  classical
  by_cases hα : NoIndep3 G
  · -- terminal graph
    have hω' : ∀ t : Finset W, G.IsClique (t : Set W) → t.card ≤ min s w := fun t ht =>
      le_min (ht.card_le_of_colorable h.colorable) (hω t ht)
    obtain ⟨hl, hcard, hm⟩ := terminal h hα hω'
    have hl1 : 1 ≤ Fintype.card Gᶜ.ConnectedComponent := by
      obtain ⟨v⟩ := h.nonempty
      exact Fintype.card_pos_iff.mpr ⟨Gᶜ.connectedComponentMk v⟩
    refine ⟨s, 0, _, #G.edgeFinset, h.1, le_rfl, hl1, hl, by omega, by omega, ?_, ?_⟩ <;>
      · rw [natCard_edgeSet]; push_cast; linarith
  · -- delete an independent triple
    simp only [NoIndep3, not_forall, not_or] at hα
    obtain ⟨x, y, z, hxy, hyz, hxz, nxy, nyz, nxz⟩ := hα
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by have := h.1; omega⟩
    have ht : 1 ≤ t := by
      by_contra ht0
      obtain rfl : t = 0 := by omega
      obtain ⟨c⟩ := h.2.2 _ (delV_ne_top (G := G) x)
      exact Fin.elim0 (c ⟨y, by simp [Ne.symm hxy]⟩)
    set S : Finset W := {x, y, z} with hSdef
    have hS3 : #S = 3 := by
      rw [hSdef, card_insert_of_notMem (by simp [hxy, hxz]), card_pair hyz]
    have hSind : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b := by
      intro a ha b hb hab
      simp only [hSdef, mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> (first | exact G.irrefl hab | exact nxy hab | exact nyz hab | exact nxz hab | exact nxy hab.symm | exact nyz hab.symm | exact nxz hab.symm)
    set H' := G.induce ((Sᶜ : Finset W) : Set W) with hH'
    have hnc : ¬ H'.Colorable (t - 1) := by
      rintro ⟨c⟩
      apply h.2.1
      let f : W → Option (Fin (t - 1)) := fun v =>
        if hv : v ∈ S then none else some (c ⟨v, by simpa using hv⟩)
      have hf : ∀ {a b : W}, G.Adj a b → f a ≠ f b := by
        intro a b hab
        by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp only [f, ha, hb, dif_pos, dif_neg,
          not_false_eq_true, ne_eq, reduceCtorEq, Option.some.injEq]
        · exact fun _ => hSind a ha b hb hab
        · exact c.valid (show H'.Adj ⟨a, by simpa using ha⟩ ⟨b, by simpa using hb⟩ from hab)
      have := (SimpleGraph.Coloring.mk f hf).colorable
      rw [Fintype.card_option, Fintype.card_fin, show t - 1 + 1 = t by omega] at this
      simpa using this
    obtain ⟨J, hJ⟩ := exists_critical_subgraph (G := H') (by omega : 0 < t) hnc
    let g : J.verts → W := fun a => a.1.1
    have ginj : Function.Injective g := fun a b hab => Subtype.ext (Subtype.ext hab)
    have gadj : ∀ a b, J.coe.Adj a b → G.Adj (g a) (g b) := fun a b hab => J.adj_sub hab
    have gS : ∀ a, g a ∉ S := fun a => by simpa using a.1.2
    have hcardJ : Fintype.card J.verts + 3 ≤ n := by
      have h1 : Fintype.card J.verts ≤ Fintype.card W - #S := by
        have := Fintype.card_le_of_injective (fun a : J.verts => (⟨g a, by simpa using gS a⟩ :
          {v // v ∈ Sᶜ})) (fun a b hab => ginj (by simpa using congrArg Subtype.val hab))
        simpa using this
      rw [hS3] at h1
      have := card_le_univ S; rw [hS3] at this; omega
    have hωJ : ∀ t' : Finset J.verts, J.coe.IsClique (t' : Set J.verts) → t'.card ≤ w := by
      intro t' ht'
      have := hω (t'.map ⟨g, ginj⟩) (by
        intro a ha b hb hab
        simp only [coe_map, Function.Embedding.coeFn_mk, Set.mem_image, mem_coe] at ha hb
        obtain ⟨a', ha', rfl⟩ := ha; obtain ⟨b', hb', rfl⟩ := hb
        exact gadj a' b' (ht' ha' hb' (fun e => hab (congrArg g e))))
      simpa using this
    obtain ⟨k, E', l, mt, hk1, hkt, hl1, hlm, hnJ, hch, hlin, hquad⟩ :=
      ih (Fintype.card J.verts) (by omega) J.coe t w rfl hJ hωJ
    set T : Finset W := univ.image g with hT
    have hTc : #T = Fintype.card J.verts := card_image_of_injective _ ginj
    have hST : Disjoint S T := by
      rw [disjoint_left]; intro a haS haT
      obtain ⟨b, -, rfl⟩ := mem_image.mp haT; exact gS b haS
    have hδ : ∀ v, t ≤ G.degree v := fun v => by have := h.le_degree v; simpa using this
    obtain ⟨hq, hl⟩ := deletion_bounds hδ S T hS3 hSind hST _ (two_edges_le_of_emb g ginj gadj)
    simp only [← natCard_edgeSet] at hq hl
    rw [hTc, hn] at hq hl
    have hE := descent_step_arith t k E' (n - 3 - Fintype.card J.verts : ℕ) mt
      (Nat.card J.coe.edgeSet) (Nat.card G.edgeSet) (by exact_mod_cast hkt) (by positivity)
      (by positivity) hlin hquad hq hl
    refine ⟨k, E' + (n - 3 - Fintype.card J.verts), l, mt, hk1, by omega, hl1, hlm, by omega, hch,
      ?_, ?_⟩
    · have := hE.1; push_cast; linarith
    · have := hE.2; push_cast; linarith

end AlbertsonComb
