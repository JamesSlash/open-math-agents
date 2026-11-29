/-
# Colour-critical graphs (module 1 of the Albertson formalization)

Classical notions due to G. A. Dirac (1951–52) and T. Gallai (1963), as used in
A. Sadhu, "A Proof of Albertson's Conjecture" (arXiv:2609.01682v3), §2.
Mathlib (v4.33.1) and LeanPool contain no theory of vertex-colour-critical graphs; this file
builds the basics on Mathlib's `SimpleGraph`.
-/
import Mathlib

open Finset

namespace AlbertsonComb

variable {V : Type*} {G : SimpleGraph V}

/-- `G` is `k`-critical (`k ≥ 1`): `G` is not `(k-1)`-colourable, but every proper subgraph
(missing a vertex or an edge) is. -/
def IsCritical (G : SimpleGraph V) (k : ℕ) : Prop :=
  0 < k ∧ ¬ G.Colorable (k - 1) ∧ ∀ H : G.Subgraph, H ≠ ⊤ → H.coe.Colorable (k - 1)

/-- The subgraph `G - v`. -/
abbrev delV (G : SimpleGraph V) (v : V) : G.Subgraph := (⊤ : G.Subgraph).deleteVerts {v}

lemma delV_ne_top (v : V) : delV G v ≠ ⊤ := by
  intro h
  have : v ∈ (delV G v).verts := by rw [h]; trivial
  simp at this

open Classical in
/-- Extend a colouring of `G - v` by giving `v` a colour unused on its neighbours. -/
noncomputable def extendColoring {α : Type*} (v : V) (c : (delV G v).coe.Coloring α) (a : α)
    (ha : ∀ w (hw : w ≠ v), G.Adj v w → c ⟨w, by simpa using hw⟩ ≠ a) : G.Coloring α :=
  SimpleGraph.Coloring.mk (fun w => if hw : w = v then a else c ⟨w, by simpa using hw⟩) (by
    intro x y hxy
    by_cases hx : x = v <;> by_cases hy : y = v
    · subst hx; subst hy; exact absurd hxy (G.irrefl)
    · subst hx; rw [dif_pos rfl, dif_neg hy]; exact (ha y hy hxy).symm
    · subst hy; rw [dif_pos rfl, dif_neg hx]; exact ha x hx hxy.symm
    · rw [dif_neg hx, dif_neg hy]
      exact c.valid (by simp [hx, hy, hxy]))

open Classical in
lemma extendColoring_apply {α : Type*} (v : V) (c : (delV G v).coe.Coloring α) (a : α) (ha) (w : V) :
    extendColoring v c a ha w = if hw : w = v then a else c ⟨w, by simpa using hw⟩ := rfl

/-- A `k`-critical graph is `k`-colourable. -/
theorem IsCritical.colorable (h : IsCritical G k) : G.Colorable k := by
  obtain ⟨hk, hnc, hsub⟩ := h
  by_cases hV : Nonempty V
  · obtain ⟨v⟩ := hV
    obtain ⟨c⟩ := hsub _ (delV_ne_top (G := G) v)
    let c' : (delV G v).coe.Coloring (Option (Fin (k - 1))) :=
      (SimpleGraph.recolorOfEmbedding _ ⟨some, Option.some_injective _⟩) c
    have := (extendColoring v c' none (by intro w hw _; simp [c'])).colorable
    simpa [Nat.sub_add_cancel hk] using this
  · have : IsEmpty V := not_nonempty_iff.mp hV
    exact absurd (SimpleGraph.Colorable.of_isEmpty _) hnc

/-- A `k`-critical graph has chromatic number exactly `k`. -/
theorem IsCritical.chromaticNumber (h : IsCritical G k) : G.chromaticNumber = k := by
  have hc := h.colorable
  obtain ⟨hk, hnc, -⟩ := h
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  push_cast
  exact SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable.mpr
    ⟨hc, by simpa using hnc⟩

/-- **Minimum degree** (Dirac): every vertex of a `k`-critical graph has degree `≥ k - 1`. -/
theorem IsCritical.le_degree (h : IsCritical G k) (v : V) [Fintype (G.neighborSet v)] :
    k - 1 ≤ G.degree v := by
  classical
  by_contra hlt
  push Not at hlt
  obtain ⟨hk, hnc, hsub⟩ := h
  obtain ⟨c⟩ := hsub _ (delV_ne_top (G := G) v)
  have h0 : 0 < k - 1 := lt_of_le_of_lt (Nat.zero_le _) hlt
  let f : V → Fin (k - 1) := fun w => if hw : w = v then ⟨0, h0⟩ else c ⟨w, by simpa using hw⟩
  have hcard : ((G.neighborFinset v).image f).card < (Finset.univ : Finset (Fin (k - 1))).card := by
    calc _ ≤ (G.neighborFinset v).card := Finset.card_image_le
      _ = G.degree v := G.card_neighborFinset_eq_degree v
      _ < k - 1 := hlt
      _ = _ := by simp
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine hnc ⟨extendColoring v c a ?_⟩
  intro w hw hadj heq
  apply ha
  refine Finset.mem_image.mpr ⟨w, by simpa using hadj, ?_⟩
  simp [f, hw, heq]

/-- **Edge bound from minimum degree** (Sadhu, Lemma 2.4, first part):
`2 m ≥ (k - 1) n` for a `k`-critical graph on `n` vertices with `m` edges. -/
theorem IsCritical.card_edges [Fintype V] [DecidableRel G.Adj] (h : IsCritical G k) :
    (k - 1) * Fintype.card V ≤ 2 * G.edgeFinset.card := by
  classical
  rw [← G.sum_degrees_eq_twice_card_edges, mul_comm, ← Finset.card_univ, ← smul_eq_mul]
  exact Finset.card_nsmul_le_sum _ _ _ (fun v _ => h.le_degree v)

/-- Colourability passes to subgraphs. -/
lemma Subgraph.colorable_coe {H : G.Subgraph} {n : ℕ} (hG : G.Colorable n) :
    H.coe.Colorable n := hG.of_hom H.hom

lemma colorable_of_top_coe {n : ℕ} (h : (⊤ : G.Subgraph).coe.Colorable n) : G.Colorable n :=
  h.of_hom ⟨fun v => ⟨v, trivial⟩, fun hadj => by simpa using hadj⟩

/-- **Existence of a critical subgraph.** A finite graph that is not `(k-1)`-colourable
(`k ≥ 1`) contains a `k`-critical subgraph. -/
theorem exists_critical_subgraph [Finite V] {k : ℕ} (hk : 0 < k) (hnc : ¬ G.Colorable (k - 1)) :
    ∃ H : G.Subgraph, IsCritical H.coe k := by
  classical
  let S : Set G.Subgraph := {H | ¬ H.coe.Colorable (k - 1)}
  have htop : (⊤ : G.Subgraph) ∈ S := fun h => hnc (colorable_of_top_coe h)
  obtain ⟨H, hHS, hmin⟩ := (wellFounded_lt (α := G.Subgraph)).has_min S ⟨_, htop⟩
  refine ⟨H, hk, hHS, fun K hK => ?_⟩
  let K' : G.Subgraph := K.map H.hom
  have hle : K' ≤ H := by
    constructor
    · rintro _ ⟨x, -, rfl⟩; exact x.2
    · rintro _ _ ⟨x, y, hxy, rfl, rfl⟩; exact K.adj_sub hxy
  have hne : K' ≠ H := by
    intro heq
    apply hK
    rw [eq_top_iff]
    constructor
    · intro x _
      have : x.1 ∈ K'.verts := by rw [heq]; exact x.2
      obtain ⟨y, hy, hyx⟩ := this
      have : y = x := Subtype.ext hyx
      exact this ▸ hy
    · intro x y hxy
      have : K'.Adj x.1 y.1 := by rw [heq]; exact hxy
      obtain ⟨a, b, hab, ha, hb⟩ := this
      have h1 : a = x := Subtype.ext ha
      have h2 : b = y := Subtype.ext hb
      exact h1 ▸ h2 ▸ hab
  have hK'col : K'.coe.Colorable (k - 1) := by
    by_contra hc
    exact hmin K' hc (lt_of_le_of_ne hle hne)
  refine hK'col.of_hom ⟨fun x => ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩, fun {x y} hxy => ?_⟩
  exact ⟨x.1, y.1, hxy, rfl, rfl⟩

/-- A finite graph with chromatic number `k ≥ 1` has a `k`-critical subgraph, which then has
the same chromatic number. -/
theorem exists_critical_subgraph_of_chromaticNumber [Finite V] {k : ℕ} (hk : 0 < k)
    (hG : G.chromaticNumber = k) :
    ∃ H : G.Subgraph, IsCritical H.coe k ∧ H.coe.chromaticNumber = k := by
  have hnc : ¬ G.Colorable (k - 1) := by
    intro hc
    have := hc.chromaticNumber_le
    rw [hG] at this
    have := ENat.natCast_le_natCast.mp this
    omega
  obtain ⟨H, hH⟩ := exists_critical_subgraph hk hnc
  exact ⟨H, hH, hH.chromaticNumber⟩

end AlbertsonComb

#print axioms AlbertsonComb.IsCritical.chromaticNumber
#print axioms AlbertsonComb.IsCritical.le_degree
#print axioms AlbertsonComb.IsCritical.card_edges
#print axioms AlbertsonComb.exists_critical_subgraph_of_chromaticNumber
