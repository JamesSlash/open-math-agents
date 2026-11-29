/-
# Gallai's theorem (E5) and the join decomposition with factor sizes (Sadhu, Lemma 2.5)

T. Gallai, Kritische Graphen II (1963); proof after M. Stehlík (JCTB 89, 2003) as presented by
M. Stiebitz, P. Storch, B. Toft (J. Comb. 7, 2016), Theorem 6.4.
-/
import AlbertsonComb.Gallai4

open Finset

set_option linter.unusedSectionVars false

namespace AlbertsonComb

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}

/-- In a `k`-critical graph every vertex is a singleton class of some `k`-colouring. -/
theorem IsCritical.exists_iso (h : IsCritical G k) (v : V) :
    ∃ g : G.Coloring (Fin k), Iso1 g v := by
  obtain ⟨hk, -, hsub⟩ := h
  obtain ⟨c⟩ := hsub _ (delV_ne_top (G := G) v)
  let c' : (delV G v).coe.Coloring (Option (Fin (k - 1))) :=
    (SimpleGraph.recolorOfEmbedding _ ⟨some, Option.some_injective _⟩) c
  let g0 := extendColoring v c' none (by intro w hw _; simp [c'])
  obtain ⟨e⟩ : Nonempty (Option (Fin (k - 1)) ↪ Fin k) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  refine ⟨SimpleGraph.recolorOfEmbedding G e g0, fun y hy => ?_⟩
  have hy' : g0 y = g0 v := e.injective hy
  by_contra hne
  have h1 : g0 v = none := by simp [g0, extendColoring_apply]
  have h2 : g0 y ≠ none := by simp [g0, extendColoring_apply, hne, c']
  exact h2 (hy'.trans h1)

/-- **Stehlík's theorem.** If `G` is `k`-critical with connected complement, then for every
vertex `v` there is a `k`-colouring whose only singleton class is `{v}`. -/
theorem stehlik (h : IsCritical G k) (hconn : Gᶜ.Connected) (v : V) :
    ∃ f : G.Coloring (Fin k), isoSet f = {v} := by
  have hnc := h.2.1
  have hex := h.exists_iso
  obtain ⟨f, hext⟩ := exists_extreme (hex v)
  refine ⟨f, ?_⟩
  ext x
  simp only [mem_singleton, mem_isoSet]
  refine ⟨fun hx => ?_, fun hx => hx ▸ hext.1⟩
  by_contra hxv
  obtain ⟨f', -, heq⟩ := claim643 hnc hex hconn f hext x
  have : x ∈ (isoSet f).erase v := mem_erase.mpr ⟨hxv, mem_isoSet.mpr hx⟩
  rw [← heq] at this
  exact (mem_erase.mp this).1 rfl

/-- **Gallai's theorem (E5).** A `k`-critical graph with connected complement has at least
`2k - 1` vertices. -/
theorem gallai (h : IsCritical G k) (hconn : Gᶜ.Connected) : 2 * k - 1 ≤ Fintype.card V := by
  have hnc := h.2.1
  obtain ⟨v⟩ := hconn.nonempty
  obtain ⟨f, hf⟩ := stehlik h hconn v
  have hsurj := image_eq_univ hnc f
  have hfib : ∀ c, c ≠ f v → 2 ≤ (univ.filter (fun x => f x = c)).card := by
    intro c hc
    by_contra hlt
    obtain ⟨x, -, hx⟩ := Finset.mem_image.mp (hsurj ▸ Finset.mem_univ c : c ∈ univ.image f)
    have hiso : Iso1 f x := by
      intro y hy
      exact Finset.card_le_one.mp (Nat.le_of_lt_succ (Nat.lt_of_not_le hlt)) y (by simp [hy, hx]) x (by simp [hx])
    have : x ∈ isoSet f := mem_isoSet.mpr hiso
    rw [hf, mem_singleton] at this
    exact hc (this ▸ hx.symm)
  have hsum := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset V)) (t := univ)
    (f := f) (fun _ _ => Finset.mem_univ _)
  rw [card_univ] at hsum
  rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (f v))]
  have h1 : 1 ≤ (univ.filter (fun x => f x = f v)).card :=
    Finset.card_pos.mpr ⟨v, by simp⟩
  have h2 : (univ.erase (f v)).card • 2 ≤
      ∑ c ∈ univ.erase (f v), (univ.filter (fun x => f x = c)).card :=
    Finset.card_nsmul_le_sum _ _ _ (fun c hc => hfib c (Finset.ne_of_mem_erase hc))
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), card_univ, Fintype.card_fin,
    smul_eq_mul] at h2
  have h3 : (univ.filter (fun x => f x = f v)).card = (filter (fun x => f x = f v) univ).card :=
    rfl
  omega

/-- Contrapositive: a `k`-critical graph (`k ≥ 1`) on at most `2k - 2` vertices has a
disconnected complement. -/
theorem compl_not_connected_of_card_le (h : IsCritical G k) (hn : Fintype.card V ≤ 2 * k - 2) :
    ¬ Gᶜ.Connected := fun hc => by
  have := gallai h hc
  have := h.1
  omega

/-- **Sadhu, Lemma 2.5 (Gallai join).** A `k`-critical graph on `n ≤ 2k - 2` vertices is the
join of two nonempty induced subgraphs which are `a`- and `b`-critical with `a + b = k`. -/
theorem gallai_join (h : IsCritical G k) (hn : Fintype.card V ≤ 2 * k - 2) :
    ∃ S : Set V, S.Nonempty ∧ Sᶜ.Nonempty ∧ (∀ x ∈ S, ∀ y ∉ S, G.Adj x y) ∧
      ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = k ∧
        IsCritical (G.induce S) a ∧ IsCritical (G.induce Sᶜ) b :=
  h.decompose_of_compl_not_connected (compl_not_connected_of_card_le h hn)

/-- **Factor sizes.** A critical factor with connected complement (an indecomposable factor
of the Gallai decomposition) on `n_i` vertices with index `k_i` has `n_i ≥ 2 k_i - 1`. -/
theorem factor_size {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W} {a : ℕ}
    (h : IsCritical H a) (hconn : Hᶜ.Connected) : 2 * a - 1 ≤ Fintype.card W :=
  gallai h hconn

end AlbertsonComb

#print axioms AlbertsonComb.stehlik
#print axioms AlbertsonComb.gallai
#print axioms AlbertsonComb.gallai_join
