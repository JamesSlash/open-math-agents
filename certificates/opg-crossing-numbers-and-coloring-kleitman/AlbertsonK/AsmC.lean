/-
# Assembly, part C: the drawing of `K_r` and its crossings (proof of `LocalSmoothing`)
-/
import AlbertsonK.AsmB

open Set Schoenflies OMA.S_opg_crossing_numbers_and_coloring AlbertsonComb

set_option linter.unusedSectionVars false

noncomputable section

namespace AlbertsonK

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {r : ℕ} (W : WeakImm G r)

/-- Branch vertices, indexed by `Fin r`. -/
def emb (i : Fin r) : V := (W.br.equivFin.symm (i.cast W.card_br.symm) : V)

lemma emb_injective : Function.Injective (emb W) := by
  intro i j h
  have := Subtype.ext h
  have := W.br.equivFin.symm.injective this
  exact Fin.cast_injective _ this

lemma emb_mem (i : Fin r) : emb W i ∈ W.br := (W.br.equivFin.symm _).2

/-- The pair of branch vertices of an edge of `K_r`. -/
def pr (e : Sym2 (Fin r)) : Sym2 V := Sym2.map (emb W) e

lemma pr_injective : Function.Injective (pr W) := Sym2.map.injective (emb_injective W)

lemma pr_mem (e : (⊤ : SimpleGraph (Fin r)).edgeSet) : pr W e.1 ∈ pairs W.br := by
  obtain ⟨⟨i, j⟩, hij⟩ := Quot.exists_rep e.1
  have he := e.2
  rw [← hij] at he ⊢
  have hne : i ≠ j := (SimpleGraph.top_adj i j).mp he
  show s(emb W i, emb W j) ∈ pairs W.br
  rw [mem_pairs_mk]
  exact ⟨emb_mem W i, emb_mem W j, fun h => hne (emb_injective W h)⟩

lemma getLast?_lastP' (a b : V) (rest : List V) : (a :: b :: rest).getLast? = some (lastP' b rest) := by
  rw [List.getLast?_eq_getLast (by simp)]; simp [lastP']

/-- Shape of the route of an edge of `K_r`. -/
lemma route_form (e : (⊤ : SimpleGraph (Fin r)).edgeSet) :
    ∃ a b rest i j, W.route (pr W e.1) = a :: b :: rest ∧ e.1 = s(i, j) ∧ emb W i = a ∧
      emb W j = lastP' b rest := by
  obtain ⟨⟨i, j⟩, hij⟩ := Quot.exists_rep e.1
  have he := e.2
  rw [← hij] at he
  have hne : i ≠ j := (SimpleGraph.top_adj i j).mp he
  have hne' : emb W i ≠ emb W j := fun h => hne (emb_injective W h)
  have hpr : pr W e.1 = s(emb W i, emb W j) := by rw [← hij]; rfl
  have key : ∀ u v : V, u ≠ v → (W.route (pr W e.1)).head? = some u →
      (W.route (pr W e.1)).getLast? = some v →
      ∃ a b rest, W.route (pr W e.1) = a :: b :: rest ∧ a = u ∧ lastP' b rest = v := by
    intro u v huv h1 h2
    rcases hr : W.route (pr W e.1) with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · rw [hr] at h1; simp at h1
    · rw [hr] at h1 h2; simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at h1 h2
      exact (huv (h1.symm.trans h2)).elim
    · rw [hr] at h1 h2
      rw [getLast?_lastP'] at h2
      simp only [List.head?_cons, Option.some.injEq] at h1 h2
      exact ⟨a, b, rest, rfl, h1, h2⟩
  rcases W.ends_ok _ (emb_mem W i) _ (emb_mem W j) hne' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← hpr] at h1 h2
    obtain ⟨a, b, rest, hr, ha, hl⟩ := key _ _ hne' h1 h2
    exact ⟨a, b, rest, i, j, hr, hij.symm, ha.symm, hl.symm⟩
  · rw [← hpr] at h1 h2
    obtain ⟨a, b, rest, hr, ha, hl⟩ := key _ _ hne'.symm h1 h2
    exact ⟨a, b, rest, j, i, hr, by rw [← hij, Sym2.eq_swap], ha.symm, hl.symm⟩

lemma ledges_adj : ∀ {l : List V}, l.IsChain G.Adj → ∀ {g : Sym2 V}, g ∈ ledges l →
    ∃ a b, g = s(a, b) ∧ G.Adj a b
  | [], _, _, h => by simp [ledges] at h
  | [_], _, _, h => by simp [ledges] at h
  | a :: b :: rest, hc, g, h => by
    simp only [ledges, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨a, b, rfl, (List.isChain_cons_cons.mp hc).1⟩
    · exact ledges_adj (List.isChain_cons_cons.mp hc).2 h

lemma mem_pathGraph {E : Sym2 V} (hE : E ∈ pairs W.br) {g : Sym2 V} (hg : g ∈ ledges (W.route E)) :
    g ∈ W.pathGraph.edgeSet := by
  obtain ⟨a, b, rfl, hab⟩ := ledges_adj (W.walk E hE) hg
  rw [WeakImm.pathGraph, SimpleGraph.edgeSet_fromEdgeSet]
  exact ⟨⟨E, hE, hg⟩, by simpa using hab.ne⟩

lemma chain_H : ∀ {l : List V}, l.IsChain G.Adj → ∀ {E : Sym2 V}, E ∈ pairs W.br →
    (∀ g ∈ ledges l, g ∈ ledges (W.route E)) → l.IsChain W.pathGraph.Adj
  | [], _, _, _, _ => List.IsChain.nil
  | [_], _, _, _, _ => List.isChain_singleton _
  | a :: b :: rest, hc, E, hE, hsub => by
    refine List.isChain_cons_cons.mpr ⟨?_, chain_H (List.isChain_cons_cons.mp hc).2 hE
      (fun g hg => hsub g (by simp [ledges, hg]))⟩
    have := mem_pathGraph W hE (hsub s(a, b) (by simp [ledges]))
    exact this

lemma route_chain {E : Sym2 V} (hE : E ∈ pairs W.br) : (W.route E).IsChain W.pathGraph.Adj :=
  chain_H W (W.walk E hE) hE (fun _ h => h)

lemma owner_unique {E E' : Sym2 V} (hE : E ∈ pairs W.br) (hE' : E' ∈ pairs W.br) {g : Sym2 V}
    (h : g ∈ ledges (W.route E)) (h' : g ∈ ledges (W.route E')) : E = E' := by
  by_contra hne; exact W.edge_disj E hE E' hE' hne g h h'

end AlbertsonK

#print axioms AlbertsonK.route_form
#print axioms AlbertsonK.route_chain
