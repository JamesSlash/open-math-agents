/-
# Near range VII: **Sadhu, Lemma 4.3 (reserved routing)** and the smoothing interface

`ReservedImmersion G r c b` packages a weak immersion of `K_r` in `G`:
* branch set `br` (`r` vertices), non-branch set `W = brᶜ` (`c` vertices),
* a routing pool `P ⊆ br` and a reserve `B ⊆ br` (disjoint, `|B| = b`), `W × B ⊆ E(G)`,
* for each pair of distinct branch vertices a route (vertex list) which is a path in `G`
  between them; direct edge iff adjacent, else internal vertices `[x]` or `[x, p, y]` with
  `x, y ∈ W`, `p ∈ P`;
* the routes are pairwise edge-disjoint and avoid every edge of `W × B` (an unused `K_{c,b}`);
* `4τ ≤ c(c+1)` (`τ` nontrivial routes), passage counts as needed for Sadhu's Lemma 4.4.

`reserved_routing` constructs one for every `r`-critical `G` on `r + c` vertices, `c ≥ 1`,
`b = r - (c+1) - ⌊3(c+1)/2⌋ ≥ 0`. (Gallai factors from the components of `Gᶜ`, Lemma 4.1,
private entrance maps, Shannon's theorem, the pool inequality; Fox–Pach–Suk, SoCG 2025, §2.)

`SmoothingHyp` is the drawing-side smoothing step (Sadhu, Lemma 4.4) stated as an explicit
hypothesis, relative to a crossing-number functional on graphs on `V`.
-/
import AlbertsonComb.Routing6

open Finset Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace AlbertsonComb

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A reserved weak immersion of `K_r` (Sadhu, Lemma 4.3). -/
structure ReservedImmersion (G : SimpleGraph V) (r c b : ℕ) where
  br : Finset V
  P : Finset V
  B : Finset V
  route : Sym2 V → List V
  card_br : #br = r
  card_W : #brᶜ = c
  P_sub : P ⊆ br
  B_sub : B ⊆ br
  disj_PB : Disjoint P B
  card_B : #B = b
  reserve_adj : ∀ w ∉ br, ∀ z ∈ B, G.Adj w z
  ends_ok : ∀ u ∈ br, ∀ v ∈ br, u ≠ v →
    ((route s(u, v)).head? = some u ∧ (route s(u, v)).getLast? = some v) ∨
    ((route s(u, v)).head? = some v ∧ (route s(u, v)).getLast? = some u)
  walk : ∀ e ∈ pairs br, (route e).IsChain G.Adj
  nodup : ∀ e ∈ pairs br, (route e).Nodup
  inner_ok : ∀ e ∈ pairs br, (e ∈ G.edgeSet → inner (route e) = []) ∧
    (e ∉ G.edgeSet → (∃ x ∉ br, inner (route e) = [x]) ∨
      ∃ x ∉ br, ∃ p ∈ P, ∃ y ∉ br, inner (route e) = [x, p, y])
  edge_disj : ∀ e₁ ∈ pairs br, ∀ e₂ ∈ pairs br, e₁ ≠ e₂ →
    ∀ s ∈ ledges (route e₁), s ∉ ledges (route e₂)
  reserve : ∀ e ∈ pairs br, ∀ w ∉ br, ∀ z ∈ B, s(w, z) ∉ ledges (route e)
  ntriv : 4 * #((pairs br).filter (· ∉ G.edgeSet)) ≤ c * (c + 1)
  pass_W : ∀ x ∉ br, #((pairs br).filter (fun e => x ∈ inner (route e))) ≤ c + 1
  sum_W : ∑ x ∈ brᶜ, #((pairs br).filter (fun e => x ∈ inner (route e))) ≤
    2 * #((pairs br).filter (· ∉ G.edgeSet))
  pass_P : ∀ p ∈ P, 2 * #((pairs br).filter (fun e => p ∈ inner (route e))) ≤ c
  sum_P : ∑ p ∈ P, #((pairs br).filter (fun e => p ∈ inner (route e))) ≤
    #((pairs br).filter (· ∉ G.edgeSet))

variable {G : SimpleGraph V} {r : ℕ}

/-- **Sadhu, Lemma 4.3 (reserved routing).** -/
theorem reserved_routing (h : IsCritical G r) (hc : 1 ≤ Fintype.card V - r)
    (hb : (Fintype.card V - r + 1) + 3 * (Fintype.card V - r + 1) / 2 ≤ r) :
    Nonempty (ReservedImmersion G r (Fintype.card V - r)
      (r - (Fintype.card V - r + 1) - 3 * (Fintype.card V - r + 1) / 2)) := by
  set c := Fintype.card V - r with hcdef
  set bb := r - (c + 1) - 3 * (c + 1) / 2 with hbb
  have hpool := (pool h hc).resolve_right (by omega)
  obtain ⟨P0, hP0S, hP0c⟩ := exists_subset_card_eq (s := Sg (G := G))
    (n := 3 * qmax (G := G) / 2) (by omega)
  obtain ⟨B, hBS, hBc⟩ := exists_subset_card_eq (s := Sg (G := G) \ P0) (n := bb)
    (by rw [card_sdiff_of_subset hP0S]; omega)
  let pv : Fin (3 * qmax (G := G) / 2) → V := fun i => (P0.equivFin.symm (Fin.cast hP0c.symm i)).1
  have hpvP : ∀ i, pv i ∈ P0 := fun i => (P0.equivFin.symm (Fin.cast hP0c.symm i)).2
  have hP : ∀ i, pv i ∈ Sg (G := G) := fun i => hP0S (hpvP i)
  have hinj : Function.Injective pv := fun i j e =>
    Fin.cast_injective _ (P0.equivFin.symm.injective (Subtype.ext e))
  have hB : B ⊆ Sg (G := G) := fun z hz => (mem_sdiff.mp (hBS hz)).1
  have hPB : ∀ i, pv i ∉ B := fun i hi => (mem_sdiff.mp (hBS hi)).2 (hpvP i)
  have hP0br : P0 ⊆ br h := fun p hp => Sg_sub h (hP0S hp)
  refine ⟨{
    br := br h, P := P0, B := B, route := route h pv
    card_br := card_br h
    card_W := card_W h
    P_sub := hP0br
    B_sub := fun z hz => Sg_sub h (hB hz)
    disj_PB := disjoint_left.mpr fun p hp hpB => (mem_sdiff.mp (hBS hpB)).2 hp
    card_B := hBc
    reserve_adj := fun w hw z hz => by
      by_contra hn
      have hwz : w ≠ z := fun e => hw (e ▸ Sg_sub h (hB hz))
      exact hwz (singleton_eq (mem_filter.mp (hB hz)).2 (cmp_eq_of_not_adj hwz hn))
    ends_ok := fun u hu v hv huv => by
      have hout := out_eq s(u, v)
      have hr : route h pv s(u, v) = R h pv (Quot.out s(u, v)).1 (Quot.out s(u, v)).2 := rfl
      rcases Sym2.eq_iff.mp hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; rw [hr, ← h1, ← h2]; exact R_ends h pv hu hv huv
      · right; rw [hr, ← h1, ← h2]; exact R_ends h pv hv hu huv.symm
    walk := fun e he => by
      obtain ⟨ha, hb, hab⟩ := out_mem h he; exact R_chain h pv hP ha hb hab
    nodup := fun e he => by
      obtain ⟨ha, hb, hab⟩ := out_mem h he; exact R_nodup h pv hP ha hb hab
    inner_ok := fun e he => by
      obtain ⟨ha, hb, hab⟩ := out_mem h he
      obtain ⟨i1, i2, i3⟩ := R_inner h pv ha hb hab
      have hE : e ∈ G.edgeSet ↔ G.Adj (Quot.out e).1 (Quot.out e).2 := by
        conv_lhs => rw [out_eq e]
        exact SimpleGraph.mem_edgeSet G
      refine ⟨fun he' => i1 (hE.mp he'), fun he' => ?_⟩
      have hn : ¬ G.Adj (Quot.out e).1 (Quot.out e).2 := fun e' => he' (hE.mpr e')
      have hf := nadj_facts h ha hb hab hn
      by_cases hF : F h (Quot.out e).1 (Quot.out e).2 = F h (Quot.out e).2 (Quot.out e).1
      · exact Or.inl ⟨_, hf.2.2.2.1, i2 hn hF⟩
      · obtain ⟨hJ, hcv⟩ := colv_facts h pv hP ha hb hab hn hF
        exact Or.inr ⟨_, hf.2.2.2.1, _, hcv ▸ hpvP _, _, hf.2.2.2.2.1, i3 hn hF⟩
    edge_disj := fun e1 he1 e2 he2 hne => route_disjoint h pv hP hinj he1 he2 hne
    reserve := fun e he w hw z hz => route_reserve h pv hP hB hPB he hw hz
    ntriv := by rw [pairs_filter_eq]; exact ntriv_count h
    pass_W := fun x hx => pass_W h pv hP hx
    sum_W := sum_W h pv hP
    pass_P := fun p hp => pass_P h pv hP hinj (hP0br hp)
    sum_P := sum_P h pv hP P0 hP0br }⟩

/-- The union of the routes, as a graph on `V`. -/
def ReservedImmersion.pathGraph {G : SimpleGraph V} {r c b : ℕ} (I : ReservedImmersion G r c b) :
    SimpleGraph V :=
  SimpleGraph.fromEdgeSet {s | ∃ e ∈ pairs I.br, s ∈ ledges (I.route e)}

/-- **Smoothing (Sadhu, Lemma 4.4), as an explicit hypothesis.** For a crossing-number
functional `crV` on graphs on `V` and `crK = cr(K_r)`: every reserved immersion's path union
smooths to a drawing of `K_r` with at most `Λ(r,c) = (2r+5c-4)/4 · ⌊c(c+1)/4⌋` extra crossings. -/
def SmoothingHyp (G : SimpleGraph V) (r c b : ℕ) (crV : SimpleGraph V → ℕ) (crK : ℕ) : Prop :=
  ∀ I : ReservedImmersion G r c b,
    4 * crK ≤ 4 * crV I.pathGraph + (2 * r + 5 * c - 4) * (c * (c + 1) / 4)

end AlbertsonComb

#print axioms AlbertsonComb.reserved_routing
#print axioms AlbertsonComb.Shannon.shannon
#print axioms AlbertsonComb.avg_branch
#print axioms AlbertsonComb.route_disjoint
#print axioms AlbertsonComb.route_reserve
