import Albertson.KPlanar
import Albertson.PlaneCharge
import Albertson.Resolve

/-!
# The 1-planar density bound `m ≤ 4(n−2)`

Resolve the crossings of a 1-planar drawing (without adjacent crossings) one at a time
with `Resolve.drawing`; each new vertex is a *dummy*. The quantity
`4·e_RR + 6·e_RD − 16·|V|` does not change under a resolution: two real–real edges become
four real–dummy edges and one vertex is added. When no crossings remain, `plane_charge`
gives `4·e_RR + 6·e_RD + 32 ≤ 16·|V|`. At the start every vertex is real and there are no
dummy edges, so `4m + 32 ≤ 16n`.
-/

set_option linter.unusedSectionVars false

open Classical
noncomputable section

namespace OMA.AlbertsonFoundations.Density1

open Finset KPlanar Resolve PlaneCharge

section Step

variable {W : Type*} [Fintype W] {H : SimpleGraph W} [Fintype H.edgeSet]
  (D : OrdinaryPolygonalDrawing H) {x : EuclideanSpace ℝ (Fin 2)} {g₁ g₂ : H.edgeFinset}
  (hx₁ : x ∈ (D.edgeArc g₁).relativeInterior) (hx₂ : x ∈ (D.edgeArc g₂).relativeInterior)
  (h12 : g₁ ≠ g₂) (hdisj : ∀ v, v ∈ g₁.1 → v ∉ g₂.1)

lemma owner_new {e : E' g₁ g₂} (h : IsNew e.1) : owner g₁ g₂ e = g₁ ∨ owner g₁ g₂ e = g₂ := by
  unfold owner; rw [dif_pos h]; split_ifs <;> simp

lemma owner_old {e : E' g₁ g₂} (h : ¬ IsNew e.1) : owner g₁ g₂ e = oldE h := by
  unfold owner; rw [dif_neg h]

lemma ec_sub (e : E' g₁ g₂) :
    edgeCrossings (drawing D hx₁ hx₂ h12 hdisj) e ⊆ (edgeCrossings D (owner g₁ g₂ e)).erase x := by
  intro p hp
  unfold edgeCrossings at hp ⊢
  rw [mem_filter] at hp
  obtain ⟨hpc, hpr⟩ := hp
  have hpc' : p ∈ D.crossingSet.erase x := hpc
  have r := arc_relint D hx₁ hx₂ h12 e hpr
  rw [mem_erase] at hpc' ⊢
  exact ⟨hpc'.1, mem_filter.mpr ⟨hpc'.2, r.1⟩⟩

/-- The real predicate after resolving: the new vertex is a dummy. -/
def R' (R : W → Prop) : Option W → Prop := fun o => ∃ w, o = some w ∧ R w

@[simp] lemma R'_none (R : W → Prop) : ¬ R' R none := by simp [R']
@[simp] lemma R'_some (R : W → Prop) (w : W) : R' R (some w) ↔ R w := by simp [R']

lemma reach_of_adj {u v : W} (h : H.Adj u v) :
    (H' H g₁.1 g₂.1).Reachable (some u) (some v) := by
  by_cases h1 : s(u, v) = g₁.1
  · have hu : u ∈ g₁.1 := h1 ▸ Sym2.mem_mk_left u v
    have hv : v ∈ g₁.1 := h1 ▸ Sym2.mem_mk_right u v
    have a1 : (H' H g₁.1 g₂.1).Adj (some u) none :=
      (show (H' H g₁.1 g₂.1).Adj none (some u) from Or.inl hu).symm
    have a2 : (H' H g₁.1 g₂.1).Adj none (some v) := Or.inl hv
    exact a1.reachable.trans a2.reachable
  by_cases h2 : s(u, v) = g₂.1
  · have hu : u ∈ g₂.1 := h2 ▸ Sym2.mem_mk_left u v
    have hv : v ∈ g₂.1 := h2 ▸ Sym2.mem_mk_right u v
    have a1 : (H' H g₁.1 g₂.1).Adj (some u) none :=
      (show (H' H g₁.1 g₂.1).Adj none (some u) from Or.inr hu).symm
    have a2 : (H' H g₁.1 g₂.1).Adj none (some v) := Or.inr hv
    exact a1.reachable.trans a2.reachable
  exact SimpleGraph.Adj.reachable (show (H' H g₁.1 g₂.1).Adj (some u) (some v) from ⟨h, h1, h2⟩)

lemma connected' (hc : H.Connected) : (H' H g₁.1 g₂.1).Connected := by
  have hr : ∀ u v : W, (H' H g₁.1 g₂.1).Reachable (some u) (some v) := by
    intro u v
    obtain ⟨p⟩ := hc.preconnected u v
    induction p with
    | nil => rfl
    | cons h _ ih => exact (reach_of_adj h).trans ih
  obtain ⟨a, b, ha⟩ : ∃ a b, g₁.1 = s(a, b) :=
    ⟨(Quot.out g₁.1).1, (Quot.out g₁.1).2, (Quot.out_eq _).symm⟩
  have hna : (H' H g₁.1 g₂.1).Reachable none (some a) :=
    SimpleGraph.Adj.reachable (show (H' H g₁.1 g₂.1).Adj none (some a) from
      Or.inl (ha ▸ Sym2.mem_mk_left a b))
  rw [SimpleGraph.connected_iff]
  refine ⟨fun o₁ o₂ => ?_, ⟨none⟩⟩
  rcases o₁ with _ | u <;> rcases o₂ with _ | v
  · rfl
  · exact hna.trans (hr a v)
  · exact (hr u a).trans hna.symm
  · exact hr u v

lemma map_some_inj : Function.Injective (Sym2.map (Option.some : W → Option W)) :=
  Sym2.map.injective (Option.some_injective W)

lemma none_not_mem_map (f : Sym2 W) : none ∉ f.map some := by
  rw [Sym2.mem_map]; rintro ⟨a, -, h⟩; exact absurd h (by simp)

lemma mem_E'_of_old (f : H.edgeFinset) (h1 : f.1 ≠ g₁.1) (h2 : f.1 ≠ g₂.1) :
    f.1.map some ∈ E' g₁ g₂ := by
  obtain ⟨f, hf⟩ := f
  revert hf h1 h2
  induction f using Sym2.ind with
  | h u v =>
  intro hf h1 h2
  exact SimpleGraph.mem_edgeFinset.mpr ⟨SimpleGraph.mem_edgeFinset.mp hf, h1, h2⟩

lemma isNew_iff_none {e : E' g₁ g₂} : IsNew e.1 ↔ none ∈ e.1 := by
  constructor
  · rintro ⟨u, hu⟩; rw [hu]; exact Sym2.mem_mk_left _ _
  · intro h
    by_contra hn
    rw [(oldE_spec hn).2.2] at h
    exact none_not_mem_map _ h

lemma count_RR (h12 : g₁ ≠ g₂) (R : W → Prop) (hR1 : ∀ v ∈ g₁.1, R v) (hR2 : ∀ v ∈ g₂.1, R v) :
    ((E' g₁ g₂).filter fun e => ∀ v ∈ e, R' R v).card + 2 =
      (H.edgeFinset.filter fun e => ∀ v ∈ e, R v).card := by
  have hne : g₁.1 ≠ g₂.1 := fun h => h12 (Subtype.ext h)
  have heq : ((E' g₁ g₂).filter fun e => ∀ v ∈ e, R' R v) =
      (((H.edgeFinset.filter fun e => ∀ v ∈ e, R v).erase g₁.1).erase g₂.1).map
        ⟨Sym2.map some, map_some_inj⟩ := by
    ext e
    simp only [mem_filter, mem_map, mem_erase, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨he, hR⟩
      have hn : ¬ IsNew (⟨e, he⟩ : E' g₁ g₂).1 := fun hn => by
        rw [isNew_iff_none] at hn; exact R'_none R (hR _ hn)
      obtain ⟨n1, n2, hfe⟩ := oldE_spec hn
      refine ⟨(oldE hn).1, ⟨n2, n1, (oldE hn).2, fun v hv => ?_⟩, hfe.symm⟩
      have := hR (some v) (by rw [show e = _ from hfe]; exact Sym2.mem_map.mpr ⟨v, hv, rfl⟩)
      simpa using this
    · rintro ⟨f, ⟨n2, n1, hf, hR⟩, rfl⟩
      refine ⟨mem_E'_of_old ⟨f, hf⟩ n1 n2, fun v hv => ?_⟩
      obtain ⟨w, hw, rfl⟩ := Sym2.mem_map.mp hv
      simpa using hR w hw
  rw [heq, card_map, card_erase_of_mem, card_erase_of_mem]
  · have : 0 < (H.edgeFinset.filter fun e => ∀ v ∈ e, R v).card :=
      card_pos.mpr ⟨g₁.1, mem_filter.mpr ⟨g₁.2, hR1⟩⟩
    have : 1 < (H.edgeFinset.filter fun e => ∀ v ∈ e, R v).card := by
      rw [← card_erase_add_one (mem_filter.mpr ⟨g₁.2, hR1⟩)]
      have : 0 < ((H.edgeFinset.filter fun e => ∀ v ∈ e, R v).erase g₁.1).card :=
        card_pos.mpr ⟨g₂.1, mem_erase.mpr ⟨hne.symm, mem_filter.mpr ⟨g₂.2, hR2⟩⟩⟩
      omega
    omega
  · exact mem_filter.mpr ⟨g₁.2, hR1⟩
  · exact mem_erase.mpr ⟨hne.symm, mem_filter.mpr ⟨g₂.2, hR2⟩⟩

lemma count_RD (hdisj : ∀ v, v ∈ g₁.1 → v ∉ g₂.1) (R : W → Prop) (hR1 : ∀ v ∈ g₁.1, R v) (hR2 : ∀ v ∈ g₂.1, R v) :
    ((E' g₁ g₂).filter fun e => ¬ ∀ v ∈ e, R' R v).card =
      (H.edgeFinset.filter fun e => ¬ ∀ v ∈ e, R v).card + 4 := by
  obtain ⟨a, b, hab⟩ : ∃ a b, g₁.1 = s(a, b) :=
    ⟨(Quot.out g₁.1).1, (Quot.out g₁.1).2, (Quot.out_eq _).symm⟩
  obtain ⟨c, d, hcd⟩ : ∃ c d, g₂.1 = s(c, d) :=
    ⟨(Quot.out g₂.1).1, (Quot.out g₂.1).2, (Quot.out_eq _).symm⟩
  have nab : a ≠ b := by
    intro h; have := SimpleGraph.mem_edgeFinset.mp g₁.2; rw [hab, h] at this; simp at this
  have ncd : c ≠ d := by
    intro h; have := SimpleGraph.mem_edgeFinset.mp g₂.2; rw [hcd, h] at this; simp at this
  have ha : a ∈ g₁.1 := hab ▸ Sym2.mem_mk_left a b
  have hb : b ∈ g₁.1 := hab ▸ Sym2.mem_mk_right a b
  have hc : c ∈ g₂.1 := hcd ▸ Sym2.mem_mk_left c d
  have hd : d ∈ g₂.1 := hcd ▸ Sym2.mem_mk_right c d
  have hac : a ≠ c := fun h => hdisj a ha (h ▸ hc)
  have had : a ≠ d := fun h => hdisj a ha (h ▸ hd)
  have hbc : b ≠ c := fun h => hdisj b hb (h ▸ hc)
  have hbd : b ≠ d := fun h => hdisj b hb (h ▸ hd)
  have hmem : ∀ u, u ∈ ({a, b, c, d} : Finset W) ↔ u ∈ g₁.1 ∨ u ∈ g₂.1 := by
    intro u; rw [hab, hcd]; simp [Sym2.mem_iff, or_assoc]
  have h4 : ({a, b, c, d} : Finset W).card = 4 := by
    rw [card_insert_of_notMem (by simp [nab, hac, had]),
      card_insert_of_notMem (by simp [hbc, hbd]), card_pair ncd]
  let newE : W ↪ Sym2 (Option W) := ⟨fun u => s(none, some u), fun u v h => by
    simp only [Sym2.eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨h, -⟩
    · exact Option.some.inj h
    · exact absurd h (by simp)⟩
  have heq : ((E' g₁ g₂).filter fun e => ¬ ∀ v ∈ e, R' R v) =
      ((H.edgeFinset.filter fun e => ¬ ∀ v ∈ e, R v).map ⟨Sym2.map some, map_some_inj⟩) ∪
        ({a, b, c, d} : Finset W).map newE := by
    ext e
    simp only [mem_filter, mem_union, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨he, hR⟩
      by_cases hn : IsNew (⟨e, he⟩ : E' g₁ g₂).1
      · right
        refine ⟨nu hn, (hmem _).mpr (nu_mem hn), ?_⟩
        exact (nu_spec hn).symm
      · left
        obtain ⟨n1, n2, hfe⟩ := oldE_spec hn
        refine ⟨(oldE hn).1, ⟨(oldE hn).2, fun hall => hR ?_⟩, hfe.symm⟩
        intro v hv
        rw [show e = _ from hfe] at hv
        obtain ⟨w, hw, rfl⟩ := Sym2.mem_map.mp hv
        simpa using hall w hw
    · rintro (⟨f, ⟨hf, hR⟩, rfl⟩ | ⟨u, hu, rfl⟩)
      · have n1 : f ≠ g₁.1 := fun h => hR (h ▸ hR1)
        have n2 : f ≠ g₂.1 := fun h => hR (h ▸ hR2)
        refine ⟨mem_E'_of_old ⟨f, hf⟩ n1 n2, fun hall => hR fun w hw => ?_⟩
        simpa using hall (some w) (Sym2.mem_map.mpr ⟨w, hw, rfl⟩)
      · refine ⟨mem_new ((hmem u).mp hu), fun hall => ?_⟩
        exact R'_none R (hall none (Sym2.mem_mk_left _ _))
  rw [heq, card_union_of_disjoint, card_map, card_map, h4]
  rw [disjoint_left]
  intro e h1 h2
  simp only [mem_map, Function.Embedding.coeFn_mk] at h1 h2
  obtain ⟨f, -, rfl⟩ := h1
  obtain ⟨u, -, hu⟩ := h2
  have : none ∈ f.map some := by rw [← hu]; exact Sym2.mem_mk_left _ _
  exact none_not_mem_map _ this

end Step

universe u

lemma adj_zero_of {V : Type*} [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (D : OrdinaryPolygonalDrawing G)
    (h : ∀ p ∈ D.crossingSet, ∀ e₁ e₂ : G.edgeFinset, e₁ ≠ e₂ → ∀ v, v ∈ e₁.1 → v ∈ e₂.1 →
      p ∈ (D.edgeArc e₁).relativeInterior → p ∈ (D.edgeArc e₂).relativeInterior → False) :
    D.adjacentEdgeCrossingCount = 0 := by
  rw [D.adjacentEdgeCrossingCount_eq, card_eq_zero, filter_eq_empty_iff]
  rintro p hp ⟨e₁, e₂, hne, ⟨v, hv1, hv2⟩, p1, p2⟩
  exact h p hp e₁ e₂ hne v hv1 hv2 p1 p2

/-- **Resolution induction.** For a connected graph with a 1-planar drawing without adjacent
crossings, whose vertices are marked real or dummy so that no edge joins two dummies and
only real–real edges are crossed: `4·e_RR + 6·e_RD + 32 ≤ 16·|V|`. -/
theorem charge_bound : ∀ (N : ℕ) (W : Type u) [Fintype W] (H : SimpleGraph W) [Fintype H.edgeSet]
    (D : OrdinaryPolygonalDrawing H) (R : W → Prop),
    D.crossingSet.card = N →
    (∀ u v, H.Adj u v → R u ∨ R v) →
    (∀ (e : H.edgeFinset) p, p ∈ edgeCrossings D e → ∀ v ∈ e.1, R v) →
    IsKPlanar D 1 → D.adjacentEdgeCrossingCount = 0 → H.Connected →
    3 ≤ Fintype.card W → 0 < H.edgeFinset.card →
    4 * (H.edgeFinset.filter fun e => ∀ v ∈ e, R v).card +
        6 * (H.edgeFinset.filter fun e => ¬ ∀ v ∈ e, R v).card + 32 ≤ 16 * Fintype.card W := by
  intro N
  induction N with
  | zero =>
    intro W _ H _ D R hN hNN _ _ _ hc hn hm
    exact plane_charge H D hN R hNN hc hn hm
  | succ N ih =>
    intro W _ H _ D R hN hNN hRR h1 hadj hc hn hm
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < D.crossingSet.card)
    obtain ⟨g₁, g₂, h12, hx₁, hx₂⟩ := (D.crossingSet_spec x).mp hx
    have hdisj : ∀ v, v ∈ g₁.1 → v ∉ g₂.1 := by
      intro v hv1 hv2
      have h0 := D.adjacentEdgeCrossingCount_eq
      rw [hadj, eq_comm, card_eq_zero] at h0
      have hmem : x ∈ D.crossingSet.filter (fun p =>
          ∃ e₁ e₂ : H.edgeFinset, e₁ ≠ e₂ ∧ (∃ v : W, v ∈ e₁.1 ∧ v ∈ e₂.1) ∧
            p ∈ (D.edgeArc e₁).relativeInterior ∧ p ∈ (D.edgeArc e₂).relativeInterior) :=
        mem_filter.mpr ⟨hx, _, _, h12, ⟨v, hv1, hv2⟩, hx₁, hx₂⟩
      rw [h0] at hmem; exact notMem_empty _ hmem
    have hxe₁ : x ∈ edgeCrossings D g₁ := by unfold edgeCrossings; exact mem_filter.mpr ⟨hx, hx₁⟩
    have hxe₂ : x ∈ edgeCrossings D g₂ := by unfold edgeCrossings; exact mem_filter.mpr ⟨hx, hx₂⟩
    have only : ∀ g, g = g₁ ∨ g = g₂ → ∀ p, p ∈ edgeCrossings D g → p = x := by
      rintro g (rfl | rfl) p hp
      · exact card_le_one.mp (h1 g) p hp x hxe₁
      · exact card_le_one.mp (h1 g) p hp x hxe₂
    have hR1 := hRR g₁ x hxe₁
    have hR2 := hRR g₂ x hxe₂
    obtain ⟨D', hD'⟩ : ∃ D', D' = drawing D hx₁ hx₂ h12 hdisj := ⟨_, rfl⟩
    have hcs : D'.crossingSet = D.crossingSet.erase x := by rw [hD']; rfl
    have harc : ∀ e, D'.edgeArc e = arc D g₁ g₂ hx₁ hx₂ e := by rw [hD']; intro e; rfl
    have hecs : ∀ e, edgeCrossings D' e ⊆ (edgeCrossings D (owner g₁ g₂ e)).erase x := by
      rw [hD']; exact ec_sub D hx₁ hx₂ h12 hdisj
    have hpos : 0 < (E' g₁ g₂).card := by
      obtain ⟨a, b, hab⟩ : ∃ a b, g₁.1 = s(a, b) :=
        ⟨(Quot.out g₁.1).1, (Quot.out g₁.1).2, (Quot.out_eq _).symm⟩
      exact card_pos.mpr ⟨_, mem_new (Or.inl (hab ▸ Sym2.mem_mk_left a b))⟩
    -- crossings of `D'` on an edge are crossings of `D` on its owner other than `x`
    have ec : ∀ (e : E' g₁ g₂) p, p ∈ edgeCrossings D' e →
        p ∈ edgeCrossings D (owner g₁ g₂ e) ∧ p ≠ x ∧ ¬ IsNew e.1 := by
      intro e p hp
      have h := mem_erase.mp (hecs e hp)
      refine ⟨h.2, h.1, fun hn => h.1 (only _ (owner_new hn) p h.2)⟩
    have := ih (Option W) (H' H g₁.1 g₂.1) D' (R' R) ?_ ?_ ?_ ?_ ?_ (connected' hc) ?_ ?_
    · have cRR := count_RR h12 R hR1 hR2
      have cRD := count_RD hdisj R hR1 hR2
      have hih : 4 * ((E' g₁ g₂).filter fun e => ∀ v ∈ e, R' R v).card +
          6 * ((E' g₁ g₂).filter fun e => ¬ ∀ v ∈ e, R' R v).card + 32 ≤
          16 * Fintype.card (Option W) := by convert this
      have := Fintype.card_option (α := W)
      omega
    · rw [hcs, card_erase_of_mem hx]; omega
    · intro a b hab
      rcases a with _ | a <;> rcases b with _ | b
      · exact absurd hab (by simp [H', rel])
      · right; rw [R'_some]
        rcases (hab : b ∈ g₁.1 ∨ b ∈ g₂.1) with h | h
        · exact hR1 b h
        · exact hR2 b h
      · left; rw [R'_some]
        rcases (hab : a ∈ g₁.1 ∨ a ∈ g₂.1) with h | h
        · exact hR1 a h
        · exact hR2 a h
      · have := hNN a b hab.1
        simpa using this
    · intro e p hp v hv
      obtain ⟨hpo, -, hn⟩ := ec e p hp
      rw [owner_old hn] at hpo
      have hfe := (oldE_spec hn).2.2
      rw [hfe] at hv
      obtain ⟨w, hw, rfl⟩ := Sym2.mem_map.mp hv
      rw [R'_some]
      exact hRR _ p hpo w hw
    · intro e
      calc (edgeCrossings D' e).card ≤ ((edgeCrossings D (owner g₁ g₂ e)).erase x).card :=
            card_le_card (hecs e)
        _ ≤ (edgeCrossings D (owner g₁ g₂ e)).card := card_erase_le
        _ ≤ 1 := h1 _
    · apply adj_zero_of
      intro p hp e₁ e₂ hne v hv1 hv2 p1 p2
      have q1 : p ∈ edgeCrossings D' e₁ := by unfold edgeCrossings; exact mem_filter.mpr ⟨hp, p1⟩
      have q2 : p ∈ edgeCrossings D' e₂ := by unfold edgeCrossings; exact mem_filter.mpr ⟨hp, p2⟩
      obtain ⟨r1, -, n1⟩ := ec e₁ p q1
      obtain ⟨r2, -, n2⟩ := ec e₂ p q2
      have ho : owner g₁ g₂ e₁ ≠ owner g₁ g₂ e₂ := fun ho => by
        rw [harc] at p1 p2
        exact Set.disjoint_left.mp (same_owner D hx₁ hx₂ h12 hne ho).2 p1 p2
      rw [owner_old n1] at r1 ho
      rw [owner_old n2] at r2 ho
      rw [(oldE_spec n1).2.2] at hv1
      rw [(oldE_spec n2).2.2] at hv2
      obtain ⟨w, hw1, rfl⟩ := Sym2.mem_map.mp hv1
      obtain ⟨w', hw2, hww⟩ := Sym2.mem_map.mp hv2
      cases Option.some.inj hww
      have h0 := D.adjacentEdgeCrossingCount_eq
      rw [hadj, eq_comm, card_eq_zero] at h0
      have hmem : p ∈ D.crossingSet.filter (fun p =>
          ∃ e₁ e₂ : H.edgeFinset, e₁ ≠ e₂ ∧ (∃ v : W, v ∈ e₁.1 ∧ v ∈ e₂.1) ∧
            p ∈ (D.edgeArc e₁).relativeInterior ∧ p ∈ (D.edgeArc e₂).relativeInterior) := by
        unfold edgeCrossings at r1 r2
        exact mem_filter.mpr ⟨(mem_filter.mp r1).1, _, _, ho, ⟨w, hw1, hw2⟩,
          (mem_filter.mp r1).2, (mem_filter.mp r2).2⟩
      rw [h0] at hmem; exact notMem_empty _ hmem
    · have := Fintype.card_option (α := W); omega
    · exact hpos

/-- **1-planar density, connected case.** -/
theorem density1_connected {V : Type u} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (D : OrdinaryPolygonalDrawing G) (hadj : D.adjacentEdgeCrossingCount = 0)
    (h1 : IsKPlanar D 1) (hc : G.Connected) (hn : 3 ≤ Fintype.card V) :
    G.edgeFinset.card + 8 ≤ 4 * Fintype.card V := by
  by_cases hm : G.edgeFinset.card = 0
  · omega
  have := charge_bound _ V G D (fun _ => True) rfl (fun _ _ _ => Or.inl trivial)
    (fun _ _ _ _ _ => trivial) h1 hadj hc hn (by omega)
  rw [show ∀ inst, @Finset.filter _ (fun e : Sym2 V => ∀ v ∈ e, True) inst G.edgeFinset =
      G.edgeFinset from fun inst => by ext; simp,
    show ∀ inst, @Finset.filter _ (fun e : Sym2 V => ¬ ∀ v ∈ e, True) inst G.edgeFinset = ∅
      from fun inst => by ext; simp, card_empty] at this
  omega

/-- Per-component budget `4k − 8` (or `k choose 2` for `k < 3`). -/
def budget4 (k : ℕ) : ℕ := if 3 ≤ k then 4 * k - 8 else k.choose 2

lemma budget4_le (k : ℕ) : budget4 k ≤ 4 * k := by
  unfold budget4; split_ifs with h
  · omega
  · interval_cases k <;> simp

lemma two_budget4_le {k : ℕ} (hk : ¬ 3 ≤ k) : 2 * budget4 k ≤ k := by
  unfold budget4; rw [if_neg hk]; interval_cases k <;> simp

lemma sum_budget4_le {ι : Type*} [Fintype ι] (n : ι → ℕ) (hN : 3 ≤ ∑ i, n i) :
    ∑ i, budget4 (n i) ≤ 4 * (∑ i, n i) - 8 := by
  by_cases hbig : ∃ i, 3 ≤ n i
  · obtain ⟨i, hi⟩ := hbig
    have h1 := Finset.add_sum_erase Finset.univ (fun j => budget4 (n j)) (Finset.mem_univ i)
    have h2 := Finset.add_sum_erase Finset.univ n (Finset.mem_univ i)
    have h3 : ∑ j ∈ Finset.univ.erase i, budget4 (n j) ≤ ∑ j ∈ Finset.univ.erase i, 4 * n j :=
      Finset.sum_le_sum fun j _ => budget4_le (n j)
    rw [← Finset.mul_sum] at h3
    have h4 : budget4 (n i) = 4 * n i - 8 := by simp [budget4, hi]
    omega
  · push Not at hbig
    have h : ∑ i, 2 * budget4 (n i) ≤ ∑ i, n i :=
      Finset.sum_le_sum fun i _ => two_budget4_le (by have := hbig i; omega)
    rw [← Finset.mul_sum] at h
    omega

/-- **1-planar density** (proved): a graph with a 1-planar drawing without adjacent crossings
has `m ≤ 4(n−2)`. -/
theorem density1 {V : Type u} [Fintype V] : KPlanarDensity V 1 4 := by
  intro G _ D hadj _ h1 hn
  have hcomp : ∀ c : G.ConnectedComponent,
      (G.induce c.supp).edgeFinset.card ≤ budget4 (Fintype.card c.supp) := by
    intro c
    unfold budget4
    split_ifs with hbig
    · have hconn : (G.induce c.supp).Connected := by
        simpa [SimpleGraph.ConnectedComponent.toSimpleGraph] using
          (SimpleGraph.ConnectedComponent.connected_toSimpleGraph c)
      obtain ⟨DX, -, hed, hX, hadjX⟩ := InducedSubdrawingBridge G D c.supp
      have hXD : ∀ p, p ∈ DX.crossingSet → p ∈ D.crossingSet := by
        intro p hp
        obtain ⟨e₁, e₂, hne, -, -, q1, q2⟩ := (hX p).mp hp
        exact (D.crossingSet_spec p).mpr ⟨e₁, e₂, hne, q1, q2⟩
      have hk : IsKPlanar DX 1 := by
        intro ed
        obtain ⟨eG, -, -, harc⟩ := hed ed
        refine le_trans (card_le_card ?_) (h1 eG)
        intro p hp
        unfold edgeCrossings at hp ⊢
        rw [mem_filter] at hp ⊢
        exact ⟨hXD p hp.1, harc ▸ hp.2⟩
      have hadj' : DX.adjacentEdgeCrossingCount = 0 := by
        apply adj_zero_of
        intro p hp e₁ e₂ hne v hv1 hv2 p1 p2
        obtain ⟨f₁, hf₁, -, ha1⟩ := hed e₁
        obtain ⟨f₂, hf₂, -, ha2⟩ := hed e₂
        rw [ha1] at p1; rw [ha2] at p2
        have hf : f₁ ≠ f₂ := by
          intro h; apply hne; apply Subtype.ext
          apply Sym2.map.injective Subtype.val_injective
          rw [← hf₁, ← hf₂, h]
        refine hadjX hadj hf p1 p2 ⟨v.1, ?_, ?_⟩
        · rw [hf₁]; exact Sym2.mem_map.mpr ⟨v, hv1, rfl⟩
        · rw [hf₂]; exact Sym2.mem_map.mpr ⟨v, hv2, rfl⟩
      have := density1_connected (G.induce c.supp) DX hadj' hk hconn hbig
      omega
    · exact SimpleGraph.card_edgeFinset_le_card_choose_two
  have h := OMA.AlbertsonFoundations.edge_card_le_sum_components G _ hcomp
  have hn' := hn
  rw [OMA.AlbertsonFoundations.card_eq_sum_components G] at hn'
  have h2 := h.trans (sum_budget4_le _ hn')
  rw [← OMA.AlbertsonFoundations.card_eq_sum_components G] at h2
  have : (G.edgeFinset.card : ℝ) ≤ ((4 * Fintype.card V - 8 : ℕ) : ℝ) := by exact_mod_cast h2
  rw [Nat.cast_sub (by omega)] at this
  push_cast at this
  linarith

/-- With the proved 0- and 1-planar densities: `cr ≥ 2m − 7(n−2)`, unconditionally. -/
theorem cr_ge_two_m {V : Type u} [Fintype V] (hn : 3 ≤ Fintype.card V) (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    (2 : ℝ) * G.edgeFinset.card - 7 * ((Fintype.card V : ℝ) - 2) ≤ CrossingNumber G := by
  have := peel 1 1 3 4 (by norm_num) hn
    (fun H _ => by have := cr_ge_m_sub hn H; linarith) density1 G
  push_cast at this; linarith

/-- The density chain with the 0- and 1-planar inputs discharged. -/
theorem chain_of'' {V : Type u} [Fintype V] (hn : 3 ≤ Fintype.card V)
    (h2 : KPlanarDensity V 2 5) (h3 : KPlanarDensity V 3 (11 / 2)) (h4 : KPlanarDensity V 4 6)
    (G : SimpleGraph V) [Fintype G.edgeSet] :
    (5 : ℝ) * G.edgeFinset.card - 47 / 2 * ((Fintype.card V : ℝ) - 2) ≤ CrossingNumber G :=
  chain_of' hn density1 h2 h3 h4 G

end OMA.AlbertsonFoundations.Density1

#print axioms OMA.AlbertsonFoundations.Density1.cr_ge_two_m

#print axioms OMA.AlbertsonFoundations.Density1.density1

#print axioms OMA.AlbertsonFoundations.Density1.density1_connected
