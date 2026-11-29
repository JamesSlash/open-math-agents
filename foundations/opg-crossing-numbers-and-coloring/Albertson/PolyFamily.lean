import Albertson.Planarize
import Albertson.Smoothing

/-!
# A polygonal family from a drawing

Gluing the polygonal pieces of the planarization along each edge gives, for every edge of
`G`, a simple polygonal arc between the images of its ends.  Two such arcs meet only at
common vertices of both, and a common point that is not a vertex image is a crossing of the
original drawing (`exists_polyFamily`).
-/

open Set OMA.S_opg_crossing_numbers_and_coloring Schoenflies
open scoped Graph

noncomputable section

namespace OMA.AlbertsonFoundations

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]

/-- An edge of the edge finset as an element of the edge set. -/
def toE (e : G.edgeFinset) : G.edgeSet := ⟨e.1, SimpleGraph.mem_edgeFinset.mp e.2⟩

/-- Polygonal arcs for the edges of a drawing, meeting only at shared vertices. -/
structure PolyFamily (D : Drawing G) where
  A : G.edgeFinset → PolygonalArc
  src : ∀ e, (A e).source = vpt D (eu e)
  tgt : ∀ e, (A e).target = vpt D (ev e)
  inner : ∀ e j (hj : j + 1 < (A e).vertices.length), 0 < j → (A e).vertices[j] ∉ range (vpt D)
  meet : ∀ e f, e ≠ f → ∀ p, p ∈ (A e).carrier → p ∈ (A f).carrier →
    p ∈ (A e).vertices ∧ p ∈ (A f).vertices
  cross : ∀ e f, e ≠ f → ∀ p, p ∈ (A e).carrier → p ∈ (A f).carrier → p ∉ range (vpt D) →
    ∃ q : ℝ × ℝ, toPlane q = p ∧ (s(toE e, toE f), q) ∈ crossings D
  avoid : ∀ e (v : V), vpt D v ∈ (A e).carrier → vpt D v = vpt D (eu e) ∨ vpt D v = vpt D (ev e)

section Exist

variable (D : Drawing G)

lemma inc_ends {e : G.edgeSet} {i : ℕ} {p : Plane} (h : (planarGraph D).Inc (e, i) p) :
    ∃ _ : i + 1 < (ts D e).length, p = γ D e (ts D e)[i] ∨ p = γ D e (ts D e)[i + 1] := by
  obtain ⟨y, hi, hpy⟩ := h
  refine ⟨hi, ?_⟩
  have hp : p ∈ s(p, y) := Sym2.mem_mk_left _ _
  rw [hpy] at hp
  exact Sym2.mem_iff.mp hp

lemma ts_index_eq {e : G.edgeSet} {a b : ℕ} (ha : a < (ts D e).length) (hb : b < (ts D e).length)
    (h : γ D e (ts D e)[a] = γ D e (ts D e)[b]) : a = b := by
  have hv := γ_injOn D e (ts_mem_Icc D e ha) (ts_mem_Icc D e hb) h
  rcases lt_trichotomy a b with hab | hab | hab
  · exact absurd hv (sortedLT_lt (ts_sorted D e) hab hb).ne
  · exact hab
  · exact absurd hv (sortedLT_lt (ts_sorted D e) hab ha).ne'

variable {D}

/-- The polygonal pieces of an edge, glued: a simple polygonal arc along `γ`. -/
lemma exists_glued_edge {r : G.edgeSet × ℕ → ℝ → Plane} (hr : Graph.IsDrawing (planarGraph D) r)
    (Pc : (e : G.edgeSet) → (i : ℕ) → i + 1 < (ts D e).length → PolygonalArc)
    (hPcc : ∀ e i hi, (Pc e i hi).carrier = Graph.edgeArc r (e, i))
    (hPcs : ∀ e i hi, (Pc e i hi).source = γ D e (ts D e)[i])
    (hPct : ∀ e i hi, (Pc e i hi).target = γ D e (ts D e)[i + 1]) (e : G.edgeSet) :
    ∃ B : PolygonalArc, B.source = γ D e 0 ∧ B.target = γ D e 1 ∧
      B.carrier = {p | ∃ i, ∃ hi : i + 1 < (ts D e).length, p ∈ Graph.edgeArc r (e, i)} ∧
      ∀ i (hi : i < (ts D e).length), γ D e (ts D e)[i] ∈ B.vertices := by
  classical
  have hlen2 : 2 ≤ (ts D e).length := by
    have h0 := zero_mem_ts D e
    have h1 := one_mem_ts D e
    by_contra h
    have hl : (ts D e).length ≤ 1 := by omega
    obtain ⟨a, ha, ha'⟩ := List.getElem_of_mem h0
    obtain ⟨b, hb, hb'⟩ := List.getElem_of_mem h1
    have : a = b := by omega
    subst this
    rw [ha'] at hb'
    exact zero_ne_one hb'
  let pcs : List PolygonalArc :=
    List.ofFn (fun k : Fin ((ts D e).length - 1) => Pc e k (by have := k.2; omega))
  have hplen : pcs.length = (ts D e).length - 1 := by simp [pcs]
  have hget : ∀ n (hn : n < pcs.length), pcs[n] = Pc e n (by rw [hplen] at hn; omega) := by
    intro n hn; simp [pcs]
  have hmeet : ∀ i j (hi : i + 1 < (ts D e).length) (hj : j + 1 < (ts D e).length), i < j →
      ∀ p, p ∈ (Pc e i hi).carrier → p ∈ (Pc e j hj).carrier →
        j = i + 1 ∧ p = γ D e (ts D e)[i + 1] := by
    intro i j hi hj hij p h1 h2
    rw [hPcc] at h1 h2
    have hne : (e, i) ≠ (e, j) := fun h => by simp at h; omega
    obtain ⟨-, hinc1, hinc2⟩ := hr.edge_inter hi hj hne h1 h2
    obtain ⟨_, ha⟩ := inc_ends D hinc1
    obtain ⟨_, hb⟩ := inc_ends D hinc2
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · have := ts_index_eq D (by omega) (by omega) (ha.symm.trans hb); omega
    · have := ts_index_eq D (by omega) (by omega) (ha.symm.trans hb); omega
    · have := ts_index_eq D (by omega) (by omega) (ha.symm.trans hb)
      exact ⟨by omega, ha⟩
    · have := ts_index_eq D (by omega) (by omega) (ha.symm.trans hb); omega
  have hattach : ∀ n (hn : n + 1 < pcs.length), (pcs[n]).target = (pcs[n + 1]).source := by
    intro n hn
    rw [hget, hget, hPct, hPcs]
  have hsucc : ∀ n (hn : n + 1 < pcs.length),
      (pcs[n]).carrier ∩ (pcs[n + 1]).carrier ⊆ ({(pcs[n]).target} : Set P2) := by
    intro n hn p ⟨h1, h2⟩
    rw [hget] at h1 h2 ⊢
    obtain ⟨-, hp⟩ := hmeet n (n + 1) _ _ (by omega) p h1 h2
    rw [hPct, hp]; rfl
  have hnon : ∀ k l (hk : k < pcs.length) (hl : l < pcs.length), k + 1 < l ∨ l + 1 < k →
      Disjoint (pcs[k]).carrier (pcs[l]).carrier := by
    intro k l hk hl hkl
    rw [Set.disjoint_left]
    intro p h1 h2
    rw [hget] at h1 h2
    rcases hkl with hkl | hkl
    · have := (hmeet k l _ _ (by omega) p h1 h2).1; omega
    · have := (hmeet l k _ _ (by omega) p h2 h1).1; omega
  obtain ⟨cert1, cert2⟩ := PolygonalArcEndpointGluedSegmentCertificates pcs hattach hsucc hnon
  have hne : pcs ≠ [] := by
    intro h; have := congrArg List.length h; simp only [List.length_nil] at this; omega
  have hsrc : γ D e (ts D e)[0] = γ D e 0 := by
    congr 1
    obtain ⟨a, ha, ha'⟩ := List.getElem_of_mem (zero_mem_ts D e)
    rcases Nat.eq_zero_or_pos a with rfl | hpos
    · exact ha'
    · have := sortedLT_lt (ts_sorted D e) hpos ha
      have h0 := ts_mem_Icc D e (i := 0) (by omega)
      rw [ha'] at this; linarith [h0.1]
  have htgt : γ D e (ts D e)[(ts D e).length - 1] = γ D e 1 := by
    congr 1
    obtain ⟨a, ha, ha'⟩ := List.getElem_of_mem (one_mem_ts D e)
    by_cases hlast : a = (ts D e).length - 1
    · subst hlast; exact ha'
    · have := sortedLT_lt (ts_sorted D e) (show a < (ts D e).length - 1 by omega) (by omega)
      have h1 := ts_mem_Icc D e (i := (ts D e).length - 1) (by omega)
      rw [ha'] at this; linarith [h1.2]
  refine (fun hglue => ?_) (PolygonalArcFromEndpointGluedPieces pcs (γ D e 0) (γ D e 1) hne
    ?_ ?_ hattach ?_ cert1 cert2 ?_)
  · obtain ⟨B, hBv, hBs, hBt, hBc, -, -, hseg, -⟩ := hglue
    refine ⟨B, hBs, hBt, ?_, ?_⟩
    · rw [hBc]
      ext p
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨Γ, hΓ, hp⟩
        obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hΓ
        rw [hget, hPcc] at hp
        exact ⟨n, by rw [hplen] at hn; omega, hp⟩
      · rintro ⟨i, hi, hp⟩
        refine ⟨pcs[i]'(by omega), List.getElem_mem _, ?_⟩
        rw [hget, hPcc]; exact hp
    · intro i hi'
      by_cases hi : i + 1 < (ts D e).length
      swap
      · have hi2 : i = (ts D e).length - 1 := by omega
        subst hi2
        rw [htgt, ← hBt, ← PA.last B (by have := B.length_ge_two; omega)]
        exact List.getElem_mem _
      have hmem : Pc e i hi ∈ pcs := by rw [← hget i (by omega)]; exact List.getElem_mem _
      obtain ⟨j, hj, hj'⟩ := hseg _ hmem 0 (by have := (Pc e i hi).length_ge_two; omega)
      have h0 := PA.first (Pc e i hi) (by have := (Pc e i hi).length_ge_two; omega)
      rw [hPcs] at h0
      rcases hj' with ⟨h1, -⟩ | ⟨-, h2⟩
      · rw [← h0, ← h1]; exact List.getElem_mem _
      · rw [← h0, ← h2]; exact List.getElem_mem _
  · intro Γ hΓ
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hΓ
    rw [← Option.some.inj hΓ, hget, hPcs, hsrc]
  · intro Γ hΓ
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hΓ
    rw [← Option.some.inj hΓ, hget, hPct, ← htgt]
    congr 2
    omega
  · intro i hi
    obtain ⟨k, hk, m, hm, -, h1, h2⟩ := PolygonalArcEndpointGluedSegmentOccurrence pcs hattach i hi
    rw [h1, h2]
    intro h
    have := (List.Nodup.getElem_inj_iff (pcs[k]).simple_vertices).mp h
    omega
  · intro Γ hΓ
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hΓ
    rw [Set.disjoint_left]
    rintro p hp hpe
    have hp' := hp
    rw [hget, (Pc e n _).relativeInterior_eq, hPcs, hPct] at hp'
    obtain ⟨hpc, hpn⟩ := hp'
    rw [hPcc] at hpc
    have hspec : p ∈ special D := by
      rcases hpe with rfl | rfl
      · exact Or.inl (γ_end_mem_range D e (Or.inl rfl))
      · exact Or.inl (γ_end_mem_range D e (Or.inr rfl))
    rcases hr.vertex_mem_edgeArc (x := γ D e (ts D e)[n]) (y := γ D e (ts D e)[n + 1])
      ⟨show n + 1 < (ts D e).length by rw [hplen] at hn; omega, rfl⟩ hspec hpc with h | h
    · exact hpn (Or.inl h)
    · exact hpn (Or.inr h)

variable (D)

lemma γ_end_of_mem_range {e : G.edgeSet} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : γ D e t ∈ range (vpt D)) : t = 0 ∨ t = 1 := by
  by_contra hne
  push_neg at hne
  obtain ⟨w, hw⟩ := h
  exact D.arc_avoids e t ⟨lt_of_le_of_ne ht.1 (Ne.symm hne.1), lt_of_le_of_ne ht.2 hne.2⟩
    ⟨w, toPlane_injective hw⟩

lemma γ_ends (e : G.edgeFinset) :
    (γ D (toE e) 0 = vpt D (eu e) ∧ γ D (toE e) 1 = vpt D (ev e)) ∨
      (γ D (toE e) 0 = vpt D (ev e) ∧ γ D (toE e) 1 = vpt D (eu e)) := by
  have h := D.arc_ends (toE e)
  have he : (toE e).1 = s(eu e, ev e) := e_eq e
  rw [he, Sym2.map_pair_eq, Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨congrArg toPlane h1, congrArg toPlane h2⟩
  · exact Or.inr ⟨congrArg toPlane h1, congrArg toPlane h2⟩

/-- Orient a polygonal arc to start at `x` when possible. -/
def orient (B : PolygonalArc) (x : P2) : PolygonalArc :=
  if B.source = x then B else PolygonalArcReverse B

lemma orient_carrier (B : PolygonalArc) (x : P2) : (orient B x).carrier = B.carrier := by
  unfold orient; split_ifs <;> rfl

lemma orient_mem (B : PolygonalArc) (x : P2) (p : P2) :
    p ∈ (orient B x).vertices ↔ p ∈ B.vertices := by
  unfold orient; split_ifs
  · rfl
  · exact List.mem_reverse

lemma orient_pos {B : PolygonalArc} {x : P2} (h : B.source = x) : orient B x = B := by
  unfold orient; rw [if_pos h]

lemma orient_neg {B : PolygonalArc} {x : P2} (h : B.source ≠ x) :
    orient B x = PolygonalArcReverse B := by
  unfold orient; rw [if_neg h]

theorem exists_polyFamily : Nonempty (PolyFamily D) := by
  classical
  obtain ⟨r, hr, hpoly⟩ := exists_polygonal_planarization D
  have key : ∀ (e : G.edgeSet) (i : ℕ) (hi : i + 1 < (ts D e).length), ∃ Γ : PolygonalArc,
      Γ.carrier = Graph.edgeArc r (e, i) ∧ Γ.source = γ D e (ts D e)[i] ∧
        Γ.target = γ D e (ts D e)[i + 1] :=
    fun e i hi => exists_polygonalArc (hr.edge_isArcBetween (e := (e, i)) ⟨hi, rfl⟩)
      (hpoly (e, i) hi)
  choose Pc hPcc hPcs hPct using key
  choose B hBs hBt hBc hBv using exists_glued_edge hr Pc hPcc hPcs hPct
  have hInc : ∀ E F : G.edgeSet, E ≠ F → ∀ p, p ∈ (B E).carrier → p ∈ (B F).carrier →
      (∃ a, ∃ _ : a < (ts D E).length, p = γ D E (ts D E)[a]) ∧
        (∃ b, ∃ _ : b < (ts D F).length, p = γ D F (ts D F)[b]) := by
    intro E F hEF p h1 h2
    rw [hBc] at h1 h2
    obtain ⟨i, hi, h1⟩ := h1
    obtain ⟨j, hj, h2⟩ := h2
    have hne : (E, i) ≠ (F, j) := fun h => hEF (congrArg Prod.fst h)
    obtain ⟨-, hinc1, hinc2⟩ := hr.edge_inter hi hj hne h1 h2
    obtain ⟨_, ha⟩ := inc_ends D hinc1
    obtain ⟨_, hb⟩ := inc_ends D hinc2
    refine ⟨?_, ?_⟩
    · rcases ha with ha | ha
      · exact ⟨i, by omega, ha⟩
      · exact ⟨i + 1, by omega, ha⟩
    · rcases hb with hb | hb
      · exact ⟨j, by omega, hb⟩
      · exact ⟨j + 1, by omega, hb⟩
  have hne' : ∀ e f : G.edgeFinset, e ≠ f → toE e ≠ toE f := fun e f hef h =>
    hef (Subtype.ext (congrArg (fun x : G.edgeSet => x.1) h))
  let A : G.edgeFinset → PolygonalArc := fun e => orient (B (toE e)) (vpt D (eu e))
  have hAc : ∀ e, (A e).carrier = (B (toE e)).carrier := fun e => orient_carrier _ _
  have hAv : ∀ e p, p ∈ (A e).vertices ↔ p ∈ (B (toE e)).vertices := fun e p => orient_mem _ _ _
  have hAst : ∀ e, (A e).source = vpt D (eu e) ∧ (A e).target = vpt D (ev e) := by
    intro e
    have hne : vpt D (eu e) ≠ vpt D (ev e) := fun h => (e_adj e).ne (vpt_injective D h)
    rcases γ_ends D e with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have hs : (B (toE e)).source = vpt D (eu e) := (hBs _).trans h0
      show (orient _ _).source = _ ∧ (orient _ _).target = _
      rw [orient_pos hs]
      exact ⟨hs, (hBt _).trans h1⟩
    · have hs : (B (toE e)).source ≠ vpt D (eu e) := by rw [hBs, h0]; exact hne.symm
      show (orient _ _).source = _ ∧ (orient _ _).target = _
      rw [orient_neg hs]
      exact ⟨(hBt _).trans h1, (hBs _).trans h0⟩
  refine ⟨⟨A, fun e => (hAst e).1, fun e => (hAst e).2, ?_, ?_, ?_, ?_⟩⟩
  · intro e j hj hj0 ⟨w, hw⟩
    have hxB : (A e).vertices[j] ∈ (B (toE e)).vertices := (hAv e _).mp (List.getElem_mem _)
    have hxc := PolygonalArcVertexMemCarrier _ hxB
    rw [hBc] at hxc
    obtain ⟨i, hi, hxi⟩ := hxc
    have hspec : (A e).vertices[j] ∈ special D := Or.inl ⟨w, hw⟩
    have hx01 : ∃ a, ∃ ha : a < (ts D (toE e)).length,
        (A e).vertices[j] = γ D (toE e) (ts D (toE e))[a] := by
      rcases hr.vertex_mem_edgeArc (x := γ D (toE e) (ts D (toE e))[i])
        (y := γ D (toE e) (ts D (toE e))[i + 1]) ⟨hi, rfl⟩ hspec hxi with h | h
      · exact ⟨i, by omega, h⟩
      · exact ⟨i + 1, by omega, h⟩
    obtain ⟨a, ha, hxa⟩ := hx01
    have ht := γ_end_of_mem_range D (ts_mem_Icc D _ ha) (by rw [← hxa]; exact ⟨w, hw⟩)
    have hend : (A e).vertices[j] = (A e).source ∨ (A e).vertices[j] = (A e).target := by
      rw [(hAst e).1, (hAst e).2, hxa]
      rcases ht with ht | ht <;> rw [ht] <;> rcases γ_ends D e with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
        simp [h0, h1]
    have hlen := (A e).length_ge_two
    rcases hend with h | h
    · rw [← PA.first (A e) (by omega)] at h
      have := (List.Nodup.getElem_inj_iff (A e).simple_vertices).mp h
      omega
    · rw [← PA.last (A e) (by omega)] at h
      have := (List.Nodup.getElem_inj_iff (A e).simple_vertices).mp h
      omega
  · intro e f hef p h1 h2
    rw [hAc] at h1 h2
    obtain ⟨⟨a, ha, hpa⟩, ⟨b, hb, hpb⟩⟩ := hInc _ _ (hne' e f hef) p h1 h2
    refine ⟨(hAv e p).mpr ?_, (hAv f p).mpr ?_⟩
    · rw [hpa]; exact hBv _ a ha
    · rw [hpb]; exact hBv _ b hb
  · intro e f hef p h1 h2 hpv
    rw [hAc] at h1 h2
    obtain ⟨⟨a, ha, hpa⟩, ⟨b, hb, hpb⟩⟩ := hInc _ _ (hne' e f hef) p h1 h2
    have hIoo : ∀ (E : G.edgeSet) t, t ∈ Icc (0 : ℝ) 1 → p = γ D E t → t ∈ Ioo (0 : ℝ) 1 := by
      intro E t ht hp
      refine ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩
      · rintro rfl; exact hpv (hp ▸ γ_end_mem_range D E (Or.inl rfl))
      · rintro rfl; exact hpv (hp ▸ γ_end_mem_range D E (Or.inr rfl))
    have hta := hIoo _ _ (ts_mem_Icc D _ ha) hpa
    have htb := hIoo _ _ (ts_mem_Icc D _ hb) hpb
    refine ⟨D.arc (toE e) (ts D (toE e))[a], hpa.symm, ?_, ?_⟩
    · exact fun h => hne' e f hef (Sym2.mk_isDiag_iff.mp h)
    · intro g hg
      rcases Sym2.mem_iff.mp hg with rfl | rfl
      · exact ⟨_, hta, rfl⟩
      · exact ⟨_, htb, toPlane_injective (hpb.symm.trans hpa)⟩

  · intro e v hv
    rw [hAc, hBc] at hv
    obtain ⟨i, hi, hxi⟩ := hv
    have hspec : vpt D v ∈ special D := Or.inl ⟨v, rfl⟩
    have hx01 : ∃ a, ∃ ha : a < (ts D (toE e)).length,
        vpt D v = γ D (toE e) (ts D (toE e))[a] := by
      rcases hr.vertex_mem_edgeArc (x := γ D (toE e) (ts D (toE e))[i])
        (y := γ D (toE e) (ts D (toE e))[i + 1]) ⟨hi, rfl⟩ hspec hxi with h | h
      · exact ⟨i, by omega, h⟩
      · exact ⟨i + 1, by omega, h⟩
    obtain ⟨a, ha, hxa⟩ := hx01
    have ht := γ_end_of_mem_range D (ts_mem_Icc D _ ha) (by rw [← hxa]; exact ⟨v, rfl⟩)
    rw [hxa]
    rcases ht with ht | ht <;> rw [ht] <;> rcases γ_ends D e with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
      simp [h0, h1]

end Exist

end OMA.AlbertsonFoundations
