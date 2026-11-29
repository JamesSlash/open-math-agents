/-
# Assembly, part E: proof of `LocalSmoothing` (Fox–Pach–Suk Lemma 8 surgery)

From an ordinary polygonal drawing of the path union of a weak immersion of `K_r`, draw every edge
of `K_r` along its route: truncated edge arcs, plus a radial–circular–radial bypass inside the disc
of every internal vertex (pass `i` at `w` at radius `R/(i+2)`, on the side with fewer candidate
strands). Crossings away from the vertex discs are crossings of the old drawing; crossings inside
a disc are a circle of some pass meeting a strand that ends there or belongs to a later pass,
on the chosen side; at most `cost` of those.
-/
import AlbertsonK.AsmD

open Set Schoenflies OMA.S_opg_crossing_numbers_and_coloring AlbertsonComb Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace AlbertsonK

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {r : ℕ} (W : WeakImm G r)
  [Fintype W.pathGraph.edgeSet] (D : OrdinaryPolygonalDrawing W.pathGraph) {R : ℝ} (hR : Rad D R)

/-- The witness relation. -/
def rel (R : ℝ) : (Sym2 (⊤ : SimpleGraph (Fin r)).edgeSet × Plane) →
    (Plane ⊕ (V × ℕ × (Sym2 V × Sym2 V))) → Prop
  | c, Sum.inl z => c.2 = z ∧ ∀ e ∈ c.1, ∃ g : W.pathGraph.edgeFinset,
      c.2 ∈ (D.edgeArc g).relativeInterior ∧ g.1 ∈ ledges (W.route (pr W e.1))
  | c, Sum.inr q => c.2 = D.vertexPlacement q.1 + ρv R q.2.1 • dirS D q.2.2.2 q.1 ∧
      ∀ e ∈ c.1, pr W e.1 = passAt W q.1 q.2.1 ∨ pr W e.1 = q.2.2.1

lemma pr_eq {e : (⊤ : SimpleGraph (Fin r)).edgeSet} {i j : Fin r} (h : e.1 = s(i, j)) :
    pr W e.1 = s(emb W i, emb W j) := by rw [h]; rfl

include hR

lemma hρ_all (E : Sym2 V) : ∀ v, 0 < ρv R (idx W v E) ∧ ρv R (idx W v E) < R :=
  fun v => ρv_pos hR.pos _

/-- Near a vertex, the drawn route of an edge of `K_r` has local form. -/
lemma loc_of (e : (⊤ : SimpleGraph (Fin r)).edgeSet) {z : Plane} (hz : z ∈ Tfull W D hR e)
    (hne : ∀ v ∈ pr W e.1, z ≠ D.vertexPlacement v) {w : V} (hd : dist z (D.vertexPlacement w) ≤ R) :
    Loc W D R (pr W e.1) z w := by
  obtain ⟨a, b, rest, i, j, hr, hst, ha, hl⟩ := route_form W e
  have hpe := pr_mem W e
  have hc : (a :: b :: rest).IsChain W.pathGraph.Adj := hr ▸ route_chain W hpe
  have hn : (a :: b :: rest).Nodup := hr ▸ W.nodup _ hpe
  have hpr := pr_eq W hst
  rw [ha, hl] at hpr
  unfold Tfull at hz
  rw [hr] at hz
  have tpos : ∀ {t : ℝ} {d : Plane} {v : V}, v ∈ pr W e.1 → t ∈ Icc 0 R →
      z = D.vertexPlacement v + t • d → t ∈ Ioc 0 R := by
    intro t d v hv ht e'
    refine ⟨lt_of_le_of_ne ht.1 fun h0 => hne v hv ?_, ht.2⟩
    rw [e', ← h0, zero_smul, add_zero]
  rcases T_local (hR := hR) (hρ_all W D hR (pr W e.1)) rest true a b hc hn z hz w hd with
    ⟨x, y, hxy, hz'⟩ | ⟨rfl, (⟨-, t, ht, e'⟩ | ⟨h, -⟩)⟩ | ⟨hw, x, hx, t, ht, e'⟩
  · rw [← hr] at hxy
    exact Or.inl ⟨Finset.mem_filter.mpr ⟨hpe, mid_inner hxy⟩, x, y, hxy, hz'⟩
  · have hv : w ∈ pr W e.1 := by rw [hpr]; exact Sym2.mem_mk_left _ _
    refine Or.inr ⟨hv, s(w, b), mem_edS.mpr ⟨by rw [hr]; simp [ledges], Sym2.mem_mk_left _ _⟩,
      t, tpos hv ht e', e'⟩
  · exact absurd h (by simp)
  · have hv : w ∈ pr W e.1 := by rw [hpr, hw]; exact Sym2.mem_mk_right _ _
    rw [← hr] at hx
    exact Or.inr ⟨hv, s(x, w), mem_edS.mpr ⟨infix_pair_ledges hx, Sym2.mem_mk_right _ _⟩,
      t, tpos hv ht e', e'⟩

/-- Far from the vertices, the drawn route of an edge of `K_r` lies in an edge interior. -/
lemma outer_edge (e : (⊤ : SimpleGraph (Fin r)).edgeSet) {z : Plane} (hz : z ∈ Tfull W D hR e)
    (hfar : ∀ w, R < dist z (D.vertexPlacement w)) :
    ∃ g : W.pathGraph.edgeFinset, z ∈ (D.edgeArc g).relativeInterior ∧
      g.1 ∈ ledges (W.route (pr W e.1)) := by
  obtain ⟨a, b, rest, i, j, hr, -, -, -⟩ := route_form W e
  have hpe := pr_mem W e
  have hc : (a :: b :: rest).IsChain W.pathGraph.Adj := hr ▸ route_chain W hpe
  unfold Tfull at hz
  rw [hr] at hz
  obtain ⟨x, y, hxy, hinf, hz'⟩ := T_outer (hR := hR) (hρ_all W D hR (pr W e.1)) rest true a b hc z hz hfar
  refine ⟨eg D hxy, mem_relint D hz' fun v _ h => ?_, ?_⟩
  · have := hfar v; rw [h, dist_self] at this; linarith [hR.pos]
  · rw [hr]; exact infix_pair_ledges hinf

/-- **Local smoothing** (Sadhu L4.4 / Fox–Pach–Suk Lemma 8), for a fixed drawing. -/
theorem local_smoothing_of :
    ∃ D' : OrdinaryPolygonalDrawing (⊤ : SimpleGraph (Fin r)),
      D'.crossingSet.card ≤ D.crossingSet.card + cost W.br W.route r := by
  choose a b rest src tgt hr hst hsrc htgt using route_form W
  let P : Fin r → Plane := fun k => D.vertexPlacement (emb W k)
  have hP : Function.Injective P := D.vertexPlacement_injective.comp (emb_injective W)
  have hc : ∀ e, (a e :: b e :: rest e).IsChain W.pathGraph.Adj := fun e =>
    hr e ▸ route_chain W (pr_mem W e)
  have hn : ∀ e, (a e :: b e :: rest e).Nodup := fun e => hr e ▸ W.nodup _ (pr_mem W e)
  have hst_ne : ∀ e : (⊤ : SimpleGraph (Fin r)).edgeSet, src e ≠ tgt e := by
    intro e h
    have := e.2
    rw [hst e, h] at this
    exact (SimpleGraph.top_adj _ _).mp this rfl
  have harc : ∀ e, ∃ C ⊆ Tfull W D hR e, IsArcBetween C (P (src e)) (P (tgt e)) := by
    intro e
    have := T_reach (hR := hR) (sd := fun w => sdv W D w (idx W w (pr W e.1)))
      (hρ_all W D hR (pr W e.1)) (rest e) true (a e) (b e) (hc e) (hn e)
    simp only [Bool.not_true, Bool.false_eq_true, if_false, zero_smul, add_zero] at this
    have e1 : P (src e) = D.vertexPlacement (a e) := by simp only [P, hsrc]
    have e2 : P (tgt e) = D.vertexPlacement (lastP' (b e) (rest e)) := by simp only [P, htgt]
    rw [e1, e2]
    unfold Tfull; rw [hr e]
    exact this.isArc (by rw [← e1, ← e2]; exact fun h => hst_ne e (hP h))
  choose A hAsub hAarc using harc
  have hav : ∀ e k, P k ∈ A e → k = src e ∨ k = tgt e := by
    intro e k hk
    have hk' := hAsub e hk
    unfold Tfull at hk'; rw [hr e] at hk'
    rcases T_vert (hR := hR) (hρ_all W D hR (pr W e.1)) (rest e) (a e) (b e) (hc e) (hn e) _ hk' with
      h | h
    · exact Or.inl (emb_injective W (h.trans (hsrc e).symm))
    · exact Or.inr (emb_injective W (h.trans (htgt e).symm))
  -- the witnesses
  let Tw : Finset (Plane ⊕ (V × ℕ × (Sym2 V × Sym2 V))) :=
    D.crossingSet.image Sum.inl ∪ Finset.univ.biUnion fun w => (Finset.range (Pw W w).card).biUnion
      fun i => ((cand W w i).filter (sideP W D w i)).image fun c => Sum.inr (w, i, c)
  have hTw : Tw.card ≤ D.crossingSet.card + cost W.br W.route r := by
    refine (Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le ?_)
    refine Finset.card_biUnion_le.trans ?_
    refine le_trans (Finset.sum_le_sum fun w _ => Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun i _ => Finset.card_image_le)) ?_
    exact sum_le_cost W _ fun w i _ => side_card W D w i
  have hφ : Function.Injective (fun e : (⊤ : SimpleGraph (Fin r)).edgeSet => pr W e.1) :=
    fun e e' h => Subtype.ext (pr_injective W h)
  have hprne : ∀ e f : (⊤ : SimpleGraph (Fin r)).edgeSet, e ≠ f → pr W e.1 ≠ pr W f.1 :=
    fun e f h h' => h (hφ h')
  have hex : ∀ c ∈ arcCr A P src tgt, ∃ q ∈ Tw, rel W D R c q := by
    rintro ⟨p, z⟩ ⟨hd, hcz⟩
    induction p using Sym2.ind with
    | h e f =>
    have hef : e ≠ f := fun h => hd (Sym2.mk_isDiag_iff.mpr h)
    have hze := hcz e (Sym2.mem_mk_left _ _)
    have hzf := hcz f (Sym2.mem_mk_right _ _)
    have hne : ∀ e' : (⊤ : SimpleGraph (Fin r)).edgeSet,
        z ∈ A e' \ {P (src e'), P (tgt e')} → ∀ v ∈ pr W e'.1, z ≠ D.vertexPlacement v := by
      intro e' hz v hv h
      rw [pr_eq W (hst e')] at hv
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact hz.2 (Or.inl h)
      · exact hz.2 (Or.inr h)
    by_cases hfar : ∀ w, R < dist z (D.vertexPlacement w)
    · obtain ⟨g1, r1, l1⟩ := outer_edge W D hR e (hAsub e hze.1) hfar
      obtain ⟨g2, r2, l2⟩ := outer_edge W D hR f (hAsub f hzf.1) hfar
      have hg : g1 ≠ g2 := fun h => hprne e f hef
        (owner_unique W (pr_mem W e) (pr_mem W f) l1 (h ▸ l2))
      have hzc : z ∈ D.crossingSet := (D.crossingSet_spec z).mpr ⟨g1, g2, hg, r1, r2⟩
      refine ⟨Sum.inl z, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hzc), rfl, ?_⟩
      intro e' he'
      rcases Sym2.mem_iff.mp he' with rfl | rfl
      · exact ⟨g1, r1, l1⟩
      · exact ⟨g2, r2, l2⟩
    · push Not at hfar
      obtain ⟨w, hw⟩ := hfar
      have L1 := loc_of W D hR e (hAsub e hze.1) (hne e hze) hw
      have L2 := loc_of W D hR f (hAsub f hzf.1) (hne f hzf) hw
      obtain ⟨i, c, ⟨hi, hcand, hside, hzpt⟩, ho⟩ :=
        wit2 W D hR (pr_mem W e) (pr_mem W f) (hprne e f hef) L1 L2
      refine ⟨Sum.inr (w, i, c), Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, Finset.mem_image.mpr
          ⟨c, Finset.mem_filter.mpr ⟨hcand, hside⟩, rfl⟩⟩⟩), hzpt, ?_⟩
      intro e' he'
      rcases Sym2.mem_iff.mp he' with rfl | rfl <;> rcases ho with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl h1.symm
      · exact Or.inr h2.symm
      · exact Or.inr h2.symm
      · exact Or.inl h1.symm
  have hinj : ∀ c ∈ arcCr A P src tgt, ∀ c' ∈ arcCr A P src tgt, ∀ q,
      rel W D R c q → rel W D R c' q → c = c' := by
    rintro ⟨p, z⟩ ⟨hd, -⟩ ⟨p', z'⟩ ⟨hd', -⟩ q h h'
    cases q with
    | inl z0 =>
      obtain ⟨hz, hg⟩ := h
      obtain ⟨hz', hg'⟩ := h'
      simp only at hz hz' hg hg'
      subst hz hz'
      suffices p' = p by rw [this]
      refine sym2_eq_of_mem hd' fun e' he' => ?_
      obtain ⟨g', r', l'⟩ := hg' e' he'
      induction p using Sym2.ind with
      | h e1 e2 =>
      have h12 : e1 ≠ e2 := fun h => hd (Sym2.mk_isDiag_iff.mpr h)
      obtain ⟨g1, r1, l1⟩ := hg e1 (Sym2.mem_mk_left _ _)
      obtain ⟨g2, r2, l2⟩ := hg e2 (Sym2.mem_mk_right _ _)
      have own : ∀ {x y : (⊤ : SimpleGraph (Fin r)).edgeSet} {gx gy : W.pathGraph.edgeFinset},
          gx.1 ∈ ledges (W.route (pr W x.1)) → gy.1 ∈ ledges (W.route (pr W y.1)) → gx = gy → x = y :=
        fun hx hy hxy => hφ (owner_unique W (pr_mem W _) (pr_mem W _) hx (hxy ▸ hy))
      by_contra hn
      have n1 : e' ≠ e1 := fun h => hn (h ▸ Sym2.mem_mk_left _ _)
      have n2 : e' ≠ e2 := fun h => hn (h ▸ Sym2.mem_mk_right _ _)
      exact D.no_three_edge_interiors_meet (fun h => h12 (own l1 l2 h))
        (fun h => n1 (own l' l1 h.symm)) (fun h => n2 (own l' l2 h.symm)) r1 r2 r'
    | inr q =>
      have hz : z = z' := h.1.trans h'.1.symm
      subst hz
      have : p' = p := sym2_of_two hφ hd hd' h.2 h'.2
      rw [this]
  have hN : (arcCr A P src tgt).encard ≤ ((D.crossingSet.card + cost W.br W.route r : ℕ) : ℕ∞) :=
    (encard_le_of_witness _ Tw (rel W D R) hex hinj).trans (by exact_mod_cast hTw)
  exact drawing_of_arcs P hP A src tgt hst hAarc hav _ hN

end AlbertsonK

/-- **`LocalSmoothing` holds.** -/
theorem AlbertsonK.localSmoothing {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (r : ℕ) :
    AlbertsonK.LocalSmoothing G r := by
  intro W D
  obtain ⟨R, hRp, hRf⟩ := AlbertsonK.exists_R D
  exact AlbertsonK.local_smoothing_of W D ⟨hRp, hRf⟩

#print axioms AlbertsonK.localSmoothing
