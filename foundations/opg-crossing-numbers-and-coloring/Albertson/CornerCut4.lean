import Albertson.CornerCut3
import Albertson.PegdenStrong
import Albertson.Smoothing

/-!
# Corner cutting, part D: the geometric drawing, the subdivision, and the count

`geo` draws the subdivided graph with straight segments; its local pair count is at most the
number of crossings of the original drawing (`localPairCount_le`).  `subdiv` is the
subdivision of `G`, and the strong polygonal replacement of `geo` has no self-crossing paths
(`noSelfCross`).
-/

set_option linter.unusedSectionVars false

open Set Filter Topology Metric OMA.S_opg_crossing_numbers_and_coloring Schoenflies

noncomputable section

namespace OMA.AlbertsonFoundations

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet] {D : Drawing G}

namespace PF

variable {F : PolyFamily D} {ρ : ℝ}

lemma exists_owner (g : (G' F).edgeFinset) :
    ∃ q : G.edgeFinset × ℕ, q.2 + 1 < 2 * n F q.1 ∧ g.1 = s(vtx F q.1 q.2, vtx F q.1 (q.2 + 1)) := by
  have hg : g.1 ∈ (G' F).edgeSet := SimpleGraph.mem_edgeFinset.mp g.2
  generalize g.1 = z at hg ⊢
  induction z using Sym2.ind with
  | h x y =>
    rw [SimpleGraph.mem_edgeSet, G', SimpleGraph.fromRel_adj] at hg
    rcases hg.2 with ⟨e, i, hi, rfl, rfl⟩ | ⟨e, i, hi, rfl, rfl⟩
    · exact ⟨(e, i), hi, rfl⟩
    · exact ⟨(e, i), hi, Sym2.eq_swap⟩

/-- The subdivided edge and index carrying an edge of `G'`. -/
def owner (g : (G' F).edgeFinset) : G.edgeFinset × ℕ := Classical.choose (exists_owner g)

lemma owner_spec (g : (G' F).edgeFinset) :
    (owner g).2 + 1 < 2 * n F (owner g).1 ∧
      g.1 = s(vtx F (owner g).1 (owner g).2, vtx F (owner g).1 ((owner g).2 + 1)) :=
  Classical.choose_spec (exists_owner g)

lemma owner_inj {g h : (G' F).edgeFinset} (hgh : owner g = owner h) : g = h :=
  Subtype.ext ((owner_spec g).2.trans (hgh ▸ (owner_spec h).2).symm)

lemma end_of_eq {e f : G.edgeFinset} (hef : e ≠ f) {a b : ℕ} (ha : a ≤ 2 * n F e - 1)
    (hb : b ≤ 2 * n F f - 1) (h : vtx F e a = vtx F f b) : a = 0 ∨ a = 2 * n F e - 1 := by
  rcases vtx_cases e ha with ⟨-, -, m, -, hv⟩ | ⟨h0, -⟩ | ⟨h0, -⟩
  · exfalso
    rcases vtx_cases f hb with ⟨-, -, m', -, hv'⟩ | ⟨-, hv'⟩ | ⟨-, hv'⟩ <;> rw [hv, hv'] at h <;>
      simp at h
    exact hef h.1
  · exact Or.inl h0
  · exact Or.inr h0

lemma owner_unique {e f : G.edgeFinset} {i j : ℕ} (hi : i + 1 < 2 * n F e) (hj : j + 1 < 2 * n F f)
    (h : s(vtx F e i, vtx F e (i + 1)) = s(vtx F f j, vtx F f (j + 1))) : (e, i) = (f, j) := by
  by_cases hef : e = f
  · subst hef
    rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, h2⟩
    · rw [vtx_inj (by omega) (by omega) h1]
    · have := vtx_inj (by omega) (by omega) h1
      have := vtx_inj (by omega) (by omega) h2
      omega
  · exfalso
    have hn1 := one_le_n (F := F) e
    have hn2 := one_le_n (F := F) f
    have key : i = 0 ∧ 2 * n F e = 2 ∧ j = 0 ∧ 2 * n F f = 2 := by
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have a1 := end_of_eq hef (by omega) (by omega) h1
        have a2 := end_of_eq hef (by omega) (by omega) h2
        have b1 := end_of_eq (Ne.symm hef) (by omega) (by omega) h1.symm
        have b2 := end_of_eq (Ne.symm hef) (by omega) (by omega) h2.symm
        omega
      · have a1 := end_of_eq hef (by omega) (by omega) h1
        have a2 := end_of_eq hef (by omega) (by omega) h2
        have b1 := end_of_eq (Ne.symm hef) (by omega) (by omega) h1.symm
        have b2 := end_of_eq (Ne.symm hef) (by omega) (by omega) h2.symm
        omega
    obtain ⟨rfl, he2, rfl, hf2⟩ := key
    have e0 : vtx F e 0 = Sum.inl (eu e) := by
      rcases vtx_cases (F := F) e (i := 0) (by omega) with ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
      · exfalso; omega
      · exact h
      · exfalso; omega
    have e1 : vtx F e 1 = Sum.inl (ev e) := by
      rcases vtx_cases (F := F) e (i := 1) (by omega) with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
      · exfalso; omega
      · exfalso; omega
      · exact h
    have f0 : vtx F f 0 = Sum.inl (eu f) := by
      rcases vtx_cases (F := F) f (i := 0) (by omega) with ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
      · exfalso; omega
      · exact h
      · exfalso; omega
    have f1 : vtx F f 1 = Sum.inl (ev f) := by
      rcases vtx_cases (F := F) f (i := 1) (by omega) with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
      · exfalso; omega
      · exfalso; omega
      · exact h
    rw [e0, e1, f0, f1] at h
    have h' : s(eu e, ev e) = s(eu f, ev f) := by
      have := congrArg (Sym2.map (fun x : V' F => Sum.elim (fun v => v) (fun _ => eu e) x)) h
      simpa using this
    exact hef (Subtype.ext ((e_eq e).trans (h'.trans (e_eq f).symm)))

lemma owner_ne {g h : (G' F).edgeFinset} (hgh : g ≠ h) : owner g ≠ owner h :=
  fun h' => hgh (owner_inj h')

variable (hρ : Good F ρ)
include hρ

lemma ip_finite :
    {p : P2 | ∃ g₁ g₂ : (G' F).edgeFinset, g₁ ≠ g₂ ∧ p ∈ ri F ρ (owner g₁).1 (owner g₁).2 ∧
      p ∈ ri F ρ (owner g₂).1 (owner g₂).2}.Finite := by
  refine Set.Finite.subset (Set.finite_iUnion fun g₁ : (G' F).edgeFinset =>
    Set.finite_iUnion fun g₂ : (G' F).edgeFinset => Set.finite_iUnion fun _ : g₁ ≠ g₂ =>
      (cr_sub hρ (owner_spec g₁).1 (owner_spec g₂).1 (owner_ne ‹_›)).finite) ?_
  rintro p ⟨g₁, g₂, hne, h1, h2⟩
  simp only [Set.mem_iUnion]
  exact ⟨g₁, g₂, hne, openSegment_subset_segment _ _ _ h1, openSegment_subset_segment _ _ _ h2⟩

open Classical in
/-- The straight-line drawing of the subdivided graph. -/
def geo : GeometricArcDrawing (G' F) where
  vertexPlacement := P F ρ
  vertexPlacement_injective := P_inj hρ
  edgeSource g := pos F ρ (owner g).1 (owner g).2
  edgeTarget g := pos F ρ (owner g).1 ((owner g).2 + 1)
  edgeCarrier g := cr F ρ (owner g).1 (owner g).2
  edgeRelativeInterior g := ri F ρ (owner g).1 (owner g).2
  edgeArc_endpoints g := by
    obtain ⟨hi, hg⟩ := owner_spec g
    refine ⟨vtx F (owner g).1 (owner g).2, vtx F (owner g).1 ((owner g).2 + 1), ?_, hg,
      Or.inl ⟨(P_vtx _ (by omega)).symm, (P_vtx _ (by omega)).symm⟩⟩
    have := SimpleGraph.mem_edgeFinset.mp g.2
    rw [hg] at this
    exact this
  edge_is_simple_lineSegment_or_circularArc g :=
    Or.inl ⟨pos_ne_succ hρ _ (owner_spec g).1, rfl, rfl⟩
  no_vertex_in_edge_interior w g := P_not_ri hρ w (owner_spec g).1
  no_shared_nondegenerate_subarc := by
    rintro g₁ g₂ hne ⟨γ, -, -, h01, hsub⟩
    exact h01 ((cr_sub hρ (owner_spec g₁).1 (owner_spec g₂).1 (owner_ne hne))
      (hsub ⟨_, rfl⟩) (hsub ⟨_, rfl⟩))
  intersectionPoints := (ip_finite hρ).toFinset
  intersectionPoints_spec p := by rw [Set.Finite.mem_toFinset]; rfl
  localPairCount := (ip_finite hρ).toFinset.sum fun p =>
    Nat.choose (((Finset.univ : Finset (G' F).edgeFinset).filter
      (fun g => p ∈ ri F ρ (owner g).1 (owner g).2)).card) 2
  localPairCount_eq := rfl

omit hρ in
lemma vtx_inner_inr (e : G.edgeFinset) {k : ℕ} (h0 : 0 < k) (hk : k < 2 * n F e - 1) :
    ∃ m, vtx F e k = Sum.inr ⟨e, m⟩ := by
  rcases vtx_cases (F := F) e (i := k) (by omega) with ⟨-, -, m, -, hv⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · exact ⟨m, hv⟩
  · omega
  · omega

omit hρ in
/-- The subdivision of `G` by the cut points. -/
def subdiv (F : PolyFamily D) : Subdivision G (G' F) where
  ι := Sum.inl
  ι_inj := Sum.inl_injective
  path e := List.ofFn fun i : Fin (2 * n F e) => vtx F e i
  two_le e := by simp; have := one_le_n (F := F) e; omega
  path_first e h := by
    simp only [List.getElem_ofFn, Fin.val_mk]
    rcases vtx_cases (F := F) e (i := 0) (by omega) with ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
    · omega
    · exact h
    · have := one_le_n (F := F) e; omega
  path_last e h := by
    simp only [List.getElem_ofFn, List.length_ofFn]
    have := one_le_n (F := F) e
    rcases vtx_cases (F := F) e (i := 2 * n F e - 1) le_rfl with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
    · omega
    · omega
    · exact h
  nodup e := by
    rw [List.nodup_ofFn]
    intro a b h
    exact Fin.ext (vtx_inj (by omega) (by omega) h)
  adj e k hk := by
    simp only [List.getElem_ofFn, List.length_ofFn] at hk ⊢
    rw [G', SimpleGraph.fromRel_adj]
    refine ⟨fun h => ?_, Or.inl ⟨e, k, hk, rfl, rfl⟩⟩
    have := vtx_inj (by omega) (by omega) h
    omega
  inner_not_ι e k hk h0 := by
    simp only [List.getElem_ofFn, List.length_ofFn] at hk ⊢
    obtain ⟨m, hm⟩ := vtx_inner_inr (F := F) e h0 (by omega)
    rw [hm]
    rintro ⟨v, hv⟩
    exact Sum.inl_ne_inr hv
  inner_private e f hef k hk h0 := by
    simp only [List.getElem_ofFn, List.length_ofFn] at hk ⊢
    rw [List.mem_ofFn]
    rintro ⟨j, hj⟩
    have := end_of_eq hef (a := k) (b := j) (by omega) (by omega) hj.symm
    omega

omit hρ in
lemma owner_pe (e : G.edgeFinset) (k : ℕ) (hk : k + 1 < ((subdiv F).path e).length) :
    owner ((subdiv F).pe e k hk) = (e, k) := by
  have hk' : k + 1 < 2 * n F e := by simpa [subdiv] using hk
  have hs := (owner_spec ((subdiv F).pe e k hk))
  have h2 : ((subdiv F).pe e k hk).1 = s(vtx F e k, vtx F e (k + 1)) := by
    simp [Subdivision.pe, subdiv]
  exact owner_unique hs.1 hk' (hs.2.symm.trans h2)

/-- The strong polygonal replacement of `geo` has no self-crossing subdivided edges. -/
lemma noSelfCross (D' : OrdinaryPolygonalDrawing (G' F))
    (hloc : ∀ ⦃g h : (G' F).edgeFinset⦄ ⦃p : P2⦄, g ≠ h →
      p ∈ (D'.edgeArc g).relativeInterior → p ∈ (D'.edgeArc h).relativeInterior →
        ∃ x, x ∈ (geo hρ).edgeRelativeInterior g ∧ x ∈ (geo hρ).edgeRelativeInterior h) :
    Subdivision.NoSelfCross (subdiv F) D' := by
  intro e k l hk hl hkl p hp1 hp2
  have hne : (subdiv F).pe e k hk ≠ (subdiv F).pe e l hl := by
    intro h
    have := congrArg owner h
    rw [owner_pe, owner_pe] at this
    exact hkl (congrArg Prod.snd this)
  obtain ⟨x, hx1, hx2⟩ := hloc hne hp1 hp2
  change x ∈ ri F ρ _ _ at hx1 hx2
  rw [owner_pe] at hx1 hx2
  have hk' : k + 1 < 2 * n F e := by simpa [subdiv] using hk
  have hl' : l + 1 < 2 * n F e := by simpa [subdiv] using hl
  obtain ⟨-, -, -, -, -, -, hee, -⟩ := ri_disj hρ hk' hl' (by simp [hkl]) hx1 hx2
  exact hee rfl

end PF

end OMA.AlbertsonFoundations
