import Albertson.CornerCut4
import Tablet.CrossingLemma

/-!
# The bridge: the crossing lemma for our crossing number

From a drawing `D` we build a polygonal family (`exists_polyFamily`), cut its corners into a
straight-line drawing of a subdivision whose local pair count is at most the crossings of `D`
(`localPairCount_le`), apply Pegden's polygonal replacement in its strong form, and smooth the
subdivision back (`Subdivision.smoothing`).  So Pegden's `CrossingNumber` is at most our
`crossingNumber`, and the crossing lemma `cr(G) ≥ m³/(100 n²)` transfers.

The crossing lemma itself (`CrossingLemma`) and the polygonal replacement are from Pegden's
crossing-consequences development; the polygonal redrawing is from Begué's schoenflies-lean.
-/

set_option linter.unusedSectionVars false

open Set OMA.S_opg_crossing_numbers_and_coloring Schoenflies

noncomputable section

namespace OMA.AlbertsonFoundations

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet] {D : Drawing G}

namespace PF

variable {F : PolyFamily D} {ρ : ℝ}

/-- Coordinates of a point of the Euclidean plane. -/
def ofPlane (z : P2) : ℝ × ℝ := (z 0, z 1)

omit [Fintype V] [Fintype G.edgeSet] in
lemma ofPlane_toPlane (q : ℝ × ℝ) : ofPlane (toPlane q) = q := by simp [ofPlane, toPlane]

/-- The corner of a chord. -/
def cnr (g : (G' F).edgeFinset) : P2 := vx F (owner g).1 ((owner g).2 / 2 + 1)

/-- The original edge of an edge of the subdivision. -/
def ownE (g : (G' F).edgeFinset) : G.edgeSet := toE (owner g).1

lemma toE_inj {e f : G.edgeFinset} (h : toE e = toE f) : e = f :=
  Subtype.ext (congrArg (fun x : G.edgeSet => x.1) h)

variable (hρ : Good F ρ)
include hρ

lemma pair_info {g h : (G' F).edgeFinset} (hgh : g ≠ h) {p : P2}
    (h1 : p ∈ ri F ρ (owner g).1 (owner g).2) (h2 : p ∈ ri F ρ (owner h).1 (owner h).2) :
    (owner g).1 ≠ (owner h).1 ∧ cnr g = cnr h ∧ cnr g ∉ range (vpt D) ∧
      cnr g ∈ (F.A (owner g).1).carrier ∧ cnr h ∈ (F.A (owner h).1).carrier := by
  obtain ⟨k, l, hi, hj, hk, hl, hef, hx⟩ :=
    ri_disj hρ (owner_spec g).1 (owner_spec h).1 (owner_ne hgh) h1 h2
  have c1 : cnr g = vx F (owner g).1 (k + 1) := by
    unfold cnr; rw [hi]; congr 1; omega
  have c2 : cnr h = vx F (owner h).1 (l + 1) := by
    unfold cnr; rw [hj]; congr 1; omega
  refine ⟨hef, by rw [c1, c2, hx], by rw [c1]; exact vx_inner (by omega) hk, ?_, ?_⟩
  · rw [c1]; exact PolygonalArcVertexMemCarrier _ (vx_mem (by omega))
  · rw [c2]; exact PolygonalArcVertexMemCarrier _ (vx_mem (by omega))

/-- The chord of a subdivided edge at a given corner is unique. -/
lemma chord_unique {g h : (G' F).edgeFinset} {g' h' : (G' F).edgeFinset} (hgh : g ≠ h) (hgh' : g' ≠ h')
    {p p' : P2} (h1 : p ∈ ri F ρ (owner g).1 (owner g).2) (h2 : p ∈ ri F ρ (owner h).1 (owner h).2)
    (h1' : p' ∈ ri F ρ (owner g').1 (owner g').2) (h2' : p' ∈ ri F ρ (owner h').1 (owner h').2)
    (he : (owner g).1 = (owner g').1) (hc : cnr g = cnr g') : g = g' := by
  obtain ⟨k, l, hi, -, hk, -, -, -⟩ :=
    ri_disj hρ (owner_spec g).1 (owner_spec h).1 (owner_ne hgh) h1 h2
  obtain ⟨k', l', hi', -, hk', -, -, -⟩ :=
    ri_disj hρ (owner_spec g').1 (owner_spec h').1 (owner_ne hgh') h1' h2'
  apply owner_inj
  have c1 : cnr g = vx F (owner g).1 (k + 1) := by unfold cnr; rw [hi]; congr 1; omega
  have c2 : cnr g' = vx F (owner g').1 (k' + 1) := by unfold cnr; rw [hi']; congr 1; omega
  rw [c1, c2, ← he] at hc
  rw [← he] at hk'
  have := vx_inj (by omega) (by omega) hc
  refine Prod.ext he ?_
  rw [hi, hi']; omega

/-- **Counting.** The local pair count of the straight-line drawing is at most the number of
crossings of the original drawing. -/
theorem localPairCount_le : ((geo hρ).localPairCount : ℕ∞) ≤ crossingCount D := by
  classical
  let S : P2 → Finset (G' F).edgeFinset := fun p =>
    Finset.univ.filter fun g => p ∈ ri F ρ (owner g).1 (owner g).2
  let T := (ip_finite hρ).toFinset.sigma fun p => (S p).offDiag.image Sym2.mk.uncurry
  have hcount : (geo hρ).localPairCount = T.card := by
    rw [Finset.card_sigma]
    show Finset.sum _ _ = _
    refine Finset.sum_congr rfl fun p _ => ?_
    convert (Sym2.card_image_offDiag (S p)).symm
  let φ : (Σ _ : P2, Sym2 (G' F).edgeFinset) → Sym2 G.edgeSet × (ℝ × ℝ) := fun x =>
    (Sym2.map ownE x.2, ofPlane (cnr x.2.out.1))
  have hmemT : ∀ x ∈ T, ∃ g h, g ≠ h ∧ x.2 = s(g, h) ∧ x.1 ∈ ri F ρ (owner g).1 (owner g).2 ∧
      x.1 ∈ ri F ρ (owner h).1 (owner h).2 := by
    rintro ⟨p, z⟩ hx
    rw [Finset.mem_sigma, Finset.mem_image] at hx
    obtain ⟨-, ⟨g, h⟩, hgh, rfl⟩ := hx
    rw [Finset.mem_offDiag] at hgh
    obtain ⟨hg, hh, hne⟩ := hgh
    exact ⟨g, h, hne, rfl, (Finset.mem_filter.mp hg).2, (Finset.mem_filter.mp hh).2⟩
  have hcnr : ∀ x ∈ T, ∀ g h, g ≠ h → x.2 = s(g, h) → x.1 ∈ ri F ρ (owner g).1 (owner g).2 →
      x.1 ∈ ri F ρ (owner h).1 (owner h).2 → cnr x.2.out.1 = cnr g := by
    intro x _ g h hne hz h1 h2
    have hm := Sym2.out_fst_mem x.2
    generalize x.2.out.1 = a at hm ⊢
    rw [hz, Sym2.mem_iff] at hm
    rcases hm with hm | hm
    · rw [hm]
    · rw [hm]; exact (pair_info hρ hne h1 h2).2.1.symm
  have hinj : Set.InjOn φ T := by
    intro x hx y hy hxy
    obtain ⟨g, h, hne, hz, h1, h2⟩ := hmemT x hx
    obtain ⟨g', h', hne', hz', h1', h2'⟩ := hmemT y hy
    simp only [φ, Prod.mk.injEq] at hxy
    obtain ⟨hs, hc⟩ := hxy
    have hc' : cnr g = cnr g' := by
      rw [← hcnr x hx g h hne hz h1 h2, ← hcnr y hy g' h' hne' hz' h1' h2']
      have := congrArg toPlane hc
      have e1 : ∀ z : P2, toPlane (ofPlane z) = z := by
        intro z; ext i; fin_cases i <;> simp [toPlane, ofPlane]
      rw [e1, e1] at this; exact this
    have hgh := (pair_info hρ hne h1 h2).2.1
    have hgh' := (pair_info hρ hne' h1' h2').2.1
    rw [hz, hz', Sym2.map_pair_eq, Sym2.map_pair_eq, Sym2.eq_iff] at hs
    have hzz : x.2 = y.2 := by
      rw [hz, hz']
      rcases hs with ⟨a, b⟩ | ⟨a, b⟩
      · rw [chord_unique hρ hne hne' h1 h2 h1' h2' (toE_inj a) hc',
          chord_unique hρ (Ne.symm hne) (Ne.symm hne') h2 h1 h2' h1' (toE_inj b)
            (by rw [← hgh, hc', hgh'])]
      · rw [chord_unique hρ hne (Ne.symm hne') h1 h2 h2' h1' (toE_inj a) (by rw [hc', hgh']),
          chord_unique hρ (Ne.symm hne) hne' h2 h1 h1' h2' (toE_inj b) (by rw [← hgh, hc'])]
        exact Sym2.eq_swap
    obtain ⟨p, z⟩ := x
    obtain ⟨p', z'⟩ := y
    simp only at hzz hz hz' h1 h2 h1' h2'
    subst hzz
    have hpp : p = p' := by
      rw [hz] at hz'
      have hsub := cr_sub hρ (owner_spec g).1 (owner_spec h).1 (owner_ne hne)
      rcases Sym2.eq_iff.mp hz' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hsub ⟨openSegment_subset_segment _ _ _ h1, openSegment_subset_segment _ _ _ h2⟩
          ⟨openSegment_subset_segment _ _ _ h1', openSegment_subset_segment _ _ _ h2'⟩
      · exact hsub ⟨openSegment_subset_segment _ _ _ h1, openSegment_subset_segment _ _ _ h2⟩
          ⟨openSegment_subset_segment _ _ _ h2', openSegment_subset_segment _ _ _ h1'⟩
    rw [hpp]
  have hsub : (T.image φ : Set (Sym2 G.edgeSet × (ℝ × ℝ))) ⊆ crossings D := by
    intro c hc
    rw [Finset.coe_image] at hc
    obtain ⟨x, hx, rfl⟩ := hc
    obtain ⟨g, h, hne, hz, h1, h2⟩ := hmemT x hx
    obtain ⟨hef, hgh, hnv, hcg, hch⟩ := pair_info hρ hne h1 h2
    obtain ⟨q, hq, hmem⟩ := F.cross _ _ hef (cnr g) hcg (hgh ▸ hch) hnv
    have : φ x = (s(toE (owner g).1, toE (owner h).1), q) := by
      simp only [φ]
      rw [hcnr x hx g h hne hz h1 h2, hz, Sym2.map_pair_eq, ← hq, ofPlane_toPlane]
      rfl
    rw [this]; exact hmem
  calc ((geo hρ).localPairCount : ℕ∞) = (T.card : ℕ∞) := by rw [hcount]
    _ = ((T.image φ).card : ℕ∞) := by rw [Finset.card_image_of_injOn hinj]
    _ = (T.image φ : Set (Sym2 G.edgeSet × (ℝ × ℝ))).encard :=
        (Set.encard_coe_eq_coe_finsetCard _).symm
    _ ≤ crossingCount D := Set.encard_le_encard hsub

end PF

end OMA.AlbertsonFoundations

namespace OMA.AlbertsonFoundations

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]

/-- Every drawing can be turned into an ordinary polygonal drawing with no more crossings. -/
theorem exists_ordinary_le (D : Drawing G) :
    ∃ DG : OrdinaryPolygonalDrawing G, (DG.crossingSet.card : ℕ∞) ≤ crossingCount D := by
  obtain ⟨F⟩ := exists_polyFamily D
  obtain ⟨ρ, hρ⟩ := PF.exists_good F
  obtain ⟨D'', hcard, -, hloc⟩ := polygonalReplacement_strong (PF.G' F) (PF.geo hρ)
  obtain ⟨DG, hDG⟩ := Subdivision.smoothing (PF.noSelfCross hρ D'' hloc)
  refine ⟨DG, ?_⟩
  calc (DG.crossingSet.card : ℕ∞) ≤ D''.crossingSet.card := by exact_mod_cast hDG
    _ ≤ (PF.geo hρ).localPairCount := by exact_mod_cast hcard
    _ ≤ crossingCount D := PF.localPairCount_le hρ

/-- Pegden's crossing number is at most ours. -/
theorem CrossingNumber_le_crossingNumber : (CrossingNumber G : ℕ∞) ≤ crossingNumber G := by
  refine le_iInf fun D => ?_
  obtain ⟨DG, h⟩ := exists_ordinary_le D
  have h1 : CrossingNumber G ≤ DG.crossingSet.card := by
    unfold CrossingNumber; exact Nat.sInf_le ⟨DG, rfl⟩
  exact le_trans (by exact_mod_cast h1) h

/-- **Crossing lemma for our crossing number**: `cr(G) ≥ m³ / (100 n²)` when `m ≥ 4n`, `n ≥ 1`. -/
theorem crossingNumber_ge_cubic (hn : 1 ≤ Fintype.card V)
    (he : 4 * Fintype.card V ≤ G.edgeFinset.card) :
    crossingNumber G ≠ ⊤ ∧
      (G.edgeFinset.card : ℝ) ^ 3 / (100 * (Fintype.card V : ℝ) ^ 2) ≤
        ((crossingNumber G).toNat : ℝ) := by
  have htop := (OMA.AlbertsonRegression.crossingNumber_lt_top G).ne
  refine ⟨htop, (CrossingLemma G hn he).trans ?_⟩
  have h := (CrossingNumber_le_crossingNumber (G := G))
  rw [← ENat.natCast_toNat htop] at h
  exact_mod_cast h

end OMA.AlbertsonFoundations

#print axioms OMA.AlbertsonFoundations.exists_ordinary_le
#print axioms OMA.AlbertsonFoundations.CrossingNumber_le_crossingNumber
#print axioms OMA.AlbertsonFoundations.crossingNumber_ge_cubic
