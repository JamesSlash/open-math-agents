/-
# Dirac's excess theorem, part 2: identifying two nonadjacent vertices

Following the proof of Deuber, Kostochka and Sachs (as presented in A. Kostochka's lecture notes
"Sparse color-critical graphs", 2016): for nonadjacent `y, z` in a `k`-critical `G`, the graph
`H(G; y, z)` obtained by gluing `z` onto `y` is not `(k-1)`-colourable, hence contains a
`k`-critical subgraph `G*`; it contains the glued vertex, and its vertex set pulls back to a set
`P ∋ y, z` of `G` with the counting relation (6) and the degree facts (5).
-/
import AlbertsonComb.Dirac1

open Finset

set_option linter.unusedSectionVars false

namespace AlbertsonComb

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}

theorem IsCritical.card_ge (h : IsCritical G k) : k ≤ Fintype.card V := by
  by_contra hlt
  exact h.2.1 ((G.colorable_of_fintype).mono (by omega))

theorem IsCritical.colorable_of_hom {W : Type*} {G' : SimpleGraph W} (h : IsCritical G k)
    (f : G' →g G) (v : V) (hv : ∀ w, f w ≠ v) : G'.Colorable (k - 1) := by
  obtain ⟨c⟩ := h.induce_colorable (S := {x | x ≠ v}) ⟨v, by simp⟩
  exact ⟨c.comp ⟨fun w => ⟨f w, hv w⟩, fun hab => f.map_rel hab⟩⟩

/-- `H(G; y, z)`: glue `z` onto `y`. -/
def glue (G : SimpleGraph V) (y z : V) : SimpleGraph {v : V // v ≠ z} where
  Adj a b := a ≠ b ∧ (G.Adj a.1 b.1 ∨ (a.1 = y ∧ G.Adj z b.1) ∨ (b.1 = y ∧ G.Adj a.1 z))
  symm := ⟨fun a b h => ⟨h.1.symm, by
    rcases h.2 with h2 | h2 | h2
    · exact Or.inl h2.symm
    · exact Or.inr (Or.inr ⟨h2.1, h2.2.symm⟩)
    · exact Or.inr (Or.inl ⟨h2.1, h2.2.symm⟩)⟩⟩
  loopless := ⟨fun a h => h.1 rfl⟩

/-- The collapse map `V → V - z`, `z ↦ y`. -/
def clps (y z : V) (hyz : y ≠ z) (v : V) : {v : V // v ≠ z} :=
  if hv : v = z then ⟨y, hyz⟩ else ⟨v, hv⟩

variable {y z : V} {hyz : y ≠ z}

lemma clps_of_ne {v : V} (hv : v ≠ z) : clps y z hyz v = ⟨v, hv⟩ := dif_neg hv
lemma clps_z : clps y z hyz z = ⟨y, hyz⟩ := dif_pos rfl

theorem glue_not_colorable (h : IsCritical G k) (hyz : y ≠ z) (hn : ¬ G.Adj y z) :
    ¬ (glue G y z).Colorable (k - 1) := by
  rintro ⟨c⟩
  apply h.2.1
  refine ⟨SimpleGraph.Coloring.mk (fun v => c (clps y z hyz v)) (fun {a b} hab => c.valid ?_)⟩
  by_cases ha : a = z <;> by_cases hb : b = z
  · exact absurd (ha.trans hb.symm ▸ hab) (G.irrefl)
  · rw [ha] at hab
    have hby : b ≠ y := by rintro rfl; exact hn hab.symm
    rw [ha, clps_z, clps_of_ne hb]
    exact ⟨fun e => hby (congrArg Subtype.val e).symm, Or.inr (Or.inl ⟨rfl, hab⟩)⟩
  · rw [hb] at hab
    have hay : a ≠ y := by rintro rfl; exact hn hab
    rw [hb, clps_z, clps_of_ne ha]
    exact ⟨fun e => hay (congrArg Subtype.val e), Or.inr (Or.inr ⟨rfl, hab⟩)⟩
  · rw [clps_of_ne ha, clps_of_ne hb]
    exact ⟨fun e => hab.ne (congrArg Subtype.val e), Or.inl hab⟩

open Classical in
/-- Degree bound in a subgraph of the glued graph, through the collapse map. -/
lemma glue_degree_le (Gs : (glue G y z).Subgraph) {w : {v : V // v ≠ z}} (hw : w ∈ Gs.verts)
    [Fintype (Gs.coe.neighborSet ⟨w, hw⟩)] (s : Finset V)
    (hs : ∀ u, Gs.Adj w u → ∃ v ∈ s, clps y z hyz v = u) :
    Gs.coe.degree ⟨w, hw⟩ ≤
      ((s.filter (fun v => clps y z hyz v ∈ Gs.verts)).image (clps y z hyz)).card := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine card_le_card_of_injOn (fun u => u.1) (fun u hu => ?_) (fun a _ b _ e => Subtype.ext (by exact e))
  have hu' : Gs.Adj w u.1 := (SimpleGraph.mem_neighborFinset _ _ _).mp hu
  obtain ⟨v, hv, hvu⟩ := hs u.1 hu'
  exact mem_image.mpr ⟨v, mem_filter.mpr ⟨hv, hvu ▸ u.2⟩, hvu⟩

variable [DecidableRel G.Adj]

/-- **The identification package** (Deuber–Kostochka–Sachs, relations (4)–(6)). -/
theorem glue_package (h : IsCritical G k) (hyz : y ≠ z) (hn : ¬ G.Adj y z)
    (ih : ∀ (W : Type u) [Fintype W] [DecidableEq W] (G' : SimpleGraph W) [DecidableRel G'.Adj],
      Fintype.card W < Fintype.card V → IsCritical G' k → k < Fintype.card W →
      (k - 1) * Fintype.card W + (k - 3) ≤ ∑ w, G'.degree w) :
    ∃ P : Finset V, y ∈ P ∧ z ∈ P ∧ k + 1 ≤ P.card ∧
      (∑ v ∈ Pᶜ, G.degree v + (k - 1) * P.card +
          ∑ v ∈ P, ((G.neighborFinset v).filter (· ∉ P)).card +
          (if k + 1 < P.card then k - 3 else 0) ≤ ∑ v, G.degree v + (k - 1)) ∧
      (∀ x ∈ P, x ≠ y → x ≠ z → G.Adj x y → G.Adj x z → k ≤ G.degree x) ∧
      (∀ x ∈ P, x ≠ y → x ≠ z → ∀ w, G.Adj x w → w ∉ P → k ≤ G.degree x) ∧
      (P.card = k + 1 → G.IsClique (((P.erase y).erase z : Finset V) : Set V) ∧
        ∀ a ∈ (P.erase y).erase z, G.Adj a y ∨ G.Adj a z) := by
  classical
  set y' : {v : V // v ≠ z} := ⟨y, hyz⟩ with hy'def
  obtain ⟨Gs, hGs⟩ := exists_critical_subgraph (G := glue G y z) h.1 (glue_not_colorable h hyz hn)
  -- (4): the glued vertex lies in `G*`
  have hy' : y' ∈ Gs.verts := by
    by_contra hy
    apply hGs.2.1
    refine h.colorable_of_hom ⟨fun w => w.1.1, fun {a b} hab => ?_⟩ z (fun w => w.1.2)
    have hab' := Gs.adj_sub hab
    have ha : a.1.1 ≠ y := fun e => hy (by
      rw [hy'def]; exact (Subtype.ext (by exact e) : a.1 = (⟨y, hyz⟩ : {v : V // v ≠ z})) ▸ a.2)
    have hb : b.1.1 ≠ y := fun e => hy (by
      rw [hy'def]; exact (Subtype.ext (by exact e) : b.1 = (⟨y, hyz⟩ : {v : V // v ≠ z})) ▸ b.2)
    rcases hab'.2 with h2 | h2 | h2
    · exact h2
    · exact absurd h2.1 ha
    · exact absurd h2.1 hb
  let P : Finset V := univ.filter (fun v => (clps y z hyz) v ∈ Gs.verts)
  have memP : ∀ v, v ∈ P ↔ (clps y z hyz) v ∈ Gs.verts := fun v => by simp [P]
  have hyP : y ∈ P := (memP y).mpr (by rw [clps_of_ne hyz]; exact hy')
  have hzP : z ∈ P := (memP z).mpr (by rw [clps_z]; exact hy')
  let P' : Finset {v : V // v ≠ z} := univ.filter (· ∈ Gs.verts)
  have hPeq : P = insert z (P'.map ⟨Subtype.val, Subtype.val_injective⟩) := by
    ext v
    simp only [mem_insert, mem_map, Function.Embedding.coeFn_mk, P', mem_filter, mem_univ,
      true_and, memP]
    constructor
    · intro hv
      by_cases hvz : v = z
      · exact Or.inl hvz
      · exact Or.inr ⟨⟨v, hvz⟩, by rw [clps_of_ne hvz] at hv; exact hv, rfl⟩
    · rintro (rfl | ⟨w, hw, rfl⟩)
      · rw [clps_z]; exact hy'
      · rw [clps_of_ne w.2]; exact hw
  have hzP' : z ∉ P'.map ⟨Subtype.val, Subtype.val_injective⟩ := by
    simp only [mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
    exact fun w _ e => w.2 e
  have hsumP : ∀ f : V → ℕ, ∑ v ∈ P, f v = f z + ∑ w ∈ P', f w.1 := fun f => by
    rw [hPeq, sum_insert hzP', sum_map]; rfl
  have hcardP : P.card = P'.card + 1 := by
    rw [hPeq, card_insert_of_notMem hzP', card_map]
  have hcardV : Fintype.card Gs.verts = P'.card := by
    rw [← Fintype.card_coe P']
    exact Fintype.card_congr (Equiv.subtypeEquivRight (fun w => by simp [P']))
  -- degrees of `G*`
  let dG : {v : V // v ≠ z} → ℕ := fun w => if hw : w ∈ Gs.verts then Gs.coe.degree ⟨w, hw⟩ else 0
  have hsumGs : ∑ w : Gs.verts, Gs.coe.degree w = ∑ w ∈ P', dG w := by
    rw [Finset.sum_subtype P' (p := (· ∈ Gs.verts)) (fun w => by simp [P'])]
    refine Fintype.sum_congr _ _ (fun w => ?_)
    obtain ⟨w, hw⟩ := w
    simp only [dG, dif_pos hw]
    convert rfl
  have hNP : ∀ v, ((G.neighborFinset v).filter (fun u => (clps y z hyz) u ∈ Gs.verts)) =
      (G.neighborFinset v).filter (· ∈ P) := fun v => by
    ext u; simp [memP]
  have hnb : ∀ w : {v : V // v ≠ z}, w.1 ≠ y → ∀ u, Gs.Adj w u →
      ∃ v ∈ G.neighborFinset w.1, clps y z hyz v = u := by
    intro w hwy u hu
    have hu' := (Gs.adj_sub hu)
    rcases hu'.2 with h2 | h2 | h2
    · exact ⟨u.1, (G.mem_neighborFinset _ _).mpr h2, clps_of_ne u.2⟩
    · exact absurd h2.1 hwy
    · exact ⟨z, (G.mem_neighborFinset _ _).mpr h2.2, by rw [clps_z]; exact Subtype.ext h2.1.symm⟩
  have hdeg1 : ∀ w ∈ P', w ≠ y' → dG w ≤ ((G.neighborFinset w.1).filter (· ∈ P)).card := by
    intro w hw hwy
    have hwv : w ∈ Gs.verts := (mem_filter.mp hw).2
    simp only [dG, dif_pos hwv]
    refine (glue_degree_le (hyz := hyz) Gs hwv (G.neighborFinset w.1)
      (hnb w (fun e => hwy (Subtype.ext e)))).trans ?_
    rw [hNP]; exact card_image_le
  have hdeg2 : dG y' ≤ ((G.neighborFinset y).filter (· ∈ P)).card +
      ((G.neighborFinset z).filter (· ∈ P)).card := by
    simp only [dG, dif_pos hy']
    refine (glue_degree_le (hyz := hyz) Gs hy' (G.neighborFinset y ∪ G.neighborFinset z)
      (fun u hu => ?_)).trans ?_
    · have hu' := (Gs.adj_sub hu)
      have huy : u.1 ≠ y := fun e => hu'.1 (Subtype.ext e.symm)
      refine ⟨u.1, ?_, clps_of_ne u.2⟩
      rcases hu'.2 with h2 | h2 | h2
      · exact mem_union_left _ ((G.mem_neighborFinset _ _).mpr h2)
      · exact mem_union_right _ ((G.mem_neighborFinset _ _).mpr h2.2)
      · exact absurd h2.1 huy
    · rw [filter_union, hNP, hNP]
      exact card_image_le.trans (card_union_le _ _)
  -- inequality (6)
  have hy'P' : y' ∈ P' := mem_filter.mpr ⟨mem_univ _, hy'⟩
  have hGsum : ∑ w : Gs.verts, Gs.coe.degree w ≤
      ∑ v ∈ P, ((G.neighborFinset v).filter (· ∈ P)).card := by
    rw [hsumGs, hsumP]
    have e1 := add_sum_erase P' dG hy'P'
    have e2 := add_sum_erase P' (fun w => ((G.neighborFinset w.1).filter (· ∈ P)).card) hy'P'
    have e3 := sum_le_sum (fun w hw => hdeg1 w (mem_of_mem_erase hw) (ne_of_mem_erase hw))
      (s := P'.erase y')
    have e4 : ((G.neighborFinset y'.1).filter (· ∈ P)).card =
      ((G.neighborFinset y).filter (· ∈ P)).card := rfl
    have h2 := hdeg2
    omega
  have hcardGs : k ≤ Fintype.card Gs.verts := hGs.card_ge
  have hltV : Fintype.card Gs.verts < Fintype.card V := by
    rw [hcardV]
    exact lt_of_le_of_lt (card_le_univ P')
      (Fintype.card_subtype_lt (p := (· ≠ z)) (x := z) (by simp))
  have hlow : (k - 1) * Fintype.card Gs.verts +
      (if k + 1 < P.card then k - 3 else 0) ≤ ∑ w : Gs.verts, Gs.coe.degree w := by
    split_ifs with hbig
    · have hk' : k < Fintype.card Gs.verts := by omega
      have := ih Gs.verts Gs.coe hltV hGs hk'
      convert this
    · simp only [add_zero]
      rw [mul_comm, ← card_univ, ← smul_eq_mul]
      exact card_nsmul_le_sum _ _ _ (fun w _ => hGs.le_degree w)
  have hsplit : ∑ v, G.degree v = ∑ v ∈ Pᶜ, G.degree v + ∑ v ∈ P, G.degree v := by
    rw [add_comm, sum_add_sum_compl]
  have hdv : ∑ v ∈ P, G.degree v = ∑ v ∈ P, ((G.neighborFinset v).filter (· ∈ P)).card +
      ∑ v ∈ P, ((G.neighborFinset v).filter (· ∉ P)).card := by
    rw [← sum_add_distrib]
    refine sum_congr rfl (fun v _ => ?_)
    rw [← G.card_neighborFinset_eq_degree]
    exact (card_filter_add_card_filter_not _).symm
  have hkP : (k - 1) * P.card = (k - 1) * Fintype.card Gs.verts + (k - 1) := by
    rw [hcardP, hcardV, mul_add, mul_one]
  refine ⟨P, hyP, hzP, by omega, by omega, ?_, ?_, ?_⟩
  · -- (5)
    intro x hx hxy hxz hay haz
    have hxv : (⟨x, hxz⟩ : {v : V // v ≠ z}) ∈ Gs.verts := by
      have := (memP x).mp hx; rwa [clps_of_ne hxz] at this
    have hd := hGs.le_degree ⟨_, hxv⟩
    have hb := glue_degree_le (hyz := hyz) Gs hxv (G.neighborFinset x) (hnb _ hxy)
    have hsub : ((G.neighborFinset x).filter (fun v => clps y z hyz v ∈ Gs.verts)).image
        (clps y z hyz) ⊆ ((G.neighborFinset x).erase z).image (clps y z hyz) := by
      intro u hu
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hu
      by_cases hvz : v = z
      · subst hvz
        refine mem_image.mpr ⟨y, mem_erase.mpr ⟨hyz, (G.mem_neighborFinset _ _).mpr hay⟩, ?_⟩
        rw [clps_z, clps_of_ne hyz]
      · exact mem_image_of_mem _ (mem_erase.mpr ⟨hvz, (mem_filter.mp hv).1⟩)
    have h1 := (card_le_card hsub).trans card_image_le
    rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr haz), G.card_neighborFinset_eq_degree]
      at h1
    have h2 : k - 1 ≤ G.degree x - 1 := (hd.trans hb).trans h1
    have h3 : 1 ≤ G.degree x := by
      rw [← G.card_neighborFinset_eq_degree]
      exact card_pos.mpr ⟨z, (G.mem_neighborFinset _ _).mpr haz⟩
    have := h.1
    omega
  · intro x hx hxy hxz w hxw hwP
    have hxv : (⟨x, hxz⟩ : {v : V // v ≠ z}) ∈ Gs.verts := by
      have := (memP x).mp hx; rwa [clps_of_ne hxz] at this
    have hd := hGs.le_degree ⟨_, hxv⟩
    have hb := glue_degree_le (hyz := hyz) Gs hxv (G.neighborFinset x) (hnb _ hxy)
    have hsub : (G.neighborFinset x).filter (fun v => clps y z hyz v ∈ Gs.verts) ⊆
        (G.neighborFinset x).erase w := by
      intro v hv
      obtain ⟨hv1, hv2⟩ := mem_filter.mp hv
      exact mem_erase.mpr ⟨fun e => hwP (e ▸ (memP v).mpr hv2), hv1⟩
    have h1 := (card_image_le (f := clps y z hyz)).trans (card_le_card hsub)
    rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hxw), G.card_neighborFinset_eq_degree]
      at h1
    have h2 : k - 1 ≤ G.degree x - 1 := (hd.trans hb).trans h1
    have h3 : 1 ≤ G.degree x := by
      rw [← G.card_neighborFinset_eq_degree]
      exact card_pos.mpr ⟨w, (G.mem_neighborFinset _ _).mpr hxw⟩
    have := h.1
    omega
  · intro hPk
    have hk : Fintype.card Gs.verts = k := by omega
    have hmem : ∀ a ∈ (P.erase y).erase z, ∃ ha : a ≠ z,
        (⟨a, ha⟩ : {v : V // v ≠ z}) ∈ Gs.verts ∧ a ≠ y := by
      intro a haS
      obtain ⟨haz, haS'⟩ := mem_erase.mp haS
      obtain ⟨hay, haP⟩ := mem_erase.mp haS'
      refine ⟨haz, ?_, hay⟩
      have := (memP a).mp haP; rwa [clps_of_ne haz] at this
    refine ⟨fun a haS b hbS hab => ?_, fun a haS => ?_⟩
    · obtain ⟨haz, hav, hay⟩ := hmem a haS
      obtain ⟨hbz, hbv, hby⟩ := hmem b hbS
      have hadj := hGs.adj_of_card_eq hk (v := ⟨_, hav⟩) (w := ⟨_, hbv⟩)
        (fun e => hab (congrArg (fun t => t.1.1) e))
      have hg := Gs.adj_sub hadj
      rcases hg.2 with h2 | h2 | h2
      · exact h2
      · exact absurd h2.1 hay
      · exact absurd h2.1 hby
    · obtain ⟨haz, hav, hay⟩ := hmem a haS
      have hadj := hGs.adj_of_card_eq hk (v := ⟨_, hav⟩) (w := ⟨y', hy'⟩)
        (fun e => hay (congrArg (fun t => t.1.1) e))
      have hg := Gs.adj_sub hadj
      rcases hg.2 with h2 | h2 | h2
      · exact Or.inl h2
      · exact absurd h2.1 hay
      · exact Or.inr h2.2

end AlbertsonComb

#print axioms AlbertsonComb.glue_package
