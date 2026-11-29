/-
# Gallai's theorem (E5)

**Theorem (Gallai 1963).** A `k`-critical graph whose complement is connected has at least
`2k - 1` vertices. Equivalently, a `k`-critical graph on at most `2k - 2` vertices has a
disconnected complement, hence is a join of two smaller critical graphs.

T. Gallai, Kritische Graphen II, Magyar Tud. Akad. Mat. Kutató Int. Közl. 8 (1963) 373–395.
Proof: M. Stehlík, Critical graphs with connected complements, JCTB 89 (2003) 189–194, in the
form of M. Stiebitz, P. Storch, B. Toft, J. Comb. 7 (2016), §6 (Claims 6.4.1–6.4.3).
-/
import AlbertsonComb.Gallai3

open Finset

set_option linter.unusedSectionVars false

namespace AlbertsonComb

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}

/-- One step: same colour under `f1` or under `f2`. -/
def R2 (f1 f2 : V → Fin k) (x y : V) : Prop := f1 x = f1 y ∨ f2 x = f2 y

lemma R2_symm' {f1 f2 : V → Fin k} {x y : V} (h : R2 f1 f2 x y) : R2 f1 f2 y x :=
  h.imp Eq.symm Eq.symm

lemma rtg_symm {f1 f2 : V → Fin k} {x y : V} (h : Relation.ReflTransGen (R2 f1 f2) x y) :
    Relation.ReflTransGen (R2 f1 f2) y x := by
  induction h with
  | refl => exact .refl
  | tail _ hyz ih => exact Relation.ReflTransGen.head (R2_symm' hyz) ih

lemma rtg_swap {f1 f2 : V → Fin k} {x y : V} (h : Relation.ReflTransGen (R2 f1 f2) x y) :
    Relation.ReflTransGen (R2 f2 f1) x y := by
  induction h with
  | refl => exact .refl
  | tail _ hyz ih => exact ih.tail (by unfold R2 at *; exact hyz.symm)

lemma chain_of_rtg {f1 f2 : V → Fin k} {u w : V} (h : Relation.ReflTransGen (R2 f1 f2) u w) :
    ∃ q a b, IsChain f1 f2 q a b ∧ a 0 = u ∧ b q = w := by
  induction h with
  | refl => exact ⟨0, fun _ => u, fun _ => u, ⟨fun _ _ => rfl, fun _ h => absurd h (by omega)⟩,
      rfl, rfl⟩
  | tail _ hyz ih =>
    rename_i y z _
    obtain ⟨q, a, b, hc, ha, hb⟩ := ih
    rcases hyz with h1 | h2
    · refine ⟨q + 1, fun i => if i = q + 1 then z else a i, fun i => if i = q + 1 then z else b i,
        ⟨fun t ht => ?_, fun t ht => ?_⟩, by simp [ha], by simp⟩
      · by_cases h : t = q + 1
        · simp [h]
        · simp only [if_neg h]; exact hc.h2 t (by omega)
      · rw [if_neg (by omega)]
        by_cases h : t + 1 = q + 1
        · rw [if_pos h, show t = q by omega, hb]; exact h1
        · rw [if_neg h]; exact hc.h1 t (by omega)
    · refine ⟨q, a, fun i => if i = q then z else b i, ⟨fun t ht => ?_, fun t ht => ?_⟩, ha,
        by simp⟩
      · by_cases h : t = q
        · rw [if_pos h, h, hc.h2 q le_rfl, hb]; exact h2
        · rw [if_neg h]; exact hc.h2 t ht
      · rw [if_neg (by omega)]; exact hc.h1 t ht

variable (hnc : ¬ G.Colorable (k - 1))
include hnc

/-- **Claim 6.4.1.** Two distinct singleton classes of a `v`-extreme colouring are never
connected through common `f1`- or `f2`-colours. -/
theorem claim641 (f1 f2 : G.Coloring (Fin k)) {v : V} (hext : Extreme f1 v) {u w : V}
    (hu : Iso1 f1 u) (hw : Iso1 f1 w) (huw : u ≠ w)
    (h : Relation.ReflTransGen (R2 f1 f2) u w) : False := by
  classical
  have key : ∀ x y, Iso1 f1 x → Iso1 f1 y → x ≠ y → y ≠ v →
      Relation.ReflTransGen (R2 f1 f2) x y → False := by
    intro x y hx hy hxy hyv hr
    obtain ⟨q, a, b, hc, ha, hb⟩ := chain_of_rtg hr
    have hex : ∃ n a b, Good v f1 f2 n a b :=
      ⟨q, a, b, hc, ha ▸ hx, hb ▸ hy, hb ▸ hyv, by rw [ha, hb]; exact hxy⟩
    obtain ⟨a', b', hg⟩ := Nat.find_spec hex
    exact no_min_good hnc f1 f2 hext hg
      (fun q' hq' a'' b'' hg' => Nat.find_min hex hq' ⟨a'', b'', hg'⟩)
  by_cases hwv : w = v
  · exact key w u hw hu (Ne.symm huw) (fun h' => huw (h'.trans hwv.symm))
      (rtg_symm h)
  · exact key u w hu hw huw hwv h

omit hnc in
lemma exists_extreme {v : V} (h : ∃ g : G.Coloring (Fin k), Iso1 g v) :
    ∃ f : G.Coloring (Fin k), Extreme f v := by
  classical
  have hex : ∃ n, ∃ g : G.Coloring (Fin k), Iso1 g v ∧ (isoSet g).card = n :=
    ⟨_, h.choose, h.choose_spec, rfl⟩
  obtain ⟨g, hg, hgc⟩ := Nat.find_spec hex
  exact ⟨g, hg, fun g' hg' => hgc ▸ Nat.find_min' hex ⟨g', hg', rfl⟩⟩

/-- The component of `x` under the steps `R2 f1 f2`. -/
noncomputable def comp (f1 f2 : V → Fin k) (x : V) : Finset V := by
  classical exact univ.filter (fun y => Relation.ReflTransGen (R2 f1 f2) x y)

omit hnc in
lemma mem_comp {f1 f2 : V → Fin k} {x y : V} :
    y ∈ comp f1 f2 x ↔ Relation.ReflTransGen (R2 f1 f2) x y := by
  classical simp [comp]

omit hnc in
lemma comp_closed1 (f1 f2 : V → Fin k) (x : V) : Closed f1 (comp f1 f2 x) := by
  intro y z hyz
  simp only [mem_comp]
  exact ⟨fun h => h.tail (Or.inl hyz), fun h => h.tail (Or.inl hyz.symm)⟩

omit hnc in
lemma comp_closed2 (f1 f2 : V → Fin k) (x : V) : Closed f2 (comp f1 f2 x) := by
  intro y z hyz
  simp only [mem_comp]
  exact ⟨fun h => h.tail (Or.inr hyz), fun h => h.tail (Or.inr hyz.symm)⟩

/-- **Proposition 6.3(b).** -/
lemma same_comp (f1 f3 : G.Coloring (Fin k)) {v1 v2 : V} (h1 : Iso1 f1 v1) (h3 : Iso1 f3 v2)
    (hna : ¬ G.Adj v1 v2) (hne : v1 ≠ v2) : Relation.ReflTransGen (R2 f1 f3) v1 v2 := by
  by_contra hr
  set X := comp f1 f3 v1
  obtain ⟨ψ, hψ⟩ := glue_closed hnc f3 f1 (comp_closed2 f1 f3 v1) (comp_closed1 f1 f3 v1)
  have hv1 : v1 ∈ X := mem_comp.mpr Relation.ReflTransGen.refl
  have hv2 : v2 ∉ X := fun h => hr (mem_comp.mp h)
  have i1 := (iso_glue (comp_closed2 f1 f3 v1) (comp_closed1 f1 f3 v1) hψ v1).mpr
    (Or.inl ⟨hv1, h1⟩)
  have i2 := (iso_glue (comp_closed2 f1 f3 v1) (comp_closed1 f1 f3 v1) hψ v2).mpr
    (Or.inr ⟨hv2, h3⟩)
  exact hna (iso_adj hnc ψ i1 i2 hne)

omit hnc in
lemma erase_glue {f1 f3 ψ : V → Fin k} {X : Finset V} {v1 v2 : V} (h1 : Closed f1 X)
    (h3 : Closed f3 X) (hv1 : v1 ∈ X) (hv2 : v2 ∈ X) (hI1 : ∀ u ∈ X, Iso1 f1 u → u = v1)
    (hI3 : ∀ u ∈ X, Iso1 f3 u → u = v2) (hiso3 : Iso1 f3 v2)
    (hψ : ∀ x y, ψ x = ψ y ↔ (x ∈ X ∧ y ∈ X ∧ f3 x = f3 y) ∨ (x ∉ X ∧ y ∉ X ∧ f1 x = f1 y)) :
    Iso1 ψ v2 ∧ (isoSet ψ).erase v2 = (isoSet f1).erase v1 := by
  refine ⟨(iso_glue h1 h3 hψ v2).mpr (Or.inl ⟨hv2, hiso3⟩), ?_⟩
  ext x
  simp only [mem_erase, mem_isoSet, iso_glue h1 h3 hψ x]
  constructor
  · rintro ⟨hx2, ⟨hxX, hx⟩ | ⟨hxX, hx⟩⟩
    · exact absurd (hI3 x hxX hx) hx2
    · exact ⟨fun h => hxX (h ▸ hv1), hx⟩
  · rintro ⟨hx1, hx⟩
    have hxX : x ∉ X := fun h => hx1 (hI1 x h hx)
    exact ⟨fun h => hxX (h ▸ hv2), Or.inr ⟨hxX, hx⟩⟩

/-- **Claim 6.4.2.** Shifting the distinguished singleton along a non-edge. -/
theorem claim642 (hex : ∀ v, ∃ g : G.Coloring (Fin k), Iso1 g v) (f1 : G.Coloring (Fin k))
    {v1 v2 : V} (hext1 : Extreme f1 v1) (hna : ¬ G.Adj v1 v2) (hne : v1 ≠ v2) :
    ∃ f2 : G.Coloring (Fin k), Extreme f2 v2 ∧ (isoSet f2).erase v2 = (isoSet f1).erase v1 := by
  obtain ⟨f3, hext3⟩ := exists_extreme (hex v2)
  set X := comp f1 f3 v1
  have c1 := comp_closed1 f1 f3 v1
  have c3 := comp_closed2 f1 f3 v1
  have hv1 : v1 ∈ X := mem_comp.mpr Relation.ReflTransGen.refl
  have r12 := same_comp hnc f1 f3 hext1.1 hext3.1 hna hne
  have hv2 : v2 ∈ X := mem_comp.mpr r12
  have hI1 : ∀ u ∈ X, Iso1 f1 u → u = v1 := by
    intro u hu hiso
    by_contra h
    exact claim641 hnc f1 f3 hext1 hext1.1 hiso (Ne.symm h) (mem_comp.mp hu)
  have hI3 : ∀ u ∈ X, Iso1 f3 u → u = v2 := by
    intro u hu hiso
    by_contra h
    have : Relation.ReflTransGen (R2 f1 f3) v2 u :=
      (rtg_symm r12).trans (mem_comp.mp hu)
    exact claim641 hnc f3 f1 hext3 hext3.1 hiso (Ne.symm h) (rtg_swap this)
  obtain ⟨f2, hf2⟩ := glue_closed hnc f1 f3 c1 c3
  obtain ⟨hiso2, heq2⟩ := erase_glue c1 c3 hv1 hv2 hI1 hI3 hext3.1 hf2
  obtain ⟨f4, hf4⟩ := glue_closed hnc f3 f1 c3 c1
  obtain ⟨hiso4, heq4⟩ := erase_glue c3 c1 hv2 hv1 hI3 hI1 hext1.1 hf4
  have card2 : (isoSet f2).card = (isoSet f1).card := by
    have := congrArg Finset.card heq2
    rw [card_erase_of_mem (mem_isoSet.mpr hiso2),
      card_erase_of_mem (mem_isoSet.mpr hext1.1)] at this
    have p1 := Finset.card_pos.mpr ⟨_, mem_isoSet.mpr hiso2⟩
    have p2 := Finset.card_pos.mpr ⟨_, mem_isoSet.mpr hext1.1⟩
    omega
  have card4 : (isoSet f4).card = (isoSet f3).card := by
    have := congrArg Finset.card heq4
    rw [card_erase_of_mem (mem_isoSet.mpr hiso4),
      card_erase_of_mem (mem_isoSet.mpr hext3.1)] at this
    have p1 := Finset.card_pos.mpr ⟨_, mem_isoSet.mpr hiso4⟩
    have p2 := Finset.card_pos.mpr ⟨_, mem_isoSet.mpr hext3.1⟩
    omega
  refine ⟨f2, ⟨hiso2, fun g hg => ?_⟩, heq2⟩
  have a1 := hext1.2 f4 hiso4
  have a3 := hext3.2 g hg
  omega

/-- **Claim 6.4.3.** If the complement is connected, the distinguished singleton can be moved
to any vertex without changing the other singleton classes. -/
theorem claim643 (hex : ∀ v, ∃ g : G.Coloring (Fin k), Iso1 g v) (hconn : Gᶜ.Connected)
    (f : G.Coloring (Fin k)) {v : V} (hext : Extreme f v) (v' : V) :
    ∃ f' : G.Coloring (Fin k), Extreme f' v' ∧ (isoSet f').erase v' = (isoSet f).erase v := by
  have hr := (SimpleGraph.reachable_iff_reflTransGen _ _).mp (hconn.preconnected v v')
  induction hr with
  | refl => exact ⟨f, hext, rfl⟩
  | tail _ hyz ih =>
    rename_i y z _
    obtain ⟨fy, hexty, heqy⟩ := ih
    rw [SimpleGraph.compl_adj] at hyz
    obtain ⟨fz, hextz, heqz⟩ := claim642 hnc hex fy hexty hyz.2 hyz.1
    exact ⟨fz, hextz, heqz.trans heqy⟩

end AlbertsonComb
