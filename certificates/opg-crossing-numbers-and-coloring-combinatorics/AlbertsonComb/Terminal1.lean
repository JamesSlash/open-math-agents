/-
# Terminal factors I (Sadhu, Lemma 3.3, structural part)

If `H` is `k`-critical with no independent set of size 3, then the components of `Hᶜ` split
`H` as a join of factors `H[C]`, each `k_C`-critical with connected complement, of size exactly
`2 k_C - 1`, and `∑ k_C = k`.
-/
import AlbertsonComb.Gallai5

open Finset

set_option linter.unusedSectionVars false

namespace AlbertsonComb

section
variable {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W} {a : ℕ}

/-- `α(G) ≤ 2`: no three distinct pairwise nonadjacent vertices. -/
def NoIndep3 (G : SimpleGraph W) : Prop :=
  ∀ x y z : W, x ≠ y → y ≠ z → x ≠ z → G.Adj x y ∨ G.Adj y z ∨ G.Adj x z

theorem IsCritical.nonempty (h : IsCritical G a) : Nonempty W := by
  by_contra hV
  have : IsEmpty W := not_nonempty_iff.mp hV
  exact h.2.1 (SimpleGraph.Colorable.of_isEmpty _)

/-- A critical graph with `α ≤ 2` has at most `2a - 1` vertices (colour classes have size
`≤ 2`, and some class is a singleton). -/
theorem card_le_of_noIndep3 (h : IsCritical G a) (hα : NoIndep3 G) :
    Fintype.card W ≤ 2 * a - 1 := by
  obtain ⟨v⟩ := h.nonempty
  obtain ⟨f, hf⟩ := h.exists_iso v
  have hfib : ∀ c, (univ.filter (fun x => f x = c)).card ≤ 2 := by
    intro c
    by_contra hlt
    obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp
      (by omega : 2 < (univ.filter (fun x => f x = c)).card)
    simp only [mem_filter, mem_univ, true_and] at hx hy hz
    rcases hα x y z hxy hyz hxz with h1 | h1 | h1
    · exact f.valid h1 (hx.trans hy.symm)
    · exact f.valid h1 (hy.trans hz.symm)
    · exact f.valid h1 (hx.trans hz.symm)
  have h1 : (univ.filter (fun x => f x = f v)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    simp only [mem_filter, mem_univ, true_and] at hx hy
    rw [hf x hx, hf y hy]
  have hsum := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset W)) (t := univ)
    (f := f) (fun _ _ => Finset.mem_univ _)
  rw [card_univ] at hsum
  rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (f v))]
  have h2 : ∑ c ∈ univ.erase (f v), (univ.filter (fun x => f x = c)).card ≤
      (univ.erase (f v)).card • 2 :=
    Finset.sum_le_card_nsmul _ _ _ (fun c _ => hfib c)
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), card_univ, Fintype.card_fin,
    smul_eq_mul] at h2
  have h3 : (univ.filter (fun x => f x = f v)).card = (filter (fun x => f x = f v) univ).card :=
    rfl
  have := h.1
  omega

end

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ}

/-- The vertex set of a component of `Hᶜ`. -/
def part (H : SimpleGraph V) (i : Hᶜ.ConnectedComponent) : Set V :=
  {x | Hᶜ.connectedComponentMk x = i}

noncomputable instance (i : Hᶜ.ConnectedComponent) : Fintype (part H i) := Fintype.ofFinite _

lemma cross {x y : V} (hxy : Hᶜ.connectedComponentMk x ≠ Hᶜ.connectedComponentMk y) :
    H.Adj x y := by
  by_contra hn
  have hne : x ≠ y := by rintro rfl; exact hxy rfl
  exact hxy (SimpleGraph.ConnectedComponent.eq.mpr
    (SimpleGraph.Adj.reachable (by simp [SimpleGraph.compl_adj, hne, hn])))

lemma part_cross (i : Hᶜ.ConnectedComponent) : ∀ x ∈ part H i, ∀ y ∉ part H i, H.Adj x y :=
  fun _ hx _ hy => cross (fun h => hy (h.symm.trans hx))

lemma part_nonempty (i : Hᶜ.ConnectedComponent) : (part H i).Nonempty := by
  induction i using SimpleGraph.ConnectedComponent.ind with
  | h x => exact ⟨x, rfl⟩

lemma compl_induce_eq (S : Set V) : (H.induce S)ᶜ = Hᶜ.induce S := by
  ext a b
  simp [SimpleGraph.compl_adj, Subtype.ext_iff]

lemma induce_part_connected (i : Hᶜ.ConnectedComponent) : (H.induce (part H i))ᶜ.Connected := by
  rw [compl_induce_eq]
  induction i using SimpleGraph.ConnectedComponent.ind with
  | h x0 =>
  have key : ∀ y (hy : y ∈ part H (Hᶜ.connectedComponentMk x0)),
      (Hᶜ.induce (part H (Hᶜ.connectedComponentMk x0))).Reachable ⟨x0, rfl⟩ ⟨y, hy⟩ := by
    intro y hy
    have hr : Hᶜ.Reachable x0 y := (SimpleGraph.ConnectedComponent.eq.mp hy).symm
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    revert hy
    induction hr with
    | refl => intro _; exact SimpleGraph.Reachable.refl _
    | @tail z y' _ hzy ih =>
      intro hy
      have hz : z ∈ part H (Hᶜ.connectedComponentMk x0) :=
        (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hzy).trans hy
      exact (ih hz).trans (SimpleGraph.Adj.reachable
        (show (Hᶜ.induce _).Adj ⟨z, hz⟩ ⟨y', hy⟩ from hzy))
  have : Nonempty (part H (Hᶜ.connectedComponentMk x0)) := ⟨⟨x0, rfl⟩⟩
  exact ⟨fun a b => (key a.1 a.2).symm.trans (key b.1 b.2)⟩

/-- An induced subgraph on a set complete to its complement inherits criticality. -/
theorem IsCritical.induce_of_complete (h : IsCritical H k) (S : Set V) (hSne : S.Nonempty)
    (hS : ∀ x ∈ S, ∀ y ∉ S, H.Adj x y) : ∃ a, 0 < a ∧ a ≤ k ∧ IsCritical (H.induce S) a := by
  classical
  by_cases hSc : Sᶜ.Nonempty
  · have hJ : IsCritical (join (H.induce S) (H.induce Sᶜ)) k :=
      h.of_iso (joinIsoOfComplete S hS).symm
    obtain ⟨a, ha⟩ := exists_chromaticNumber_eq (H.induce S)
    obtain ⟨b, hb⟩ := exists_chromaticNumber_eq (H.induce Sᶜ)
    have ha0 : 0 < a := by
      rcases Nat.eq_zero_or_pos a with h0 | h0
      · have : Nonempty S := hSne.to_subtype
        rw [h0, Nat.cast_zero, SimpleGraph.chromaticNumber_eq_zero_iff] at ha
        exact absurd ha (not_isEmpty_of_nonempty _)
      · exact h0
    obtain ⟨h1, hab⟩ := hJ.join_left ha hb ha0
    exact ⟨a, ha0, by omega, h1⟩
  · have hU : S = Set.univ := by
      rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hSc; exact hSc
    subst hU
    exact ⟨k, h.1, le_rfl, h.of_iso (SimpleGraph.induceUnivIso H).symm⟩

/-- The critical index `k_C` of the factor on a component `C` of `Hᶜ`. -/
noncomputable def kf (H : SimpleGraph V) (i : Hᶜ.ConnectedComponent) : ℕ :=
  (H.induce (part H i)).chromaticNumber.toNat

theorem IsCritical.part_critical (h : IsCritical H k) (i : Hᶜ.ConnectedComponent) :
    IsCritical (H.induce (part H i)) (kf H i) ∧ 0 < kf H i ∧ kf H i ≤ k := by
  obtain ⟨a, ha0, hak, hc⟩ := h.induce_of_complete _ (part_nonempty i) (part_cross i)
  have : kf H i = a := by simp [kf, hc.chromaticNumber]
  rw [this]; exact ⟨hc, ha0, hak⟩

/-- **Factor sizes in the `α ≤ 2` case:** `|C| = 2 k_C - 1`. -/
theorem IsCritical.card_part (h : IsCritical H k) (hα : NoIndep3 H) (i : Hᶜ.ConnectedComponent) :
    Fintype.card (part H i) = 2 * kf H i - 1 := by
  obtain ⟨hc, -, -⟩ := h.part_critical i
  have h1 := gallai hc (induce_part_connected i)
  have h2 := card_le_of_noIndep3 hc (fun x y z hxy hyz hxz =>
    hα x y z (fun e => hxy (Subtype.ext e)) (fun e => hyz (Subtype.ext e))
      (fun e => hxz (Subtype.ext e)))
  omega

/-- **The critical indices of the factors add up to `k`.** -/
theorem IsCritical.sum_kf (h : IsCritical H k) : ∑ i, kf H i = k := by
  classical
  apply le_antisymm
  · obtain ⟨g⟩ := h.colorable
    let P : Hᶜ.ConnectedComponent → Finset (Fin k) := fun i =>
      (univ.filter (fun x => Hᶜ.connectedComponentMk x = i)).image g
    have hle : ∀ i, kf H i ≤ (P i).card := by
      intro i
      obtain ⟨hc, -, -⟩ := h.part_critical i
      let c : (H.induce (part H i)).Coloring (P i) :=
        SimpleGraph.Coloring.mk (fun x => ⟨g x, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)⟩)
          (fun {a b} hab heq => g.valid hab (congrArg Subtype.val heq))
      have hcol := c.colorable
      rw [Fintype.card_coe] at hcol
      by_contra hlt
      exact hc.2.1 (hcol.mono (by omega))
    have hdisj : ∀ i ∈ (univ : Finset Hᶜ.ConnectedComponent), ∀ j ∈ univ, i ≠ j →
        Disjoint (P i) (P j) := by
      intro i _ j _ hij
      rw [Finset.disjoint_left]
      intro c hci hcj
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hci
      obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hcj
      simp only [mem_filter, mem_univ, true_and] at hx hy
      exact g.valid (cross (H := H) (x := y) (y := x) (by rw [hx, hy]; exact fun e => hij e.symm))
        hxy
    calc ∑ i, kf H i ≤ ∑ i, (P i).card := Finset.sum_le_sum (fun i _ => hle i)
      _ = (univ.biUnion P).card := (Finset.card_biUnion hdisj).symm
      _ ≤ k := by simpa using Finset.card_le_univ (univ.biUnion P)
  · have hf : ∀ i, (H.induce (part H i)).Coloring (Fin (kf H i)) := fun i =>
      Classical.choice (h.part_critical i).1.colorable
    let col : V → Σ i : Hᶜ.ConnectedComponent, Fin (kf H i) := fun x =>
      ⟨Hᶜ.connectedComponentMk x, hf _ ⟨x, rfl⟩⟩
    have key : ∀ x y, H.Adj x y → ∀ i j (hi : Hᶜ.connectedComponentMk x = i)
        (hj : Hᶜ.connectedComponentMk y = j), i = j → HEq (hf i ⟨x, hi⟩) (hf j ⟨y, hj⟩) → False := by
      intro x y hxy i j hi hj hij
      subst hij
      intro he
      exact (hf i).valid (show (H.induce (part H i)).Adj ⟨x, hi⟩ ⟨y, hj⟩ from hxy) (eq_of_heq he)
    let c : H.Coloring (Σ i : Hᶜ.ConnectedComponent, Fin (kf H i)) :=
      SimpleGraph.Coloring.mk col (fun {x y} hxy he => by
        rw [Sigma.ext_iff] at he
        exact key x y hxy _ _ rfl rfl he.1 he.2)
    have hcol := c.colorable
    simp only [Fintype.card_sigma, Fintype.card_fin] at hcol
    by_contra hlt
    exact h.2.1 (hcol.mono (by omega))

end AlbertsonComb

#print axioms AlbertsonComb.IsCritical.card_part
#print axioms AlbertsonComb.IsCritical.sum_kf
