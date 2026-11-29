/-
# Gallai's theorem, part 1: colourings, singleton classes, gluing

Following M. Stehlík, "Critical graphs with connected complements", JCTB 89 (2003), in the
presentation of M. Stiebitz, P. Storch, B. Toft, "Decomposable and indecomposable critical
hypergraphs", J. Comb. 7 (2016), §6 (Propositions 6.1–6.3).
Throughout, `G` is a finite graph that is not `(k-1)`-colourable and colourings use `Fin k`.
-/
import AlbertsonComb.Decomp

open Finset

set_option linter.unusedSectionVars false

namespace AlbertsonComb

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}

/-- `x` forms a singleton colour class of `f`. -/
def Iso1 (f : V → Fin k) (x : V) : Prop := ∀ y, f y = f x → y = x

open Classical in
/-- The set `I(f)` of vertices forming singleton colour classes. -/
noncomputable def isoSet (f : V → Fin k) : Finset V := univ.filter (Iso1 f)

open Classical in
lemma mem_isoSet {f : V → Fin k} {x : V} : x ∈ isoSet f ↔ Iso1 f x := by simp [isoSet]

/-- `X` is a union of colour classes of `f`. -/
def Closed (f : V → Fin k) (X : Finset V) : Prop := ∀ x y, f x = f y → (x ∈ X ↔ y ∈ X)

lemma colorable_of_image {α : Type*} [Fintype α] [DecidableEq α] (f : G.Coloring α) :
    G.Colorable (univ.image f).card := by
  have := (SimpleGraph.Coloring.mk (G := G) (fun x => (⟨f x, by simp⟩ : (univ.image f)))
    (fun h hxy => f.valid h (congrArg Subtype.val hxy))).colorable
  simpa only [Fintype.card_coe] using this

variable (hnc : ¬ G.Colorable (k - 1))
include hnc

lemma image_eq_univ (f : G.Coloring (Fin k)) : univ.image f = univ := by
  by_contra hne
  have hlt : (univ.image f).card < k := by
    have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hne⟩)
    simpa using this
  exact hnc ((colorable_of_image f).mono (by omega))

lemma closed_card (f : G.Coloring (Fin k)) {X : Finset V} (hX : Closed f X) :
    (X.image f).card + (Xᶜ.image f).card = k := by
  have hdisj : Disjoint (X.image f) (Xᶜ.image f) := by
    rw [Finset.disjoint_left]
    intro c h1 h2
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp h2
    exact (Finset.mem_compl.mp hy) ((hX y x hxy).mpr hx)
  rw [← Finset.card_union_of_disjoint hdisj, ← Finset.image_union, Finset.union_compl,
    image_eq_univ hnc f]
  simp

/-- Two singleton classes of a `k`-colouring are adjacent (Stiebitz–Storch–Toft, Prop. 6.1). -/
lemma iso_adj (f : G.Coloring (Fin k)) {x y : V} (hx : Iso1 f x) (hy : Iso1 f y) (hxy : x ≠ y) :
    G.Adj x y := by
  by_contra hadj
  let g : G.Coloring (Fin k) := SimpleGraph.Coloring.mk
    (fun z => if z = y then f x else f z) (by
      intro z w hzw
      by_cases hz : z = y <;> by_cases hw : w = y
      · subst hz; subst hw; exact absurd hzw G.irrefl
      · subst hz; simp only [if_neg hw]
        intro h; exact hadj (hx w h.symm ▸ hzw.symm)
      · subst hw; simp only [if_neg hz]
        intro h; exact hadj (hx z h ▸ hzw)
      · simp only [if_neg hz, if_neg hw]; exact f.valid hzw)
  have hsub : univ.image g ⊆ univ.erase (f y) := by
    intro c hc
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hc
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    change (if z = y then f x else f z) ≠ f y
    split_ifs with hz
    · intro h; exact hxy (hy x h)
    · intro h; exact hz (hy z h)
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ _)] at this
  exact hnc ((colorable_of_image g).mono (by simpa using this))

omit hnc in
/-- The glued colouring: `fa` on `X`, `fb` off `X`, with disjoint palettes. -/
noncomputable def glueFun (fa fb : V → Fin k) (X : Finset V) (x : V) :
    (X.image fa) ⊕ (Xᶜ.image fb) :=
  if h : x ∈ X then .inl ⟨fa x, Finset.mem_image_of_mem _ h⟩
  else .inr ⟨fb x, Finset.mem_image_of_mem _ (Finset.mem_compl.mpr h)⟩

omit hnc in
lemma glueFun_eq_iff (fa fb : V → Fin k) (X : Finset V) (x y : V) :
    glueFun fa fb X x = glueFun fa fb X y ↔
      (x ∈ X ∧ y ∈ X ∧ fa x = fa y) ∨ (x ∉ X ∧ y ∉ X ∧ fb x = fb y) := by
  unfold glueFun
  by_cases hx : x ∈ X <;> by_cases hy : y ∈ X <;> simp [hx, hy]

omit hnc in
/-- `glueFun` is a proper colouring. -/
noncomputable def glueCol (fa fb : G.Coloring (Fin k)) (X : Finset V) :
    G.Coloring ((X.image fa) ⊕ (Xᶜ.image fb)) :=
  SimpleGraph.Coloring.mk (glueFun fa fb X) (by
    intro x y hxy heq
    rcases (glueFun_eq_iff fa fb X x y).mp heq with ⟨-, -, h⟩ | ⟨-, -, h⟩
    · exact fa.valid hxy h
    · exact fb.valid hxy h)

/-- Gluing never uses fewer than `k` colours. -/
lemma glue_card_ge (fa fb : G.Coloring (Fin k)) (X : Finset V) :
    k ≤ (X.image fa).card + (Xᶜ.image fb).card := by
  by_contra hlt
  have := (glueCol fa fb X).colorable
  simp only [Fintype.card_sum, Fintype.card_coe] at this
  exact hnc (this.mono (by omega))

omit hnc in
/-- If the palettes fit into `k` colours, gluing gives a `k`-colouring with the expected
colour-equality pattern. -/
lemma glue_exists (fa fb : G.Coloring (Fin k)) (X : Finset V)
    (hle : (X.image fa).card + (Xᶜ.image fb).card ≤ k) :
    ∃ ψ : G.Coloring (Fin k), ∀ x y, ψ x = ψ y ↔
      (x ∈ X ∧ y ∈ X ∧ fa x = fa y) ∨ (x ∉ X ∧ y ∉ X ∧ fb x = fb y) := by
  obtain ⟨e⟩ : Nonempty ((X.image fa) ⊕ (Xᶜ.image fb) ↪ Fin k) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin] using hle)
  refine ⟨SimpleGraph.recolorOfEmbedding G e (glueCol fa fb X), fun x y => ?_⟩
  rw [← glueFun_eq_iff]
  exact e.injective.eq_iff

/-- **Splicing along a common closed set** (Stiebitz–Storch–Toft, Prop. 6.3(a)). -/
lemma glue_closed (f1 f2 : G.Coloring (Fin k)) {X : Finset V} (h1 : Closed f1 X)
    (h2 : Closed f2 X) :
    ∃ ψ : G.Coloring (Fin k), ∀ x y, ψ x = ψ y ↔
      (x ∈ X ∧ y ∈ X ∧ f2 x = f2 y) ∨ (x ∉ X ∧ y ∉ X ∧ f1 x = f1 y) := by
  apply glue_exists
  have a := glue_card_ge hnc f1 f2 X
  have b := closed_card hnc f1 h1
  have c := closed_card hnc f2 h2
  have d := glue_card_ge hnc f2 f1 X
  omega

omit hnc in
/-- Singleton classes of a glued colouring along a common closed set. -/
lemma iso_glue {f1 f2 ψ : V → Fin k} {X : Finset V} (h1 : Closed f1 X) (h2 : Closed f2 X)
    (hψ : ∀ x y, ψ x = ψ y ↔ (x ∈ X ∧ y ∈ X ∧ f2 x = f2 y) ∨ (x ∉ X ∧ y ∉ X ∧ f1 x = f1 y))
    (x : V) : Iso1 ψ x ↔ (x ∈ X ∧ Iso1 f2 x) ∨ (x ∉ X ∧ Iso1 f1 x) := by
  by_cases hx : x ∈ X
  · simp only [hx, true_and, not_true_eq_false, false_and, or_false]
    constructor
    · intro h y hy; exact h y ((hψ y x).mpr (Or.inl ⟨(h2 y x hy).mpr hx, hx, hy⟩))
    · intro h y hy
      rcases (hψ y x).mp hy with ⟨-, -, h'⟩ | ⟨-, h', -⟩
      · exact h y h'
      · exact absurd hx h'
  · simp only [hx, false_and, not_false_eq_true, true_and, false_or]
    constructor
    · intro h y hy
      refine h y ((hψ y x).mpr (Or.inr ⟨fun hy' => hx ((h1 y x hy).mp hy'), hx, hy⟩))
    · intro h y hy
      rcases (hψ y x).mp hy with ⟨-, h', -⟩ | ⟨-, -, h'⟩
      · exact absurd h' hx
      · exact h y h'

end AlbertsonComb
