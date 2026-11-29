/-
# Assembly, part D: side choices, local witnesses, and `LocalSmoothing`
-/
import AlbertsonK.AsmC

open Set Schoenflies OMA.S_opg_crossing_numbers_and_coloring AlbertsonComb Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace AlbertsonK

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {r : ℕ} (W : WeakImm G r)
  [Fintype W.pathGraph.edgeSet] (D : OrdinaryPolygonalDrawing W.pathGraph)

/-- The neighbours of `w` on the route `E`. -/
def triW (w : V) (E : Sym2 V) : V × V :=
  if h : ∃ x y, [x, w, y] <:+: W.route E then (h.choose, h.choose_spec.choose) else (w, w)

lemma tri_spec {E : Sym2 V} (hE : E ∈ pairs W.br) {x w y : V} (h : [x, w, y] <:+: W.route E) :
    triW W w E = (x, y) := by
  have hex : ∃ x y, [x, w, y] <:+: W.route E := ⟨x, y, h⟩
  rw [triW, dif_pos hex]
  obtain ⟨e1, e2⟩ := triple_unique (W.nodup E hE) hex.choose_spec.choose_spec h
  exact Prod.ext e1 e2

def dIn (w : V) (i : ℕ) : Plane := dirS D s((triW W w (passAt W w i)).1, w) w
def dOut (w : V) (i : ℕ) : Plane := dirS D s(w, (triW W w (passAt W w i)).2) w

/-- Strand `c` is strictly between the two directions of pass `i` (first side). -/
def inS (w : V) (i : ℕ) (c : Sym2 V × Sym2 V) : Prop :=
  lo (dIn W D w i) (dOut W D w i) < ang (dirS D c.2 w) ∧ ang (dirS D c.2 w) < hi (dIn W D w i) (dOut W D w i)

/-- The side chosen for pass `i` at `w`: the one with fewer candidate strands. -/
def sdv (w : V) (i : ℕ) : Bool :=
  decide (((cand W w i).filter (inS W D w i)).card ≤ ((cand W w i).filter (fun c => ¬ inS W D w i c)).card)

def sideP (w : V) (i : ℕ) (c : Sym2 V × Sym2 V) : Prop :=
  if sdv W D w i then inS W D w i c else ¬ inS W D w i c

lemma side_card (w : V) (i : ℕ) :
    2 * ((cand W w i).filter (sideP W D w i)).card ≤ (cand W w i).card := by
  have hsum := Finset.card_filter_add_card_filter_not (s := cand W w i) (inS W D w i)
  cases hs : sdv W D w i
  · have : (cand W w i).filter (sideP W D w i) = (cand W w i).filter (fun c => ¬ inS W D w i c) := by
      apply Finset.filter_congr; intro c _; simp [sideP, hs]
    rw [this]
    have h := hs; simp only [sdv, decide_eq_false_iff_not, not_le] at h
    omega
  · have : (cand W w i).filter (sideP W D w i) = (cand W w i).filter (inS W D w i) := by
      apply Finset.filter_congr; intro c _; simp [sideP, hs]
    rw [this]
    have h := hs; simp only [sdv, decide_eq_true_eq] at h
    omega

/-- Bypass radii. -/
def ρv (R : ℝ) (i : ℕ) : ℝ := R / (i + 2)

lemma ρv_pos {R : ℝ} (hR : 0 < R) (i : ℕ) : 0 < ρv R i ∧ ρv R i < R := by
  unfold ρv
  have : (0 : ℝ) < i + 2 := by positivity
  refine ⟨div_pos hR this, (div_lt_iff₀ this).mpr ?_⟩
  have : (1 : ℝ) < i + 2 := by have := Nat.cast_nonneg (α := ℝ) i; linarith
  nlinarith

lemma ρv_le {R : ℝ} (hR : 0 < R) {i j : ℕ} (h : ρv R i ≤ ρv R j) : j ≤ i := by
  unfold ρv at h
  have hi : (0 : ℝ) < i + 2 := by positivity
  have hj : (0 : ℝ) < j + 2 := by positivity
  rw [div_le_div_iff₀ hi hj] at h
  have : (j : ℝ) ≤ i := by nlinarith
  exact_mod_cast this

lemma mem_edS {l : List V} {w : V} {h : Sym2 V} : h ∈ edS l w ↔ h ∈ ledges l ∧ w ∈ h := by
  simp [edS]

lemma triple_edges {E : Sym2 V} {x w y : V} (h : [x, w, y] <:+: W.route E) :
    s(x, w) ∈ ledges (W.route E) ∧ s(w, y) ∈ ledges (W.route E) :=
  ⟨infix_pair_ledges (infix_triple h).1, infix_pair_ledges (infix_triple h).2⟩

lemma triple_ne {E : Sym2 V} (hE : E ∈ pairs W.br) {x w y : V} (h : [x, w, y] <:+: W.route E) :
    s(x, w) ≠ s(w, y) := by
  have hn : [x, w, y].Nodup := (W.nodup E hE).sublist h.sublist
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  intro e
  rcases Sym2.eq_iff.mp e with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact hn.1.1 h1
  · exact hn.1.2 h1

/-- Local form of a route near `w`. -/
def Loc (R : ℝ) (E : Sym2 V) (z : Plane) (w : V) : Prop :=
  (E ∈ Pw W w ∧ ∃ x y, [x, w, y] <:+: W.route E ∧
    z ∈ byp (D.vertexPlacement w) (dirS D s(x, w) w) (dirS D s(w, y) w) (ρv R (idx W w E)) R
      (sdv W D w (idx W w E))) ∨
  (w ∈ E ∧ ∃ h ∈ edS (W.route E) w, ∃ t ∈ Ioc 0 R, z = D.vertexPlacement w + t • dirS D h w)

/-- A witness for a local crossing at `w`. -/
def WitOK (R : ℝ) (w : V) (i : ℕ) (c : Sym2 V × Sym2 V) (z : Plane) : Prop :=
  i < (Pw W w).card ∧ c ∈ cand W w i ∧ sideP W D w i c ∧
    z = D.vertexPlacement w + ρv R i • dirS D c.2 w

variable {R : ℝ} (hR : Rad D R)
include hR

/-- The drawn route of an edge of `K_r`. -/
def Tfull (e : (⊤ : SimpleGraph (Fin r)).edgeSet) : Set Plane :=
  Tset hR (fun w => ρv R (idx W w (pr W e.1))) (fun w => sdv W D w (idx W w (pr W e.1))) true
    (W.route (pr W e.1))

lemma dirS_unit {E : Sym2 V} (hE : E ∈ pairs W.br) {g : Sym2 V} (hg : g ∈ ledges (W.route E))
    {w : V} (hw : w ∈ g) : ‖dirS D g w‖ = 1 := by
  have hg' : g ∈ W.pathGraph.edgeFinset := SimpleGraph.mem_edgeFinset.mpr (mem_pathGraph W hE hg)
  rw [dirS, dif_pos hg']
  exact hR.norm_dir (g := ⟨g, hg'⟩) hw

lemma dirS_ne {E E' : Sym2 V} (hE : E ∈ pairs W.br) (hE' : E' ∈ pairs W.br) {g g' : Sym2 V}
    (hg : g ∈ ledges (W.route E)) (hg' : g' ∈ ledges (W.route E')) {w : V} (hw : w ∈ g)
    (hw' : w ∈ g') (hne : g ≠ g') : dirS D g w ≠ dirS D g' w := by
  have h1 : g ∈ W.pathGraph.edgeFinset := SimpleGraph.mem_edgeFinset.mpr (mem_pathGraph W hE hg)
  have h2 : g' ∈ W.pathGraph.edgeFinset := SimpleGraph.mem_edgeFinset.mpr (mem_pathGraph W hE' hg')
  rw [dirS, dif_pos h1, dirS, dif_pos h2]
  exact hR.dir_ne (g := ⟨g, h1⟩) (g' := ⟨g', h2⟩) hw hw' (fun h => hne (congrArg Subtype.val h))

/-- The circular part of pass `E₁` meets a strand of `E₂`. -/
lemma carc_wit {w : V} {E₁ E₂ : Sym2 V} (hE₁ : E₁ ∈ Pw W w) (hE₂ : E₂ ∈ pairs W.br) (hne : E₁ ≠ E₂)
    {x y : V} (hxy : [x, w, y] <:+: W.route E₁) {θ : ℝ}
    (hθ : θ ∈ Icc (bα (dirS D s(x, w) w) (dirS D s(w, y) w) (sdv W D w (idx W w E₁)))
      (bβ (dirS D s(x, w) w) (dirS D s(w, y) w) (sdv W D w (idx W w E₁))))
    {z : Plane} (hz : z = D.vertexPlacement w + ρv R (idx W w E₁) • uv θ)
    {h : Sym2 V} (hh : h ∈ edS (W.route E₂) w) {t : ℝ} (ht : 0 ≤ t)
    (hz' : z = D.vertexPlacement w + t • dirS D h w)
    (hc : w ∈ E₂ ∨ (E₂ ∈ Pw W w ∧ idx W w E₁ < idx W w E₂)) :
    WitOK W D R w (idx W w E₁) (E₂, h) z := by
  have hE₁p : E₁ ∈ pairs W.br := (Finset.mem_filter.mp hE₁).1
  obtain ⟨g1, g2⟩ := triple_edges W hxy
  have hw1 : w ∈ s(x, w) := Sym2.mem_mk_right _ _
  have hw2 : w ∈ s(w, y) := Sym2.mem_mk_left _ _
  obtain ⟨hh1, hhw⟩ := mem_edS.mp hh
  have u1 := dirS_unit W D hR hE₁p g1 hw1
  have u2 := dirS_unit W D hR hE₁p g2 hw2
  have uh := dirS_unit W D hR hE₂ hh1 hhw
  have d12 := dirS_ne W D hR hE₁p hE₁p g1 g2 hw1 hw2 (triple_ne W hE₁p hxy)
  have own : ∀ g ∈ ledges (W.route E₁), h ≠ g := fun g hg e =>
    hne (owner_unique W hE₁p hE₂ hg (e ▸ hh1))
  have dh1 := dirS_ne W D hR hE₂ hE₁p hh1 g1 hhw hw1 (own _ g1)
  have dh2 := dirS_ne W D hR hE₂ hE₁p hh1 g2 hhw hw2 (own _ g2)
  obtain ⟨htρ, hiff⟩ := side_of_carc u1 u2 uh d12 dh1 dh2 (ρv_pos hR.pos _).1 ht hθ (hz.symm.trans hz')
  have htri : triW W w (passAt W w (idx W w E₁)) = (x, y) := by
    rw [passAt_idx W hE₁]; exact tri_spec W hE₁p hxy
  refine ⟨idx_lt W hE₁, mem_cand W hE₂ hc hh, ?_, by rw [hz', htρ]⟩
  have hin : dIn W D w (idx W w E₁) = dirS D s(x, w) w := by simp only [dIn, htri]
  have hout : dOut W D w (idx W w E₁) = dirS D s(w, y) w := by simp only [dOut, htri]
  unfold sideP inS
  rw [hin, hout]
  cases hs : sdv W D w (idx W w E₁)
  · rw [hs] at hiff; simp only [if_false, Bool.false_eq_true]; exact fun h' => absurd (hiff.mpr h') (by simp)
  · rw [hs] at hiff; simp only [if_true]; exact hiff.mp rfl

lemma ray_ne_ray {w : V} {E E' : Sym2 V} (hE : E ∈ pairs W.br) (hE' : E' ∈ pairs W.br) (hne : E ≠ E')
    {g g' : Sym2 V} (hg : g ∈ ledges (W.route E)) (hg' : g' ∈ ledges (W.route E')) (hw : w ∈ g)
    (hw' : w ∈ g') {t t' : ℝ} (ht : 0 < t) (ht' : 0 ≤ t')
    (e : D.vertexPlacement w + t • dirS D g w = D.vertexPlacement w + t' • dirS D g' w) : False :=
  ray_ray (dirS_unit W D hR hE hg hw) (dirS_unit W D hR hE' hg' hw')
    (dirS_ne W D hR hE hE' hg hg' hw hw' (fun h => hne (owner_unique W hE hE' hg (h ▸ hg')))) ht ht' e

/-- Witness when the first route is a bypass at `w`. -/
lemma wit_left {w : V} {E₁ E₂ : Sym2 V} (hE₂ : E₂ ∈ pairs W.br) (hne : E₁ ≠ E₂) {z : Plane}
    (hE₁ : E₁ ∈ Pw W w) {x y : V} (hxy : [x, w, y] <:+: W.route E₁)
    (hz : z ∈ byp (D.vertexPlacement w) (dirS D s(x, w) w) (dirS D s(w, y) w) (ρv R (idx W w E₁)) R
      (sdv W D w (idx W w E₁)))
    (h2 : Loc W D R E₂ z w) :
    ∃ i c, WitOK W D R w i c z ∧ ((passAt W w i = E₁ ∧ c.1 = E₂) ∨ (passAt W w i = E₂ ∧ c.1 = E₁)) := by
  have hE₁p : E₁ ∈ pairs W.br := (Finset.mem_filter.mp hE₁).1
  obtain ⟨g1, g2⟩ := triple_edges W hxy
  have hρ := ρv_pos hR.pos (idx W w E₁)
  have pa1 := passAt_idx W hE₁
  -- the first route's point as a ray point or a circle point
  have hray1 : ∀ g ∈ ledges (W.route E₁), w ∈ g → ∀ t ∈ Icc (ρv R (idx W w E₁)) R,
      z = D.vertexPlacement w + t • dirS D g w → ∀ g' ∈ ledges (W.route E₂), w ∈ g' →
      ∀ t' : ℝ, 0 ≤ t' → z = D.vertexPlacement w + t' • dirS D g' w → False :=
    fun g hg hw t ht e g' hg' hw' t' ht' e' =>
      ray_ne_ray W D hR hE₁p hE₂ hne hg hg' hw hw' (hρ.1.trans_le ht.1) ht' (e.symm.trans e')
  rcases mem_byp hρ.2.le hz with ⟨t, ht, e⟩ | ⟨t, ht, e⟩ | ⟨θ, hθ, e⟩
  all_goals rcases h2 with ⟨hE₂w, x', y', hxy', hz2⟩ | ⟨hw2, h, hh, t2, ht2, e2⟩
  -- ray of E₁ against E₂
  · obtain ⟨g1', g2'⟩ := triple_edges W hxy'
    have hρ' := ρv_pos hR.pos (idx W w E₂)
    rcases mem_byp hρ'.2.le hz2 with ⟨t', ht', e'⟩ | ⟨t', ht', e'⟩ | ⟨θ', hθ', e'⟩
    · exact (hray1 _ g1 (Sym2.mem_mk_right _ _) t ht e _ g1' (Sym2.mem_mk_right _ _) t'
        (hρ'.1.le.trans ht'.1) e').elim
    · exact (hray1 _ g1 (Sym2.mem_mk_right _ _) t ht e _ g2' (Sym2.mem_mk_left _ _) t'
        (hρ'.1.le.trans ht'.1) e').elim
    · -- circle of E₂ meets ray of E₁
      have hlt : idx W w E₂ < idx W w E₁ := by
        have hn : ρv R (idx W w E₂) = t := by
          have := congrArg (fun p => ‖p - D.vertexPlacement w‖) (e'.symm.trans e)
          simp only [add_sub_cancel_left, norm_ray _ _ hρ'.1.le] at this
          rwa [norm_smul, dirS_unit W D hR hE₁p g1 (Sym2.mem_mk_right _ _), mul_one,
            Real.norm_of_nonneg (hρ.1.le.trans ht.1)] at this
        have h1 := ρv_le hR.pos (hn ▸ ht.1)
        rcases lt_or_eq_of_le h1 with h | h
        · exact h
        · exact absurd (idx_inj W hE₂w hE₁ h) (Ne.symm hne)
      refine ⟨_, _, carc_wit W D hR hE₂w hE₁p (Ne.symm hne) hxy' hθ' e' (mem_edS.mpr ⟨g1, Sym2.mem_mk_right _ _⟩)
        (hρ.1.le.trans ht.1) e (Or.inr ⟨hE₁, hlt⟩), Or.inr ⟨passAt_idx W hE₂w, rfl⟩⟩
  · exact (hray1 _ g1 (Sym2.mem_mk_right _ _) t ht e h (mem_edS.mp hh).1 (mem_edS.mp hh).2 t2
      ht2.1.le e2).elim
  · obtain ⟨g1', g2'⟩ := triple_edges W hxy'
    have hρ' := ρv_pos hR.pos (idx W w E₂)
    rcases mem_byp hρ'.2.le hz2 with ⟨t', ht', e'⟩ | ⟨t', ht', e'⟩ | ⟨θ', hθ', e'⟩
    · exact (hray1 _ g2 (Sym2.mem_mk_left _ _) t ht e _ g1' (Sym2.mem_mk_right _ _) t'
        (hρ'.1.le.trans ht'.1) e').elim
    · exact (hray1 _ g2 (Sym2.mem_mk_left _ _) t ht e _ g2' (Sym2.mem_mk_left _ _) t'
        (hρ'.1.le.trans ht'.1) e').elim
    · have hlt : idx W w E₂ < idx W w E₁ := by
        have hn : ρv R (idx W w E₂) = t := by
          have := congrArg (fun p => ‖p - D.vertexPlacement w‖) (e'.symm.trans e)
          simp only [add_sub_cancel_left, norm_ray _ _ hρ'.1.le] at this
          rwa [norm_smul, dirS_unit W D hR hE₁p g2 (Sym2.mem_mk_left _ _), mul_one,
            Real.norm_of_nonneg (hρ.1.le.trans ht.1)] at this
        have h1 := ρv_le hR.pos (hn ▸ ht.1)
        rcases lt_or_eq_of_le h1 with h | h
        · exact h
        · exact absurd (idx_inj W hE₂w hE₁ h) (Ne.symm hne)
      refine ⟨_, _, carc_wit W D hR hE₂w hE₁p (Ne.symm hne) hxy' hθ' e' (mem_edS.mpr ⟨g2, Sym2.mem_mk_left _ _⟩)
        (hρ.1.le.trans ht.1) e (Or.inr ⟨hE₁, hlt⟩), Or.inr ⟨passAt_idx W hE₂w, rfl⟩⟩
  · exact (hray1 _ g2 (Sym2.mem_mk_left _ _) t ht e h (mem_edS.mp hh).1 (mem_edS.mp hh).2 t2
      ht2.1.le e2).elim
  -- circle of E₁
  · obtain ⟨g1', g2'⟩ := triple_edges W hxy'
    have hρ' := ρv_pos hR.pos (idx W w E₂)
    have hn1 : ∀ t' : ℝ, 0 ≤ t' → ∀ d : Plane, ‖d‖ = 1 → z = D.vertexPlacement w + t' • d → t' = ρv R (idx W w E₁) := by
      intro t' ht' d hd e'
      have := congrArg (fun p => ‖p - D.vertexPlacement w‖) (e.symm.trans e')
      simp only [add_sub_cancel_left, norm_ray _ _ hρ.1.le] at this
      rw [norm_smul, hd, mul_one, Real.norm_of_nonneg ht'] at this
      exact this.symm
    rcases mem_byp hρ'.2.le hz2 with ⟨t', ht', e'⟩ | ⟨t', ht', e'⟩ | ⟨θ', hθ', e'⟩
    · have := hn1 t' (hρ'.1.le.trans ht'.1) _ (dirS_unit W D hR hE₂ g1' (Sym2.mem_mk_right _ _)) e'
      have hlt : idx W w E₁ < idx W w E₂ := by
        have h1 := ρv_le hR.pos (this ▸ ht'.1)
        rcases lt_or_eq_of_le h1 with h | h
        · exact h
        · exact absurd (idx_inj W hE₁ hE₂w h) hne
      exact ⟨_, _, carc_wit W D hR hE₁ hE₂ hne hxy hθ e (mem_edS.mpr ⟨g1', Sym2.mem_mk_right _ _⟩)
        (hρ'.1.le.trans ht'.1) e' (Or.inr ⟨hE₂w, hlt⟩), Or.inl ⟨pa1, rfl⟩⟩
    · have := hn1 t' (hρ'.1.le.trans ht'.1) _ (dirS_unit W D hR hE₂ g2' (Sym2.mem_mk_left _ _)) e'
      have hlt : idx W w E₁ < idx W w E₂ := by
        have h1 := ρv_le hR.pos (this ▸ ht'.1)
        rcases lt_or_eq_of_le h1 with h | h
        · exact h
        · exact absurd (idx_inj W hE₁ hE₂w h) hne
      exact ⟨_, _, carc_wit W D hR hE₁ hE₂ hne hxy hθ e (mem_edS.mpr ⟨g2', Sym2.mem_mk_left _ _⟩)
        (hρ'.1.le.trans ht'.1) e' (Or.inr ⟨hE₂w, hlt⟩), Or.inl ⟨pa1, rfl⟩⟩
    · exfalso
      have := congrArg (fun p => ‖p - D.vertexPlacement w‖) (e.symm.trans e')
      simp only [add_sub_cancel_left, norm_ray _ _ hρ.1.le, norm_ray _ _ hρ'.1.le] at this
      unfold ρv at this
      have h1 : (0 : ℝ) < idx W w E₁ + 2 := by positivity
      have h2 : (0 : ℝ) < idx W w E₂ + 2 := by positivity
      rw [div_eq_div_iff h1.ne' h2.ne'] at this
      have : (idx W w E₁ : ℝ) = idx W w E₂ := by
        have := hR.pos; nlinarith
      exact hne (idx_inj W hE₁ hE₂w (by exact_mod_cast this))
  · exact ⟨_, _, carc_wit W D hR hE₁ hE₂ hne hxy hθ e hh ht2.1.le e2 (Or.inl hw2), Or.inl ⟨pa1, rfl⟩⟩

/-- Witness for two routes near `w`. -/
lemma wit2 {w : V} {E₁ E₂ : Sym2 V} (hE₁ : E₁ ∈ pairs W.br) (hE₂ : E₂ ∈ pairs W.br) (hne : E₁ ≠ E₂)
    {z : Plane} (h1 : Loc W D R E₁ z w) (h2 : Loc W D R E₂ z w) :
    ∃ i c, WitOK W D R w i c z ∧ ((passAt W w i = E₁ ∧ c.1 = E₂) ∨ (passAt W w i = E₂ ∧ c.1 = E₁)) := by
  rcases h1 with ⟨hP, x, y, hxy, hz⟩ | ⟨hw1, h, hh, t, ht, e⟩
  · exact wit_left W D hR hE₂ hne hP hxy hz h2
  · rcases h2 with ⟨hP, x, y, hxy, hz⟩ | ⟨hw2, h', hh', t', ht', e'⟩
    · obtain ⟨i, c, hw, ho⟩ := wit_left W D hR hE₁ (Ne.symm hne) hP hxy hz (Or.inr ⟨hw1, h, hh, t, ht, e⟩)
      exact ⟨i, c, hw, ho.symm⟩
    · exact (ray_ne_ray W D hR hE₁ hE₂ hne (mem_edS.mp hh).1 (mem_edS.mp hh').1 (mem_edS.mp hh).2
        (mem_edS.mp hh').2 ht.1 ht'.1.le (e.symm.trans e')).elim

end AlbertsonK

#print axioms AlbertsonK.wit2
