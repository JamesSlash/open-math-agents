/-
# Drawing a route through vertex discs

For a route `l` (a simple path of the drawn graph `H`) and, for every vertex, a bypass radius
`ρ v ∈ (0, R)` and a side `sd v`, `Tset` is the union of the truncated edge arcs and of the
bypasses at the internal vertices. It contains an arc between the ends (`T_reach`); near a vertex
it is either a bypass (internal vertex) or an initial ray (end vertex) (`T_local`); far from all
vertices it lies on the edge arcs (`T_outer`).
-/
import AlbertsonK.Local
import AlbertsonK.Bypass

open Set Schoenflies OMA.S_opg_crossing_numbers_and_coloring

set_option linter.unusedSectionVars false

noncomputable section

namespace AlbertsonK

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [Fintype H.edgeSet]
  {D : OrdinaryPolygonalDrawing H} {R : ℝ}

/-- The edge `ab` as an element of the edge finset. -/
def eg (D : OrdinaryPolygonalDrawing H) {a b : V} (h : H.Adj a b) : H.edgeFinset :=
  ⟨s(a, b), SimpleGraph.mem_edgeFinset.mpr h⟩

/-- Direction of an edge (given as a pair) at a vertex. -/
def dirS (D : OrdinaryPolygonalDrawing H) (s : Sym2 V) (w : V) : Plane :=
  if h : s ∈ H.edgeFinset then dir D ⟨s, h⟩ w else 0

lemma dirS_eg {a b : V} (h : H.Adj a b) (w : V) : dirS D s(a, b) w = dir D (eg D h) w := by
  rw [dirS, dif_pos]; rfl

lemma norm_dirS (hR : Rad D R) {a b w : V} (h : H.Adj a b) (hw : w ∈ s(a, b)) :
    ‖dirS D s(a, b) w‖ = 1 := by
  rw [dirS_eg h]; exact hR.norm_dir hw

open Classical in
/-- Truncated arc of `ab`. -/
def mset (hR : Rad D R) (a b : V) (t0 t1 : Bool) : Set Plane :=
  if h : H.Adj a b then
    Classical.choose (hR.mpiece (g := eg D h) (Sym2.mem_mk_left a b) (Sym2.mem_mk_right a b) h.ne t0 t1)
  else ∅

lemma mset_spec (hR : Rad D R) {a b : V} (h : H.Adj a b) (t0 t1 : Bool) :
    mset hR a b t0 t1 ⊆ (D.edgeArc (eg D h)).carrier ∧
      IsArcBetween (mset hR a b t0 t1) (D.vertexPlacement a + (if t0 then R else 0) • dirS D s(a, b) a)
        (D.vertexPlacement b + (if t1 then R else 0) • dirS D s(a, b) b) ∧
      (t0 = true → ∀ z ∈ mset hR a b t0 t1, dist z (D.vertexPlacement a) ≤ R →
        z = D.vertexPlacement a + R • dirS D s(a, b) a) ∧
      (t1 = true → ∀ z ∈ mset hR a b t0 t1, dist z (D.vertexPlacement b) ≤ R →
        z = D.vertexPlacement b + R • dirS D s(a, b) b) := by
  have := Classical.choose_spec
    (hR.mpiece (g := eg D h) (Sym2.mem_mk_left a b) (Sym2.mem_mk_right a b) h.ne t0 t1)
  rw [mset, dif_pos h, dirS_eg h, dirS_eg h]
  exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2⟩

/-- Last vertex of `b :: rest`. -/
def lastP' (b : V) (rest : List V) : V := (b :: rest).getLast (List.cons_ne_nil b rest)

@[simp] lemma lastP'_nil (b : V) : lastP' b [] = b := rfl
@[simp] lemma lastP'_cons (b c : V) (rest : List V) : lastP' b (c :: rest) = lastP' c rest :=
  List.getLast_cons (List.cons_ne_nil c rest)

variable (hR : Rad D R) (ρ : V → ℝ) (sd : V → Bool)

/-- The drawn route. -/
def Tset : Bool → List V → Set Plane
  | first, a :: b :: c :: rest =>
      mset hR a b (!first) true ∪
        byp (D.vertexPlacement b) (dirS D s(a, b) b) (dirS D s(b, c) b) (ρ b) R (sd b) ∪
        Tset false (b :: c :: rest)
  | first, [a, b] => mset hR a b (!first) false
  | _, _ => ∅

variable {hR ρ sd}

lemma byp_ball {w d₁ d₂ z : Plane} {ρ' : ℝ} {s : Bool} (h1 : ‖d₁‖ = 1) (h2 : ‖d₂‖ = 1)
    (hρ : 0 < ρ') (hρR : ρ' < R) (hz : z ∈ byp w d₁ d₂ ρ' R s) :
    ρ' ≤ dist z w ∧ dist z w ≤ R := by
  rcases mem_byp hρR.le hz with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨θ, -, rfl⟩
  · rw [dist_ray _ _ h1 (hρ.le.trans ht.1)]; exact ht
  · rw [dist_ray _ _ h2 (hρ.le.trans ht.1)]; exact ht
  · rw [dist_eq_norm, add_sub_cancel_left, norm_ray _ _ hρ.le]; exact ⟨le_rfl, hρR.le⟩

/-- The drawn route contains an arc between its ends. -/
theorem T_reach (hρ : ∀ v, 0 < ρ v ∧ ρ v < R) :
    ∀ (rest : List V) (first : Bool) (a b : V), (a :: b :: rest).IsChain H.Adj →
      (a :: b :: rest).Nodup →
      Reach (Tset hR ρ sd first (a :: b :: rest))
        (D.vertexPlacement a + (if !first then R else 0) • dirS D s(a, b) a)
        (D.vertexPlacement (lastP' b rest)) := by
  intro rest
  induction rest with
  | nil =>
    intro first a b hc _
    have hab : H.Adj a b := List.isChain_cons_cons.mp hc |>.1
    obtain ⟨-, harc, -⟩ := mset_spec hR hab (!first) false
    simp only [Tset]
    refine Or.inr ⟨_, subset_rfl, ?_⟩
    simpa using harc
  | cons c rest ih =>
    intro first a b hc hn
    have hab : H.Adj a b := (List.isChain_cons_cons.mp hc).1
    have hbc : H.Adj b c := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hc).2).1
    have hac : a ≠ c := by
      intro e; subst e; simp at hn
    obtain ⟨-, harc, -⟩ := mset_spec hR hab (!first) true
    have r1 : Reach (mset hR a b (!first) true)
        (D.vertexPlacement a + (if !first then R else 0) • dirS D s(a, b) a)
        (D.vertexPlacement b + R • dirS D s(a, b) b) := Or.inr ⟨_, subset_rfl, by simpa using harc⟩
    have hne : dirS D s(a, b) b ≠ dirS D s(b, c) b := by
      rw [dirS_eg hab, dirS_eg hbc]
      refine hR.dir_ne (Sym2.mem_mk_right a b) (Sym2.mem_mk_left b c) fun e => hac ?_
      have := congrArg Subtype.val e
      simp only [eg, Sym2.eq_iff] at this
      rcases this with ⟨h1, h2⟩ | ⟨h1, -⟩
      · exact (hab.ne h1).elim
      · exact h1
    have r2 := byp_reach (D.vertexPlacement b) (norm_dirS hR hab (Sym2.mem_mk_right a b))
      (norm_dirS hR hbc (Sym2.mem_mk_left b c)) hne (hρ b).1 (hρ b).2 (sd b)
    have r3 := ih false b c (List.isChain_cons_cons.mp hc).2 (List.nodup_cons.mp hn).2
    simp only [Bool.not_false, if_true] at r3
    simp only [Tset]
    have := (r1.trans r2).trans r3
    simpa using this

lemma mset_inc {a b w : V} (hab : H.Adj a b) {t0 t1 : Bool} {z : Plane}
    (hz : z ∈ mset hR a b t0 t1) (hd : dist z (D.vertexPlacement w) ≤ R) : w = a ∨ w = b := by
  by_contra hw; push Not at hw
  have hz' := (mset_spec hR hab t0 t1).1 hz
  have := hR.nonincident (g := eg D hab) (w := w) (by
    simp only [eg, Sym2.mem_iff]; push Not; exact hw) hz'
  linarith [hR.pos]

lemma mset_ray {a b w : V} (hab : H.Adj a b) (hw : w ∈ s(a, b)) {t0 t1 : Bool} {z : Plane}
    (hz : z ∈ mset hR a b t0 t1) (hd : dist z (D.vertexPlacement w) ≤ R) :
    ∃ t ∈ Icc 0 R, z = D.vertexPlacement w + t • dirS D s(a, b) w := by
  have hz' := (mset_spec hR hab t0 t1).1 hz
  obtain ⟨-, e⟩ := hR.near hw hz' (by linarith [hR.pos])
  exact ⟨_, ⟨dist_nonneg, hd⟩, by rw [dirS_eg hab]; exact e⟩

/-- Near a vertex, a drawn route is a bypass or an end ray. -/
theorem T_local (hρ : ∀ v, 0 < ρ v ∧ ρ v < R) :
    ∀ (rest : List V) (first : Bool) (a b : V), (a :: b :: rest).IsChain H.Adj →
      (a :: b :: rest).Nodup → ∀ z ∈ Tset hR ρ sd first (a :: b :: rest), ∀ w,
      dist z (D.vertexPlacement w) ≤ R →
      (∃ x y, [x, w, y] <:+: (a :: b :: rest) ∧
        z ∈ byp (D.vertexPlacement w) (dirS D s(x, w) w) (dirS D s(w, y) w) (ρ w) R (sd w)) ∨
      (w = a ∧ ((first = true ∧ ∃ t ∈ Icc 0 R, z = D.vertexPlacement a + t • dirS D s(a, b) a) ∨
        (first = false ∧ z = D.vertexPlacement a + R • dirS D s(a, b) a))) ∨
      (w = lastP' b rest ∧ ∃ x, [x, w] <:+: (a :: b :: rest) ∧
        ∃ t ∈ Icc 0 R, z = D.vertexPlacement w + t • dirS D s(x, w) w) := by
  have head : ∀ (first t1 : Bool) (a b : V) (hab : H.Adj a b) (z : Plane),
      z ∈ mset hR a b (!first) t1 → dist z (D.vertexPlacement a) ≤ R →
      ((first = true ∧ ∃ t ∈ Icc 0 R, z = D.vertexPlacement a + t • dirS D s(a, b) a) ∨
        (first = false ∧ z = D.vertexPlacement a + R • dirS D s(a, b) a)) := by
    intro first t1 a b hab z hz hd
    cases first
    · exact Or.inr ⟨rfl, (mset_spec hR hab true t1).2.2.1 rfl z hz hd⟩
    · exact Or.inl ⟨rfl, mset_ray hab (Sym2.mem_mk_left a b) hz hd⟩
  intro rest
  induction rest with
  | nil =>
    intro first a b hc _ z hz w hd
    have hab : H.Adj a b := (List.isChain_cons_cons.mp hc).1
    simp only [Tset] at hz
    rcases mset_inc hab hz hd with rfl | rfl
    · exact Or.inr (Or.inl ⟨rfl, head first false w b hab z hz hd⟩)
    · refine Or.inr (Or.inr ⟨rfl, a, List.infix_refl _, mset_ray hab (Sym2.mem_mk_right a w) hz hd⟩)
  | cons c rest ih =>
    intro first a b hc hn z hz w hd
    have hab : H.Adj a b := (List.isChain_cons_cons.mp hc).1
    have hbc : H.Adj b c := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hc).2).1
    have hinf : [a, b, c] <:+: a :: b :: c :: rest := ⟨[], rest, by simp⟩
    have h1 := norm_dirS hR hab (Sym2.mem_mk_right a b)
    have h2 := norm_dirS hR hbc (Sym2.mem_mk_left b c)
    simp only [Tset] at hz
    rcases hz with (hz | hz) | hz
    · rcases mset_inc hab hz hd with rfl | rfl
      · exact Or.inr (Or.inl ⟨rfl, head first true w b hab z hz hd⟩)
      · have e := (mset_spec hR hab (!first) true).2.2.2 rfl z hz hd
        refine Or.inl ⟨a, c, hinf, ?_⟩
        rw [e]; exact Or.inl (Or.inl (right_mem_segment ℝ _ _))
    · have hb := byp_ball h1 h2 (hρ b).1 (hρ b).2 hz
      have hwb : w = b := by
        by_contra hwb
        have := hR.vert hwb
        have := dist_triangle_left (D.vertexPlacement w) (D.vertexPlacement b) z
        linarith
      subst hwb
      exact Or.inl ⟨a, c, hinf, hz⟩
    · rcases ih false b c (List.isChain_cons_cons.mp hc).2 (List.nodup_cons.mp hn).2 z hz w hd with
        ⟨x, y, hxy, hz'⟩ | ⟨rfl, (⟨h, -⟩ | ⟨-, e⟩)⟩ | ⟨hw, x, hx, hz'⟩
      · exact Or.inl ⟨x, y, hxy.trans (List.infix_cons (List.infix_refl _)), hz'⟩
      · exact absurd h (by simp)
      · refine Or.inl ⟨a, c, hinf, ?_⟩
        rw [e]; exact Or.inr (right_mem_segment ℝ _ _)
      · exact Or.inr (Or.inr ⟨by simpa using hw, x, hx.trans (List.infix_cons (List.infix_refl _)), hz'⟩)

/-- Far from all vertices, a drawn route lies on its edge arcs. -/
theorem T_outer (hρ : ∀ v, 0 < ρ v ∧ ρ v < R) :
    ∀ (rest : List V) (first : Bool) (a b : V), (a :: b :: rest).IsChain H.Adj →
      ∀ z ∈ Tset hR ρ sd first (a :: b :: rest), (∀ w, R < dist z (D.vertexPlacement w)) →
      ∃ x y, ∃ h : H.Adj x y, [x, y] <:+: (a :: b :: rest) ∧ z ∈ (D.edgeArc (eg D h)).carrier := by
  intro rest
  induction rest with
  | nil =>
    intro first a b hc z hz _
    have hab : H.Adj a b := (List.isChain_cons_cons.mp hc).1
    simp only [Tset] at hz
    exact ⟨a, b, hab, List.infix_refl _, (mset_spec hR hab _ _).1 hz⟩
  | cons c rest ih =>
    intro first a b hc z hz hfar
    have hab : H.Adj a b := (List.isChain_cons_cons.mp hc).1
    have hbc : H.Adj b c := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hc).2).1
    simp only [Tset] at hz
    rcases hz with (hz | hz) | hz
    · exact ⟨a, b, hab, ⟨[], c :: rest, by simp⟩, (mset_spec hR hab _ _).1 hz⟩
    · have := byp_ball (norm_dirS hR hab (Sym2.mem_mk_right a b))
        (norm_dirS hR hbc (Sym2.mem_mk_left b c)) (hρ b).1 (hρ b).2 hz
      linarith [hfar b]
    · obtain ⟨x, y, h, hxy, hz'⟩ := ih false b c (List.isChain_cons_cons.mp hc).2 z hz hfar
      exact ⟨x, y, h, hxy.trans (List.infix_cons (List.infix_refl _)), hz'⟩

/-- The only vertex points on a drawn route are its ends. -/
theorem T_vert (hρ : ∀ v, 0 < ρ v ∧ ρ v < R) (rest : List V) (a b : V)
    (hc : (a :: b :: rest).IsChain H.Adj) (hn : (a :: b :: rest).Nodup) (v : V)
    (hv : D.vertexPlacement v ∈ Tset hR ρ sd true (a :: b :: rest)) : v = a ∨ v = lastP' b rest := by
  rcases T_local hρ rest true a b hc hn _ hv v (by rw [dist_self]; exact hR.pos.le) with
    ⟨x, y, hxy, hz⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · have hx : H.Adj x v := by
      have := hc.infix hxy; exact (List.isChain_cons_cons.mp this).1
    have hy : H.Adj v y := by
      have := hc.infix hxy; exact (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp this).2).1
    have := byp_ball (norm_dirS hR hx (Sym2.mem_mk_right x v)) (norm_dirS hR hy (Sym2.mem_mk_left v y))
      (hρ v).1 (hρ v).2 hz
    rw [dist_self] at this; linarith [(hρ v).1]
  · exact Or.inl h
  · exact Or.inr h

end AlbertsonK

#print axioms AlbertsonK.T_reach
#print axioms AlbertsonK.T_local
#print axioms AlbertsonK.T_vert
