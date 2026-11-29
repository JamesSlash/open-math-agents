import Albertson.CornerCut2

/-!
# Corner cutting, part C: the subdivided graph and its geometric drawing

The cut points become new vertices: `G'` is the subdivision of `G` whose paths follow the
cut pieces, drawn with straight segments (`geo`), and `subdiv` is the subdivision structure
used by the smoothing step.
-/

set_option linter.unusedSectionVars false

open Set Filter Topology Metric OMA.S_opg_crossing_numbers_and_coloring Schoenflies

noncomputable section

namespace OMA.AlbertsonFoundations

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet] {D : Drawing G}

namespace PF

variable (F : PolyFamily D) (ρ : ℝ)

/-- Vertices of the subdivision: old vertices and cut points. -/
abbrev V' (F : PolyFamily D) := V ⊕ (Σ e : G.edgeFinset, Fin (2 * n F e - 2))

/-- The `i`-th vertex along the subdivided edge `e`. -/
def vtx (e : G.edgeFinset) (i : ℕ) : V' F :=
  if h : 0 < i ∧ i < 2 * n F e - 1 then Sum.inr ⟨e, ⟨i - 1, by omega⟩⟩
  else if i = 0 then Sum.inl (eu e) else Sum.inl (ev e)

/-- Placement of the vertices of the subdivision. -/
def P : V' F → P2
  | Sum.inl v => vpt D v
  | Sum.inr ⟨e, m⟩ => pos F ρ e (m.1 + 1)

/-- The subdivided graph. -/
def G' : SimpleGraph (V' F) :=
  SimpleGraph.fromRel fun x y => ∃ e i, i + 1 < 2 * n F e ∧ x = vtx F e i ∧ y = vtx F e (i + 1)

noncomputable instance : Fintype (G' F).edgeSet := Fintype.ofFinite _

variable {F ρ}

lemma vtx_cases (e : G.edgeFinset) {i : ℕ} (hi : i ≤ 2 * n F e - 1) :
    (0 < i ∧ i < 2 * n F e - 1 ∧ ∃ m : Fin (2 * n F e - 2), m.1 + 1 = i ∧ vtx F e i = Sum.inr ⟨e, m⟩) ∨
      (i = 0 ∧ vtx F e i = Sum.inl (eu e)) ∨ (i = 2 * n F e - 1 ∧ vtx F e i = Sum.inl (ev e)) := by
  have h1 := one_le_n (F := F) e
  unfold vtx
  by_cases h : 0 < i ∧ i < 2 * n F e - 1
  · rw [dif_pos h]; exact Or.inl ⟨h.1, h.2, ⟨i - 1, by omega⟩, by simp; omega, rfl⟩
  · rw [dif_neg h]
    by_cases h0 : i = 0
    · rw [if_pos h0]; exact Or.inr (Or.inl ⟨h0, rfl⟩)
    · rw [if_neg h0]; exact Or.inr (Or.inr ⟨by omega, rfl⟩)

lemma eu_ne_ev (e : G.edgeFinset) : eu e ≠ ev e := (e_adj e).ne

lemma vtx_inj {e : G.edgeFinset} {i j : ℕ} (hi : i ≤ 2 * n F e - 1) (hj : j ≤ 2 * n F e - 1)
    (h : vtx F e i = vtx F e j) : i = j := by
  have h1 := one_le_n (F := F) e
  rcases vtx_cases e hi with ⟨a1, a2, m, hm, hv⟩ | ⟨a1, hv⟩ | ⟨a1, hv⟩ <;>
    rcases vtx_cases e hj with ⟨b1, b2, m', hm', hv'⟩ | ⟨b1, hv'⟩ | ⟨b1, hv'⟩ <;>
    rw [hv, hv'] at h <;> simp at h
  all_goals first
    | omega
    | (subst h; omega)
    | exact absurd h (eu_ne_ev e)
    | exact absurd h.symm (eu_ne_ev e)
    | (have := congrArg Fin.val (eq_of_heq h); omega)

lemma pt_zero (e : G.edgeFinset) (k : ℕ) : pt F e k 0 = vx F e k := AffineMap.lineMap_apply_zero _ _
lemma pt_one (e : G.edgeFinset) (k : ℕ) : pt F e k 1 = vx F e (k + 1) := AffineMap.lineMap_apply_one _ _

lemma pos_zero (e : G.edgeFinset) : pos F ρ e 0 = vpt D (eu e) := by
  have := pos_even (F := F) (ρ := ρ) e 0
  rw [Nat.mul_zero] at this
  rw [this, show ca F ρ e 0 = 0 from if_pos rfl, pt_zero, vx_zero]

lemma pos_last (e : G.edgeFinset) : pos F ρ e (2 * n F e - 1) = vpt D (ev e) := by
  have h1 := one_le_n (F := F) e
  have := pos_odd (F := F) (ρ := ρ) e (n F e - 1)
  rw [show 2 * (n F e - 1) + 1 = 2 * n F e - 1 by omega] at this
  rw [this, show cb F ρ e (n F e - 1) = 1 from if_pos (by omega), pt_one,
    show n F e - 1 + 1 = n F e by omega, vx_n]

lemma P_vtx (e : G.edgeFinset) {i : ℕ} (hi : i ≤ 2 * n F e - 1) : P F ρ (vtx F e i) = pos F ρ e i := by
  rcases vtx_cases e hi with ⟨-, -, m, hm, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩ <;> rw [hv]
  · simp only [P, hm]
  · exact (pos_zero e).symm
  · exact (pos_last e).symm

lemma pt_inj {e : G.edgeFinset} {k : ℕ} (hk : k < n F e) {c c' : ℝ}
    (h : pt F e k c = pt F e k c') : c = c' :=
  AffineMap.lineMap_injective ℝ (vx_ne_succ hk) h

section Good

variable (hρ : Good F ρ)
include hρ

lemma pos_S (e : G.edgeFinset) {i : ℕ} (hi : i ≤ 2 * n F e - 1) :
    i / 2 < n F e ∧ ∃ c ∈ Icc (ca F ρ e (i / 2)) (cb F ρ e (i / 2)), pos F ρ e i = pt F e (i / 2) c := by
  have h1 := one_le_n (F := F) e
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
  · have hk : k < n F e := by omega
    have ha := ca_mem hρ hk
    have hb := cb_mem hρ hk
    refine ⟨by omega, ca F ρ e k, ?_, ?_⟩ <;> simp only [show 2 * k / 2 = k by omega]
    · exact ⟨le_rfl, by linarith⟩
    · exact pos_even e k
  · have hk : k < n F e := by omega
    have ha := ca_mem hρ hk
    have hb := cb_mem hρ hk
    refine ⟨by omega, cb F ρ e k, ?_, ?_⟩ <;> simp only [show (2 * k + 1) / 2 = k by omega]
    · exact ⟨by linarith, le_rfl⟩
    · exact pos_odd e k

lemma cut_not_W (e : G.edgeFinset) {i : ℕ} (h0 : 0 < i) (hi : i < 2 * n F e - 1) {y : P2}
    (hy : y ∈ W F) : pos F ρ e i ≠ y := by
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
  · exact cut_ne_W_even hρ (by omega) (by omega) hy
  · exact cut_ne_W_odd hρ (by omega) hy

lemma pos_mem_sg (e : G.edgeFinset) {i : ℕ} (hi : i ≤ 2 * n F e - 1) :
    pos F ρ e i ∈ sg F e (i / 2) := by
  obtain ⟨hk, c, hc, h⟩ := pos_S hρ e hi
  have ha := ca_mem hρ hk
  have hb := cb_mem hρ hk
  rw [h]; exact pt_mem_sg e _ ⟨by linarith [hc.1], by linarith [hc.2]⟩

lemma pos_ne_succ (e : G.edgeFinset) {i : ℕ} (hi : i + 1 < 2 * n F e) :
    pos F ρ e i ≠ pos F ρ e (i + 1) := by
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
  · rw [pos_even, pos_odd]
    intro h
    have hk : k < n F e := by omega
    have := pt_inj hk h
    linarith [(ca_mem hρ hk).2, (cb_mem hρ hk).1]
  · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring]
    exact chord_ne hρ (by omega)

lemma P_inj : Function.Injective (P F ρ) := by
  rintro (v | ⟨e, m⟩) (w | ⟨f, m'⟩) h
  · exact congrArg Sum.inl (vpt_injective D h)
  · exact absurd h.symm (cut_not_W hρ f (by omega) (by have := m'.2; omega) (vpt_mem_W v))
  · exact absurd h (cut_not_W hρ e (by omega) (by have := m.2; omega) (vpt_mem_W w))
  · simp only [P] at h
    have hm := m.2
    have hm' := m'.2
    have s1 := pos_mem_sg hρ e (i := m.1 + 1) (by omega)
    have s2 := pos_mem_sg hρ f (i := m'.1 + 1) (by omega)
    have hk1 := (pos_S hρ e (i := m.1 + 1) (by omega)).1
    have hk2 := (pos_S hρ f (i := m'.1 + 1) (by omega)).1
    by_cases hq : (e, (m.1 + 1) / 2) = (f, (m'.1 + 1) / 2)
    · simp only [Prod.mk.injEq] at hq
      obtain ⟨rfl, hq⟩ := hq
      by_cases hmm : m = m'
      · rw [hmm]
      exfalso
      have hne : m.1 ≠ m'.1 := fun h => hmm (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have : m'.1 + 1 = m.1 + 1 + 1 := by omega
        exact pos_ne_succ hρ e (i := m.1 + 1) (by omega) (h.trans (by rw [this]))
      · have : m.1 + 1 = m'.1 + 1 + 1 := by omega
        exact pos_ne_succ hρ e (i := m'.1 + 1) (by omega) (h.symm.trans (by rw [this]))
    · exfalso
      have := (seg_inter_mem hk1 hk2 hq s1 (h ▸ s2)).1
      exact cut_not_W hρ e (by omega) (by omega) (mem_W this) rfl

lemma P_not_ri (w : V' F) {e : G.edgeFinset} {i : ℕ} (hi : i + 1 < 2 * n F e) :
    P F ρ w ∉ ri F ρ e i := by
  intro hw
  rcases piece_cases hρ hi with ⟨k, rfl, hk⟩ | ⟨k, rfl, hk⟩
  · rw [(S_desc hρ hk).2] at hw
    obtain ⟨c, hc, hpc⟩ := hw
    have ha := ca_mem hρ hk
    have hb := cb_mem hρ hk
    rcases w with v | ⟨f, m⟩
    · exact pt_ne_W hk ⟨by linarith [hc.1], by linarith [hc.2]⟩ (vpt_mem_W v) hpc
    · simp only [P] at hpc
      have hm := m.2
      have s2 := pos_mem_sg hρ f (i := m.1 + 1) (by omega)
      have hk2 := (pos_S hρ f (i := m.1 + 1) (by omega)).1
      have s1 : pt F e k c ∈ sg F e k := pt_mem_sg e k ⟨by linarith [hc.1], by linarith [hc.2]⟩
      by_cases hq : (e, k) = (f, (m.1 + 1) / 2)
      · simp only [Prod.mk.injEq] at hq
        obtain ⟨rfl, hq⟩ := hq
        obtain ⟨-, c', hc', h'⟩ := pos_S hρ e (i := m.1 + 1) (by omega)
        rw [← hq] at h' hc'
        rw [h'] at hpc
        have hcc := pt_inj hk hpc
        rcases Nat.even_or_odd' (m.1 + 1) with ⟨j, hj | hj⟩
        · have : pos F ρ e (m.1 + 1) = pt F e k (ca F ρ e k) := by
            rw [hj, pos_even]; congr 2 <;> omega
          rw [h'] at this
          have := pt_inj hk this
          linarith [hc.1]
        · have : pos F ρ e (m.1 + 1) = pt F e k (cb F ρ e k) := by
            rw [hj, pos_odd]; congr 2 <;> omega
          rw [h'] at this
          have := pt_inj hk this
          linarith [hc.2]
      · have := (seg_inter_mem hk hk2 hq s1 (hpc ▸ s2)).1
        exact cut_not_W hρ f (by omega) (by omega) (mem_W this) hpc.symm
  · have hball := (chord_sub_ball hρ hk).2 hw
    rw [mem_ball] at hball
    have hxW : vx F e (k + 1) ∈ W F := mem_W (vx_mem (by omega))
    rcases w with v | ⟨f, m⟩
    · have hne : vpt D v ≠ vx F e (k + 1) := fun h => vx_inner (by omega) hk ⟨v, h⟩
      have := hρ.sep _ (vpt_mem_W v) _ hxW hne
      simp only [P] at hball
      linarith [hρ.pos]
    · simp only [P] at hball
      have hm := m.2
      obtain ⟨hk2, c, hc, h'⟩ := pos_S hρ f (i := m.1 + 1) (by omega)
      have := S_far hρ hk2 hc hxW (vx_inner (by omega) hk)
      rw [← h'] at this
      linarith

end Good

end PF

end OMA.AlbertsonFoundations

