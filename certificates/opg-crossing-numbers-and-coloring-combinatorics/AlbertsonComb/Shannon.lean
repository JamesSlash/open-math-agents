/-
# Shannon's edge-colouring theorem (C. E. Shannon, 1949)

A loopless multigraph of maximum degree at most `q` has a proper edge colouring with
`⌊3q/2⌋` colours. Multigraphs are given by an edge type `E` with an endpoint map
`ends : E → Sym2 V` (parallel edges allowed, no loops).

Proof (induction on the edge set, Kempe-chain argument): colour `G - xy`; if `x, y` miss a
common colour we are done. Otherwise take `α` missing at `x` and the `α`-edge `yz`. After
Kempe swaps / one recolouring, the missing sets at `x, y, z` are pairwise disjoint; they have
sizes `≥ k-q+1, k-q+1, k-q`, contradicting `3k - 3q + 2 ≤ k` for `k = ⌊3q/2⌋`. The
"three ends in one Kempe component" case is excluded by an edge count
(a connected graph of maximum degree `2` has at most two vertices of degree `≤ 1`).
-/
import Mathlib

open Finset Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace AlbertsonComb.Shannon

variable {V E : Type*} [Fintype V] [Fintype E] (ends : E → Sym2 V) {k : ℕ}

def PropOn (S : Finset E) (c : E → Fin k) : Prop :=
  ∀ e ∈ S, ∀ f ∈ S, e ≠ f → ∀ v, v ∈ ends e → v ∈ ends f → c e ≠ c f

def Miss (S : Finset E) (c : E → Fin k) (v : V) (a : Fin k) : Prop :=
  ∀ e ∈ S, v ∈ ends e → c e ≠ a

def inc (S : Finset E) (v : V) : Finset E := S.filter (fun e => v ∈ ends e)

variable {ends}

lemma card_miss (S : Finset E) (c : E → Fin k) (v : V) :
    k ≤ #(univ.filter (Miss ends S c v)) + #(inc ends S v) := by
  have h1 : univ.filter (Miss ends S c v) = ((inc ends S v).image c)ᶜ := by
    ext a; simp only [Miss, inc, mem_filter, mem_univ, true_and, mem_compl, mem_image]
    constructor
    · rintro h ⟨e, ⟨he, hv⟩, rfl⟩; exact h e he hv rfl
    · intro h e he hv hea; exact h ⟨e, ⟨he, hv⟩, hea⟩
  rw [h1, card_compl, Fintype.card_fin]
  have := card_image_le (s := inc ends S v) (f := c)
  omega

lemma extend {S : Finset E} {c : E → Fin k} (hc : PropOn ends S c) {e : E} (he : e ∉ S)
    {x y : V} (hxy : ends e = s(x, y)) {a : Fin k} (hx : Miss ends S c x a)
    (hy : Miss ends S c y a) : PropOn ends (insert e S) (Function.update c e a) := by
  have key : ∀ f ∈ S, ∀ v, v ∈ ends e → v ∈ ends f → c f ≠ a := by
    intro f hf v hv hvf
    rw [hxy, Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact hx f hf hvf
    · exact hy f hf hvf
  intro e1 h1 e2 h2 hne v hv1 hv2
  rw [mem_insert] at h1 h2
  by_cases h1e : e1 = e
  · subst h1e
    have h2S : e2 ∈ S := h2.resolve_left (Ne.symm hne)
    rw [Function.update_self, Function.update_of_ne (Ne.symm hne)]
    exact (key e2 h2S v hv1 hv2).symm
  · have h1S : e1 ∈ S := h1.resolve_left h1e
    by_cases h2e : e2 = e
    · subst h2e
      rw [Function.update_self, Function.update_of_ne h1e]
      exact key e1 h1S v hv2 hv1
    · rw [Function.update_of_ne h1e, Function.update_of_ne h2e]
      exact hc e1 h1S e2 (h2.resolve_left h2e) hne v hv1 hv2

lemma recolour {S : Finset E} {c : E → Fin k} (hc : PropOn ends S c) {f : E} {g : Fin k}
    (hg : ∀ v ∈ ends f, Miss ends S c v g) : PropOn ends S (Function.update c f g) := by
  intro e1 h1 e2 h2 hne v hv1 hv2
  by_cases h1f : e1 = f
  · subst h1f
    rw [Function.update_self, Function.update_of_ne (Ne.symm hne)]
    exact (hg v hv1 e2 h2 hv2).symm
  · by_cases h2f : e2 = f
    · subst h2f
      rw [Function.update_self, Function.update_of_ne h1f]
      exact hg v hv2 e1 h1 hv1
    · rw [Function.update_of_ne h1f, Function.update_of_ne h2f]
      exact hc e1 h1 e2 h2 hne v hv1 hv2

lemma miss_update_of_notMem {S : Finset E} {c : E → Fin k} {f : E} {g a : Fin k} {v : V}
    (hv : v ∉ ends f) (h : Miss ends S c v a) : Miss ends S (Function.update c f g) v a := by
  intro e he hve
  have : e ≠ f := by rintro rfl; exact hv hve
  rw [Function.update_of_ne this]; exact h e he hve

lemma miss_update_freed {S : Finset E} {c : E → Fin k} (hc : PropOn ends S c) {f : E}
    (hf : f ∈ S) {g : Fin k} {v : V} (hv : v ∈ ends f) (hg : g ≠ c f) :
    Miss ends S (Function.update c f g) v (c f) := by
  intro e he hve
  by_cases hef : e = f
  · subst hef; rw [Function.update_self]; exact hg
  · rw [Function.update_of_ne hef]; exact hc e he f hf hef v hve hv

/-! ## Kempe chains -/

variable (ends) in
/-- The graph of `β`/`γ`-coloured edges. -/
def KG (S : Finset E) (c : E → Fin k) (β γ : Fin k) : SimpleGraph V :=
  SimpleGraph.fromRel fun u w => ∃ e ∈ S, (c e = β ∨ c e = γ) ∧ ends e = s(u, w)

lemma exists_mk (z : Sym2 V) : ∃ a b, z = s(a, b) := ⟨_, _, (Quot.out_eq z).symm⟩

lemma kg_comp {S : Finset E} {c : E → Fin k} {β γ : Fin k} (hloop : ∀ e, ¬ (ends e).IsDiag)
    {e : E} (he : e ∈ S) (hcol : c e = β ∨ c e = γ) {u w : V} (hu : u ∈ ends e)
    (hw : w ∈ ends e) :
    (KG ends S c β γ).connectedComponentMk u = (KG ends S c β γ).connectedComponentMk w := by
  obtain ⟨a, b, hab⟩ := exists_mk (ends e)
  have hne : a ≠ b := fun h => hloop e (by rw [hab, h]; exact Sym2.mk_isDiag_iff.mpr rfl)
  have hadj : (KG ends S c β γ).Adj a b :=
    (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hne, Or.inl ⟨e, he, hcol, hab⟩⟩
  have hr := SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
  rw [hab, Sym2.mem_iff] at hu hw
  rcases hu with rfl | rfl <;> rcases hw with rfl | rfl <;> first | rfl | exact hr | exact hr.symm

variable (ends) in
def kp (S : Finset E) (c : E → Fin k) (β γ : Fin k) (C : (KG ends S c β γ).ConnectedComponent)
    (e : E) : Prop :=
  e ∈ S ∧ (c e = β ∨ c e = γ) ∧ ∃ v ∈ ends e, (KG ends S c β γ).connectedComponentMk v = C

variable (ends) in
def kswap (S : Finset E) (c : E → Fin k) (β γ : Fin k) (C : (KG ends S c β γ).ConnectedComponent) :
    E → Fin k := fun e => if kp ends S c β γ C e then Equiv.swap β γ (c e) else c e

section kempe
variable {S : Finset E} {c : E → Fin k} {β γ : Fin k} (hloop : ∀ e, ¬ (ends e).IsDiag)
  {C : (KG ends S c β γ).ConnectedComponent}
include hloop

lemma kp_all {e : E} (h : kp ends S c β γ C e) :
    ∀ v ∈ ends e, (KG ends S c β γ).connectedComponentMk v = C := by
  obtain ⟨he, hcol, w, hw, hwC⟩ := h
  intro v hv; rw [kg_comp hloop he hcol hv hw, hwC]

lemma not_col_of_not_kp {e : E} (he : e ∈ S) {v : V} (hv : v ∈ ends e)
    (hvC : (KG ends S c β γ).connectedComponentMk v = C) (h : ¬ kp ends S c β γ C e) :
    c e ≠ β ∧ c e ≠ γ := by
  constructor <;> intro hce <;> exact h ⟨he, by tauto, v, hv, hvC⟩

lemma kswap_prop (hc : PropOn ends S c) : PropOn ends S (kswap ends S c β γ C) := by
  have side : ∀ e1 ∈ S, ∀ e2 ∈ S, ∀ v, v ∈ ends e1 → v ∈ ends e2 → kp ends S c β γ C e1 →
      ¬ kp ends S c β γ C e2 → Equiv.swap β γ (c e1) ≠ c e2 := by
    intro e1 h1 e2 h2 v hv1 hv2 p1 p2
    obtain ⟨n1, n2⟩ := not_col_of_not_kp hloop h2 hv2 (kp_all hloop p1 v hv1) p2
    rcases p1.2.1 with h | h <;> rw [h] <;> simp [Equiv.swap_apply_left,
      Equiv.swap_apply_right] <;> first | exact fun h' => n2 h'.symm | exact fun h' => n1 h'.symm
  intro e1 h1 e2 h2 hne v hv1 hv2
  unfold kswap
  by_cases p1 : kp ends S c β γ C e1 <;> by_cases p2 : kp ends S c β γ C e2 <;>
    simp only [p1, p2, if_true, if_false]
  · exact (Equiv.swap β γ).injective.ne (hc e1 h1 e2 h2 hne v hv1 hv2)
  · exact side e1 h1 e2 h2 v hv1 hv2 p1 p2
  · exact (side e2 h2 e1 h1 v hv2 hv1 p2 p1).symm
  · exact hc e1 h1 e2 h2 hne v hv1 hv2

lemma kswap_miss_out {v : V} (hv : (KG ends S c β γ).connectedComponentMk v ≠ C) {a : Fin k}
    (h : Miss ends S c v a) : Miss ends S (kswap ends S c β γ C) v a := by
  intro e he hve
  have : ¬ kp ends S c β γ C e := fun p => hv (kp_all hloop p v hve)
  simp only [kswap, this, if_false]; exact h e he hve

lemma kswap_miss_in {v : V} (hv : (KG ends S c β γ).connectedComponentMk v = C) {a : Fin k}
    (h : Miss ends S c v a) : Miss ends S (kswap ends S c β γ C) v (Equiv.swap β γ a) := by
  intro e he hve
  unfold kswap
  by_cases p : kp ends S c β γ C e
  · simp only [p, if_true]; exact (Equiv.swap β γ).injective.ne (h e he hve)
  · simp only [p, if_false]
    obtain ⟨n1, n2⟩ := not_col_of_not_kp hloop he hve hv p
    intro hce
    have : Equiv.swap β γ (c e) = c e := Equiv.swap_apply_of_ne_of_ne n1 n2
    rw [hce, Equiv.swap_apply_self] at this
    exact h e he hve (hce.trans this.symm)

omit hloop in
lemma kswap_eq {e : E} (h1 : c e ≠ β) (h2 : c e ≠ γ) : kswap ends S c β γ C e = c e := by
  unfold kswap
  split_ifs with p
  · exact Equiv.swap_apply_of_ne_of_ne h1 h2
  · rfl

/-- Three vertices missing `β` or `γ` cannot lie in one `β`/`γ` Kempe component. -/
lemma no_three (hc : PropOn ends S c) {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : (KG ends S c β γ).connectedComponentMk x = C)
    (hy : (KG ends S c β γ).connectedComponentMk y = C)
    (hz : (KG ends S c β γ).connectedComponentMk z = C)
    (mx : Miss ends S c x β ∨ Miss ends S c x γ) (my : Miss ends S c y β ∨ Miss ends S c y γ)
    (mz : Miss ends S c z β ∨ Miss ends S c z γ) : False := by
  let d : V → ℕ := fun v => #(S.filter (fun e => v ∈ ends e ∧ (c e = β ∨ c e = γ)))
  have hinj : ∀ v, Set.InjOn c (S.filter (fun e => v ∈ ends e ∧ (c e = β ∨ c e = γ))) := by
    intro v e1 h1 e2 h2 h
    by_contra hne
    simp only [coe_filter, Set.mem_ofPred_eq] at h1 h2
    exact hc e1 h1.1 e2 h2.1 hne v h1.2.1 h2.2.1 h
  have hd2 : ∀ v, d v ≤ 2 := by
    intro v
    calc d v ≤ #({β, γ} : Finset (Fin k)) := card_le_card_of_injOn c (by
            intro e he; simp only [coe_filter, Set.mem_ofPred_eq] at he
            simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
            exact he.2.2) (hinj v)
      _ ≤ 2 := card_le_two
  have hd1 : ∀ v, (Miss ends S c v β ∨ Miss ends S c v γ) → d v ≤ 1 := by
    intro v hm
    rcases hm with hm | hm
    · calc d v ≤ #({γ} : Finset (Fin k)) := card_le_card_of_injOn c (by
              intro e he; simp only [coe_filter, Set.mem_ofPred_eq] at he
              simp only [coe_singleton, Set.mem_singleton_iff]
              exact he.2.2.resolve_left (hm e he.1 he.2.1)) (hinj v)
        _ = 1 := card_singleton _
    · calc d v ≤ #({β} : Finset (Fin k)) := card_le_card_of_injOn c (by
              intro e he; simp only [coe_filter, Set.mem_ofPred_eq] at he
              simp only [coe_singleton, Set.mem_singleton_iff]
              exact he.2.2.resolve_right (hm e he.1 he.2.1)) (hinj v)
        _ = 1 := card_singleton _
  -- the component as a simple graph
  let T := C.toSimpleGraph
  have hconn := C.connected_toSimpleGraph
  have hcard := hconn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] at hcard
  have hsum := T.sum_degrees_eq_twice_card_edges
  have hdeg : ∀ u : C, T.degree u ≤ d u.1 := by
    intro u
    rw [← T.card_neighborFinset_eq_degree]
    calc #(T.neighborFinset u) = #((T.neighborFinset u).map (Function.Embedding.subtype _)) :=
          (card_map _).symm
      _ ≤ #((S.filter (fun e => u.1 ∈ ends e ∧ (c e = β ∨ c e = γ))).biUnion
            (fun e => (ends e).toFinset.erase u.1)) := by
          refine card_le_card fun w hw => ?_
          simp only [mem_map, SimpleGraph.mem_neighborFinset, Function.Embedding.coe_subtype] at hw
          obtain ⟨w', hw', rfl⟩ := hw
          have hadj : (KG ends S c β γ).Adj u.1 w'.1 := hw'
          simp only [KG, SimpleGraph.fromRel_adj] at hadj
          obtain ⟨hne, h⟩ := hadj
          have : ∃ e ∈ S, (c e = β ∨ c e = γ) ∧ (ends e = s(u.1, w'.1)) := by
            rcases h with ⟨e, he, hcol, hends⟩ | ⟨e, he, hcol, hends⟩
            · exact ⟨e, he, hcol, hends⟩
            · exact ⟨e, he, hcol, hends.trans Sym2.eq_swap⟩
          obtain ⟨e, he, hcol, hends⟩ := this
          simp only [mem_biUnion, mem_filter, mem_erase, Sym2.mem_toFinset]
          exact ⟨e, ⟨he, by rw [hends]; exact Sym2.mem_mk_left _ _, hcol⟩, Ne.symm hne,
            by rw [hends]; exact Sym2.mem_mk_right _ _⟩
      _ ≤ ∑ e ∈ S.filter (fun e => u.1 ∈ ends e ∧ (c e = β ∨ c e = γ)),
            #((ends e).toFinset.erase u.1) := card_biUnion_le
      _ = ∑ e ∈ S.filter (fun e => u.1 ∈ ends e ∧ (c e = β ∨ c e = γ)), 1 := by
          refine sum_congr rfl fun e he => ?_
          simp only [mem_filter] at he
          rw [card_erase_of_mem (Sym2.mem_toFinset.mpr he.2.1),
            Sym2.card_toFinset_of_not_isDiag _ (hloop e)]
      _ = d u.1 := by simp [d]
  -- the degree sum is at most `2|C| - 3`
  have hxC : x ∈ C := hx
  have hyC : y ∈ C := hy
  have hzC : z ∈ C := hz
  let P : C → Prop := fun u => u.1 = x ∨ u.1 = y ∨ u.1 = z
  have hP : univ.filter P = {⟨x, hxC⟩, ⟨y, hyC⟩, ⟨z, hzC⟩} := by
    ext u; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, P]
    constructor
    · rintro (h | h | h) <;> [left; (right; left); (right; right)] <;> exact Subtype.ext h
    · rintro (rfl | rfl | rfl) <;> simp
  have hP3 : #(univ.filter P) = 3 := by
    rw [hP, card_insert_of_notMem (by simp [hxy, hxz]), card_pair (by simp [hyz])]
  have hbound : ∑ u : C, d u.1 ≤ ∑ u : C, (if P u then 1 else 2) := by
    refine sum_le_sum fun u _ => ?_
    split_ifs with hu
    · rcases hu with h | h | h <;> rw [h]
      exacts [hd1 x mx, hd1 y my, hd1 z mz]
    · exact hd2 u.1
  rw [sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul, hP3] at hbound
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset C)) P
  rw [hP3, card_univ] at hsplit
  have : ∑ u : C, T.degree u ≤ ∑ u : C, d u.1 := sum_le_sum fun u _ => hdeg u
  have hTE : #T.edgeFinset = #C.toSimpleGraph.edgeFinset := rfl
  omega

end kempe

/-! ## Shannon's theorem -/

/-- **Shannon's theorem.** A loopless multigraph with all degrees `≤ q` has a proper edge
colouring with `⌊3q/2⌋` colours. -/
theorem shannon (hloop : ∀ e, ¬ (ends e).IsDiag) {q : ℕ}
    (hdeg : ∀ v, #(univ.filter (fun e => v ∈ ends e)) ≤ q) :
    ∃ c : E → Fin (3 * q / 2), PropOn ends univ c := by
  set k := 3 * q / 2 with hk
  have c0 : E → Fin k := by
    by_cases hq : q = 0
    · intro e
      exfalso
      obtain ⟨a, b, hab⟩ := exists_mk (ends e)
      have := hdeg a
      rw [hq, Nat.le_zero, card_eq_zero, filter_eq_empty_iff] at this
      exact this (mem_univ e) (by rw [hab]; exact Sym2.mem_mk_left _ _)
    · exact fun _ => ⟨0, by omega⟩
  suffices ∀ S : Finset E, ∃ c : E → Fin k, PropOn ends S c from this univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨c0, fun e he => absurd he (notMem_empty e)⟩
  | @insert e S he ih =>
  obtain ⟨c, hc⟩ := ih
  obtain ⟨x, y, hxy⟩ := exists_mk (ends e)
  have hxy' : x ≠ y := fun h => hloop e (by rw [hxy, h]; exact Sym2.mk_isDiag_iff.mpr rfl)
  -- degrees in `S`
  have hdegS : ∀ v, #(inc ends S v) ≤ q := fun v =>
    (card_le_card (filter_subset_filter _ (subset_univ S))).trans (hdeg v)
  have hdegS' : ∀ v ∈ ends e, #(inc ends S v) + 1 ≤ q := by
    intro v hv
    have : insert e (inc ends S v) ⊆ univ.filter (fun f => v ∈ ends f) := by
      intro f hf; rw [mem_insert] at hf
      rcases hf with rfl | hf
      · simpa using hv
      · simp only [inc, mem_filter] at hf; simpa using hf.2
    have h2 := card_le_card this
    rw [card_insert_of_notMem (s := inc ends S v) (fun h => he (mem_filter.mp h).1)] at h2
    exact h2.trans (hdeg v)
  have hxe : x ∈ ends e := by rw [hxy]; exact Sym2.mem_mk_left _ _
  have hye : y ∈ ends e := by rw [hxy]; exact Sym2.mem_mk_right _ _
  have hqpos : 1 ≤ q := by have := hdegS' x hxe; omega
  -- if `x` and `y` miss a common colour, extend
  by_contra hno
  have hno' : ∀ c' : E → Fin k, PropOn ends S c' → ∀ a, Miss ends S c' x a →
      ¬ Miss ends S c' y a := fun c' hc' a hx hy => hno ⟨_, extend hc' he hxy hx hy⟩
  have cardM : ∀ v, k ≤ #(univ.filter (Miss ends S c v)) + #(inc ends S v) :=
    card_miss S c
  -- choose `α` missing at `x`
  obtain ⟨α, hα⟩ : ∃ α, Miss ends S c x α := by
    have h1 := cardM x; have h2 := hdegS' x hxe
    obtain ⟨α, hα⟩ := card_pos.mp (show 0 < #(univ.filter (Miss ends S c x)) by omega)
    exact ⟨α, (mem_filter.mp hα).2⟩
  obtain ⟨f, hfS, hyf, hfα⟩ : ∃ f ∈ S, y ∈ ends f ∧ c f = α := by
    have := hno' c hc α hα
    simp only [Miss, not_forall, not_not] at this
    obtain ⟨f, hf, hyf, h⟩ := this
    exact ⟨f, hf, hyf, h⟩
  obtain ⟨z, hfz⟩ := Sym2.mem_iff_exists.mp hyf
  have hyz : y ≠ z := fun h => hloop f (by rw [hfz, h]; exact Sym2.mk_isDiag_iff.mpr rfl)
  have hzf : z ∈ ends f := by rw [hfz]; exact Sym2.mem_mk_right _ _
  have hxf : x ∉ ends f := fun h => hα f hfS h hfα
  have hxz : x ≠ z := by rintro rfl; exact hxf hzf
  -- Claim A: for any colouring keeping `f` coloured `α` and `α` missing at `x`,
  -- `y` and `z` miss no common colour.
  have claimA : ∀ c' : E → Fin k, PropOn ends S c' → c' f = α → Miss ends S c' x α →
      ∀ g, Miss ends S c' y g → ¬ Miss ends S c' z g := by
    intro c' hc' hf' hx' g hy hz
    have hg : g ≠ c' f := fun h => hy f hfS hyf h.symm
    have hrec := recolour (f := f) hc' (g := g) (by
      intro v hv; rw [hfz, Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> assumption)
    refine hno' _ hrec α (miss_update_of_notMem hxf hx') ?_
    have := miss_update_freed hc' hfS hyf hg; rwa [hf'] at this
  -- Claim B: `x` and `z` miss no common colour.
  have claimB : ∀ g, Miss ends S c x g → ¬ Miss ends S c z g := by
    intro γ hxγ hzγ
    obtain ⟨β, hβ⟩ : ∃ β, Miss ends S c y β := by
      have h1 := cardM y; have h2 := hdegS' y hye
      obtain ⟨β, hβ⟩ := card_pos.mp (show 0 < #(univ.filter (Miss ends S c y)) by omega)
      exact ⟨β, (mem_filter.mp hβ).2⟩
    have hαβ : α ≠ β := fun h => hno' c hc α hα (h ▸ hβ)
    have hαγ : α ≠ γ := fun h => hzγ f hfS hzf (hfα.trans h)
    have hβγ : β ≠ γ := fun h => hno' c hc γ hxγ (h ▸ hβ)
    set Gk := KG ends S c β γ
    by_cases h1 : Gk.connectedComponentMk x = Gk.connectedComponentMk y
    · by_cases h2 : Gk.connectedComponentMk z = Gk.connectedComponentMk y
      · exact no_three hloop hc hxy' hxz hyz h1 rfl h2 (Or.inr hxγ) (Or.inl hβ) (Or.inr hzγ)
      · -- swap the component of `z`
        set C := Gk.connectedComponentMk z
        have hc' := kswap_prop hloop (C := C) hc
        have hzβ := kswap_miss_in hloop (C := C) rfl hzγ
        rw [Equiv.swap_apply_right] at hzβ
        have hyβ := kswap_miss_out hloop (C := C) (Ne.symm h2) hβ
        have hxα := kswap_miss_out hloop (C := C) (by rw [h1]; exact Ne.symm h2) hα
        exact claimA _ hc' (by rw [kswap_eq (hfα ▸ hαβ) (hfα ▸ hαγ), hfα]) hxα β hyβ hzβ
    · -- swap the component of `y`
      set C := Gk.connectedComponentMk y
      have hc' := kswap_prop hloop (C := C) hc
      have hyγ := kswap_miss_in hloop (C := C) rfl hβ
      rw [Equiv.swap_apply_left] at hyγ
      have hxγ' := kswap_miss_out hloop (C := C) h1 hxγ
      exact hno' _ hc' γ hxγ' hyγ
  -- counting
  set Mx := univ.filter (Miss ends S c x)
  set My := univ.filter (Miss ends S c y)
  set Mz := univ.filter (Miss ends S c z)
  have d1 : Disjoint Mx My := disjoint_left.mpr fun a ha hb =>
    hno' c hc a (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have d2 : Disjoint Mx Mz := disjoint_left.mpr fun a ha hb =>
    claimB a (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have d3 : Disjoint My Mz := disjoint_left.mpr fun a ha hb =>
    claimA c hc hfα hα a (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have hu := card_le_univ (Mx ∪ My ∪ Mz)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨d2, d3⟩),
    card_union_of_disjoint d1, Fintype.card_fin] at hu
  have h1 : k ≤ #Mx + #(inc ends S x) := by convert cardM x
  have h2 : k ≤ #My + #(inc ends S y) := by convert cardM y
  have h3 : k ≤ #Mz + #(inc ends S z) := by convert cardM z
  have := hdegS' x hxe; have := hdegS' y hye; have := hdegS z
  have hk2 : 3 * q ≤ 2 * k + 1 := by omega
  omega

end AlbertsonComb.Shannon
