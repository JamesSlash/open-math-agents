/-
# Bounded range (Sadhu, Prop. 5.2 + Lemma 5.1): `BoundedGlue` proved

Let `H` be `s`-critical on `n` vertices, `s ≥ 19`, `5s ≤ 4n`, `n ≤ 3s`, and suppose
`cr(H) < cr(K_s) ≤ Z(s)` (Harary–Hill), so `cr(H) ≤ s⁴ T(1/s)`. Take a maximum clique `Q`,
`w = |Q| < s` (Dirac: a clique of size `s` would be all of `H`), `t = n − w`. At the graph
point `(ρ, β, x) = (n/s, w/s, 1/s)` the bounded-range certificate (`AlbertsonCert`) gives a
leaf whose test is positive:

* **ordinary leaf** (`F`, sample size `p`): sampling (Sadhu L2.3) with BK 4(b) rounded to
  `5m − ⌊203(p−2)/9⌋`, the edge primitive `m ≥ s² μ` and `ordinary_real`;
* **clique leaf** (`C`, `u` outside / `v` inside `Q`): two-part sampling
  (`clique_sampling`), the edge counts `a₀ = C(w,2)`, `a₀+a₁+a₂ = m`,
  `a₁ + 2a₂ ≥ t(s−1)` (minimum degree), `c₀ ≥ cr(K_w) ≥ C_w` (Kleitman, `cq_bound`), the
  index rule (`index_max`) and `clique_real`.

The edge primitives are minimum degree, Gallai's bound (`gallai_edge'`, unconditional, so the
Kostochka–Stiebitz input is not needed) and Sadhu's Theorem 3.4 (`clique_edge`).
-/
import AlbertsonA.Large
import AlbertsonA.BoundedLemmas
import AlbertsonA.CliqueSample

open OMA.S_opg_crossing_numbers_and_coloring OMA.AlbertsonRegression AlbertsonComb
open OMA.AlbertsonFoundations.Sampling AlbertsonCert Finset

namespace AlbertsonA

/-! ### Graph lemmas -/

section graph
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A maximum clique exists. -/
lemma exists_max_clique (G : SimpleGraph V) :
    ∃ Q : Finset V, G.IsClique (Q : Set V) ∧
      ∀ T : Finset V, G.IsClique (T : Set V) → #T ≤ #Q := by
  classical
  obtain ⟨Q, hQ, hmax⟩ := (univ.filter fun T : Finset V => G.IsClique (T : Set V)).exists_max_image
    card ⟨∅, by simp⟩
  exact ⟨Q, (mem_filter.mp hQ).2, fun T hT => hmax T (mem_filter.mpr ⟨mem_univ _, hT⟩)⟩

/-- A clique induces a complete graph. -/
lemma induce_eq_top_of_clique (G : SimpleGraph V) (Q : Finset V) (hQ : G.IsClique (Q : Set V)) :
    G.induce (Q : Set V) = ⊤ := by
  ext x y
  show G.Adj x.1 y.1 ↔ x ≠ y
  constructor
  · intro h heq; exact G.ne_of_adj h (congrArg Subtype.val heq)
  · intro hne; exact hQ x.2 y.2 (fun h => hne (Subtype.ext h))

/-- A clique of a critical graph with fewer than all vertices has fewer than `r` vertices
(Dirac). -/
lemma clique_lt {G : SimpleGraph V} {r : ℕ} (hcrit : IsCritical G r) (Q : Finset V)
    (hQ : G.IsClique (Q : Set V)) (hn : r < Fintype.card V) : #Q < r := by
  by_contra h
  push_neg at h
  obtain ⟨Q', hQ'Q, hQ'c⟩ := exists_subset_card_eq h
  have := hcrit.clique_eq_univ Q' (hQ.subset (coe_subset.mpr hQ'Q)) hQ'c.ge
  rw [this, card_univ] at hQ'c
  omega

/-- The card of the edge set does not depend on the `Fintype` instance and respects `=`. -/
lemma card_edgeFinset_eq_choose_of_eq_top {U : Type*} [Fintype U] [DecidableEq U]
    (K : SimpleGraph U) [Fintype K.edgeSet] (h : K = ⊤) :
    #K.edgeFinset = (Fintype.card U).choose 2 := by
  subst h
  convert SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := U)

/-- `|T| = |T|` for a finset viewed as a set. -/
lemma card_coe_finset {α : Type*} (S : Finset α) [Fintype ↥(S : Set α)] :
    Fintype.card ↥(S : Set α) = #S := by
  first | exact Fintype.card_coe S | simp | convert Fintype.card_coe S

/-- Crossing numbers of equal graphs agree, whatever the `Fintype` instances. -/
lemma cn_eq {U : Type*} [Fintype U] {K K' : SimpleGraph U} (h : K = K') (i : Fintype K.edgeSet)
    (i' : Fintype K'.edgeSet) : @CrossingNumber U _ K i = @CrossingNumber U _ K' i' := by
  subst h
  obtain rfl : i = i' := Subsingleton.elim _ _
  rfl

/-- Edges with no endpoint outside a clique `Q`: `C(|Q|, 2)`. -/
lemma edges_in_clique (G : SimpleGraph V) [Fintype G.edgeSet] (Q : Finset V)
    (hQ : G.IsClique (Q : Set V)) :
    #(G.edgeFinset.filter fun e => #(e.toFinset ∩ Qᶜ) = 0) = (#Q).choose 2 := by
  classical
  have h1 : (G.edgeFinset.filter fun e => #(e.toFinset ∩ Qᶜ) = 0) =
      G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ Q := by
    refine filter_congr fun e _ => ?_
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    simp only [mem_inter, Sym2.mem_toFinset, mem_compl, not_and, not_not]
  rw [h1, ← card_induce_edges G Q,
    card_edgeFinset_eq_choose_of_eq_top _ (induce_eq_top_of_clique G Q hQ), card_coe_finset]

/-- Edges split by their number of endpoints outside `Q`. -/
lemma edge_split (G : SimpleGraph V) [Fintype G.edgeSet] (Q : Finset V) :
    #(G.edgeFinset.filter fun e => #(e.toFinset ∩ Qᶜ) = 0) +
      #(G.edgeFinset.filter fun e => #(e.toFinset ∩ Qᶜ) = 1) +
      #(G.edgeFinset.filter fun e => #(e.toFinset ∩ Qᶜ) = 2) = #G.edgeFinset := by
  have h := card_eq_sum_card_fiberwise (s := G.edgeFinset)
    (f := fun e : Sym2 V => #(e.toFinset ∩ Qᶜ)) (t := range 3)
    (fun e he => mem_range.mpr (by
      have h2 : #e.toFinset = 2 := Sym2.card_toFinset_of_not_isDiag _
        (G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp he))
      have := card_le_card (inter_subset_left : e.toFinset ∩ Qᶜ ⊆ e.toFinset)
      show #(e.toFinset ∩ Qᶜ) < 3
      omega))
  rw [h]
  simp only [sum_range_succ, sum_range_zero, zero_add]

/-- Out-degree count: `Σ_{x ∉ Q} deg x = a₁ + 2 a₂ ≥ |Qᶜ| k` when every degree is `≥ k`. -/
lemma out_deg (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableRel G.Adj] (Q : Finset V) (k : ℕ)
    (hdeg : ∀ x, k ≤ G.degree x) :
    #Qᶜ * k ≤ #(G.edgeFinset.filter fun e => #(e.toFinset ∩ Qᶜ) = 1) +
      2 * #(G.edgeFinset.filter fun e => #(e.toFinset ∩ Qᶜ) = 2) := by
  have hdeg' : ∀ x, G.degree x = #(G.edgeFinset.filter (x ∈ ·)) := fun x => by
    rw [← SimpleGraph.card_incidenceFinset_eq_degree, SimpleGraph.incidenceFinset_eq_filter]
  have hswap : ∑ x ∈ Qᶜ, #(G.edgeFinset.filter (x ∈ ·)) =
      ∑ e ∈ G.edgeFinset, #(e.toFinset ∩ Qᶜ) := by
    simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    rw [← card_filter]
    congr 1
    ext x
    simp only [mem_filter, mem_inter, Sym2.mem_toFinset, mem_compl]
    tauto
  have hval : ∑ e ∈ G.edgeFinset, #(e.toFinset ∩ Qᶜ) =
      ∑ j ∈ range 3, j * #(G.edgeFinset.filter fun e => #(e.toFinset ∩ Qᶜ) = j) := by
    rw [← sum_fiberwise_of_maps_to (g := fun e : Sym2 V => #(e.toFinset ∩ Qᶜ)) (t := range 3)
      (fun e he => mem_range.mpr (by
        have h2 : #e.toFinset = 2 := Sym2.card_toFinset_of_not_isDiag _
          (G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp he))
        have := card_le_card (inter_subset_left : e.toFinset ∩ Qᶜ ⊆ e.toFinset)
        omega))]
    refine sum_congr rfl fun j _ => ?_
    have hj : ∀ e ∈ G.edgeFinset.filter (fun e => #(e.toFinset ∩ Qᶜ) = j),
        #(e.toFinset ∩ Qᶜ) = j := fun e he => (mem_filter.mp he).2
    rw [sum_congr rfl hj, sum_const, smul_eq_mul, mul_comm]
  have hlow : #Qᶜ * k ≤ ∑ x ∈ Qᶜ, G.degree x := by
    rw [← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun x _ => hdeg x
  simp only [hdeg'] at hlow
  rw [hswap, hval] at hlow
  simp only [sum_range_succ, sum_range_zero, zero_add, zero_mul, one_mul] at hlow
  exact hlow

end graph

/-! ### The glue -/

/-- **Bounded range** (Sadhu Prop. 5.2), from BK 4(b), Harary–Hill and the certificate. -/
theorem boundedGlue : BoundedGlue := by
  intro _ hBK hHH hcert W _ H s hcrit hsn
  obtain ⟨h19, h54, h3⟩ := hsn
  classical
  rw [AlbertsonK.crossingNumber_eq, AlbertsonK.crossingNumber_eq]
  suffices hsuff : CrossingNumber (⊤ : SimpleGraph (Fin s)) ≤ CrossingNumber H by
    exact_mod_cast hsuff
  by_contra hlt
  rw [not_le] at hlt
  have hn24 : 24 ≤ Fintype.card W := by omega
  haveI : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  have hKZ : CrossingNumber (⊤ : SimpleGraph (Fin s)) ≤ Zr s := by
    have := hHH s
    rw [AlbertsonK.crossingNumber_eq] at this
    exact_mod_cast this
  have hsR : (19 : ℝ) ≤ s := by exact_mod_cast h19
  have hs0 : (0 : ℝ) < s := by linarith
  have hcrR : (CrossingNumber H : ℝ) ≤ (s : ℝ) ^ 4 * target (1 / s) := by
    rw [target_scale _ (by positivity)]
    have := Zr_le s (by omega)
    have : (CrossingNumber H : ℝ) + 1 ≤ Zr s := by exact_mod_cast hlt.trans_le hKZ
    linarith
  -- a maximum clique `Q`, `w = |Q| < s`, `t = n − w`
  obtain ⟨Q, hQ, hQmax⟩ := exists_max_clique H
  have hwr : #Q < s := clique_lt hcrit Q hQ (by omega)
  have hw1 : 1 ≤ #Q := by
    obtain ⟨x⟩ := ‹Nonempty W›
    have := hQmax {x} (by simp)
    simpa using this
  have hwn : #Q ≤ Fintype.card W := card_le_univ Q
  obtain ⟨w, hw⟩ : ∃ w, #Q = w := ⟨_, rfl⟩
  rw [hw] at hQmax hwr hw1 hwn
  obtain ⟨t, ht⟩ : ∃ t, Fintype.card W = t + w := ⟨Fintype.card W - w, by omega⟩
  have hnR : (Fintype.card W : ℝ) = t + w := by rw [ht]; push_cast; ring
  have hQc : #Qᶜ = t := by rw [card_compl]; omega
  -- the certificate at the graph point
  have h54R : (5 : ℝ) * s ≤ 4 * Fintype.card W := by exact_mod_cast h54
  have h3R : (Fintype.card W : ℝ) ≤ 3 * s := by exact_mod_cast h3
  have hwrR : (w : ℝ) ≤ s := by exact_mod_cast hwr.le
  obtain ⟨L, -, -, hmem, hpa, hl, hF, hC⟩ := hcert (((t : ℝ) + w) / s) ((w : ℝ) / s) (1 / s)
    (by rw [le_div_iff₀ hs0]; linarith) (by rw [div_le_iff₀ hs0]; linarith) (by positivity)
    (by rw [div_le_one hs0]; exact hwrR) (by positivity)
    (one_div_le_one_div_of_le (by norm_num) hsR)
  -- the edge primitive `m ≥ s² μ`
  have hmem' : L.1.Mem ((Fintype.card W : ℝ) / s) ((w : ℝ) / s) (1 / s) := by
    rw [hnR]; exact hmem
  have hce := clique_edge hcrit hQmax hw1 hwr h3 (3 * (s : ℤ) - Fintype.card W) rfl
  have hD : ((s : ℤ) - 1) * Fintype.card W ≤ 2 * #H.edgeFinset := by
    have := hcrit.card_edges
    zify [show 1 ≤ s by omega] at this
    convert this using 2
  have hmu : (s : ℝ) ^ 2 * mu L.2.tag (((t : ℝ) + w) / s) ((w : ℝ) / s) (1 / s) ≤
      #H.edgeFinset := by
    have := mu_le L.1 L.2.tag (Fintype.card W) s w #H.edgeFinset (by omega) hpa hmem' hD
      (by convert gallai_edge' hcrit using 2) (by convert hce.2.1 using 2)
      (fun h => by convert hce.2.2.1 h using 2) (fun h => by convert hce.2.2.2 h using 2)
    rw [hnR] at this
    exact this
  cases hk : L.2.kind with
  | F =>
    -- ordinary sample
    obtain ⟨hp4, hpn⟩ := legal_F L.1 L.2 hk (Fintype.card W) s (by omega) hl _ _ (by rw [hnR]) hmem
    have hp4R : (4 : ℝ) ≤ L.2.p := by exact_mod_cast hp4
    have hp2 : (L.2.p : ℝ) - 2 ≠ 0 := by
      have : (0 : ℝ) < (L.2.p : ℝ) - 2 := by linarith
      exact this.ne'
    have samp := sampling_lemma H (s := L.2.p) hp4 hpn 5
      ((bkFloor 203 9 L.2.p : ℝ) / ((L.2.p : ℝ) - 2)) (fun S hS => by
        have hc : Fintype.card ↥(S : Set W) = L.2.p := by rw [← hS]; exact card_coe_finset S
        have h := hBK (S : Set W) (by omega) (H.induce (S : Set W))
        rw [hc] at h
        rw [div_mul_cancel₀ _ hp2]
        convert bk_floor L.2.p _ _ (by omega) h using 3)
    rw [hnR] at samp
    exact ordinary_real ((t : ℝ) + w) s (#H.edgeFinset) (CrossingNumber H) _ L.2.p
      (bkFloor 203 9 L.2.p) hp4 (by rw [← hnR]; exact_mod_cast (show 4 ≤ Fintype.card W by omega))
      hs0 hmu samp hcrR (hF hk)
  | C =>
    -- maximum-clique sample
    obtain ⟨hu4, hut, hv4, hvw, hw7, hf1, hf2⟩ := legal_C L.1 L.2 hk t w s (by omega) hl hmem
    obtain ⟨j, hidx, hpos⟩ := hC hk
    have hj := index_graph L.2.p L.2.q j t w s hs0 hidx
    have hj' : j = 2 ∨ j = 3 ∨ j = 4 := by
      rcases hj with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> omega
    have hjmax := index_max hu4 hut hv4 hvw hf1 j hj
    obtain ⟨c, hcsum, hc0, hsampl⟩ := clique_sampling H Q hu4 hv4
      (bkFloor 203 9 (L.2.p + L.2.q) : ℝ) (fun A hA B hB => by
        rw [mem_powersetCard] at hA hB
        have hAB : Disjoint A B := by
          rw [disjoint_left]; intro x hxA hxB
          exact (mem_compl.mp (hA.1 hxA)) (hB.1 hxB)
        have hcard : Fintype.card ↥((A ∪ B : Finset W) : Set W) = L.2.p + L.2.q := by
          rw [card_coe_finset, card_union_of_disjoint hAB, hA.2, hB.2]
        have h := hBK _ (by omega) (H.induce ((A ∪ B : Finset W) : Set W))
        rw [hcard] at h
        convert bk_floor (L.2.p + L.2.q) _ _ (by omega) h using 3)
    rw [hQc, hw] at hsampl
    -- edge counts by type
    have ha0 := edges_in_clique H Q hQ
    rw [hw] at ha0
    have hsplit := edge_split H Q
    have hout := out_deg H Q (s - 1) (fun x => hcrit.le_degree x)
    rw [hQc] at hout
    have ha0R : ((#(H.edgeFinset.filter fun e => #(e.toFinset ∩ Qᶜ) = 0) : ℕ) : ℝ) =
        (w : ℝ) * ((w : ℝ) - 1) / 2 := by
      rw [ha0, Nat.cast_choose_two]
    have hmR : (s : ℝ) ^ 2 * mu L.2.tag (((t : ℝ) + w) / s) ((w : ℝ) / s) (1 / s) ≤
        ((#(H.edgeFinset.filter fun e => #(e.toFinset ∩ Qᶜ) = 0) : ℕ) : ℝ) +
          ((#(H.edgeFinset.filter fun e => #(e.toFinset ∩ Qᶜ) = 1) : ℕ) : ℝ) +
          ((#(H.edgeFinset.filter fun e => #(e.toFinset ∩ Qᶜ) = 2) : ℕ) : ℝ) := by
      have : ((#(H.edgeFinset.filter fun e => #(e.toFinset ∩ Qᶜ) = 0) +
          #(H.edgeFinset.filter fun e => #(e.toFinset ∩ Qᶜ) = 1) +
          #(H.edgeFinset.filter fun e => #(e.toFinset ∩ Qᶜ) = 2) : ℕ) : ℝ) =
          (#H.edgeFinset : ℝ) := by rw [hsplit]
      push_cast at this
      linarith
    have hSR : (t : ℝ) * ((s : ℝ) - 1) ≤
        ((#(H.edgeFinset.filter fun e => #(e.toFinset ∩ Qᶜ) = 1) : ℕ) : ℝ) +
          2 * ((#(H.edgeFinset.filter fun e => #(e.toFinset ∩ Qᶜ) = 2) : ℕ) : ℝ) := by
      have : ((t * (s - 1) : ℕ) : ℝ) ≤
          ((#(H.edgeFinset.filter fun e => #(e.toFinset ∩ Qᶜ) = 1) +
            2 * #(H.edgeFinset.filter fun e => #(e.toFinset ∩ Qᶜ) = 2) : ℕ) : ℝ) := by
        exact_mod_cast hout
      push_cast [Nat.cast_sub (show 1 ≤ s by omega)] at this
      exact this
    -- `c₀ ≥ cr(H[Q]) = cr(K_w) ≥ C_w`
    have hcsumR : ∑ i ∈ range 5, (c i : ℝ) = CrossingNumber H := by exact_mod_cast hcsum
    have hQne : Nonempty ↥(Q : Set W) := by
      obtain ⟨x, hx⟩ := card_pos.mp (show 0 < #Q by omega)
      exact ⟨⟨x, hx⟩⟩
    have hQcard : Fintype.card ↥(Q : Set W) = w := by rw [card_coe_finset, hw]
    have hcq := AlbertsonK.cq_bound (V := ↥(Q : Set W)) (by rw [hQcard]; omega)
    rw [hQcard] at hcq
    have hc0R : Cw w ≤ (c 0 : ℝ) := by
      unfold Cw
      refine hcq.trans ?_
      have key := fun i => (le_of_eq (cn_eq (induce_eq_top_of_clique H Q hQ).symm i _)).trans hc0
      exact_mod_cast key _
    obtain ⟨a, ha⟩ : ∃ a : ℕ → ℕ,
        ∀ k, #(H.edgeFinset.filter fun e => #(e.toFinset ∩ Qᶜ) = k) = a k := ⟨_, fun _ => rfl⟩
    simp only [ha] at ha0R hmR hSR hsampl
    have hsamp := clique_avg t w L.2.p L.2.q s (mu L.2.tag (((t : ℝ) + w) / s) ((w : ℝ) / s) (1 / s))
      (bkFloor 203 9 (L.2.p + L.2.q) : ℝ) (CrossingNumber H) a c j
      hu4 hut hv4 hvw hf1 hf2 ha0R hmR hSR hcsumR hc0R hjmax hsampl
    exact clique_real t w L.2.p L.2.q (bkFloor 203 9 (L.2.p + L.2.q)) s _ j hj' hs0
      (hu4.trans hut) hw7 (CrossingNumber H) hsamp hcrR hpos

end AlbertsonA

#print axioms AlbertsonA.boundedGlue
