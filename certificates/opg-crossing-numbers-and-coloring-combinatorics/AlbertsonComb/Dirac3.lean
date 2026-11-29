/-
# Dirac's excess theorem (G. A. Dirac, Proc. LMS 1957)

If `k ≥ 4` and `G` is `k`-critical on `n > k` vertices, then `2m ≥ (k-1)n + k - 3`.
Proof of W. Deuber, A. Kostochka and H. Sachs, following A. Kostochka's lecture notes
"Sparse color-critical graphs" (2016), Theorem 3 (minimal counterexample, claims (5)–(8),
Cases 1 and 2).
-/
import AlbertsonComb.Dirac2

open Finset

set_option linter.unusedSectionVars false

namespace AlbertsonComb

universe u

lemma dks_case1_arith (k a b s ey ez : ℤ) (A1 : a + s + 1 ≤ ey + k) (A2 : k ≤ ez + s + 2)
    (A3 : a + b + 1 = k) (hsa : s ≤ a) (hb : 1 ≤ b)
    (A5 : ey + b * ez + 4 ≤ k) : False := by
  have h1 : b * (k - s - 2) ≤ b * ez := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h2 : 0 ≤ (b - 1) * (a - s) := mul_nonneg (by linarith) (by linarith)
  have h3 : 0 ≤ (b - 1) * (b - 2) := by
    rcases le_or_gt b 1 with hb1 | hb1
    · have : b = 1 := by linarith
      subst this; norm_num
    · exact mul_nonneg (by linarith) (by linarith)
  nlinarith

lemma dks_case2_arith (k j : ℤ) (h2 : 2 ≤ j) (h3 : j ≤ k - 3) (E : (k - 2 - j) * j ≤ k - 4) :
    False := by
  have : 0 ≤ (j - 1) * (k - 3 - j) := mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- **Dirac's theorem**, degree-sum form, by strong induction on the order. -/
theorem dirac_aux {k : ℕ} (hk : 4 ≤ k) : ∀ (n : ℕ) (V : Type u) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], Fintype.card V = n → IsCritical G k → k < n →
    (k - 1) * n + (k - 3) ≤ ∑ v, G.degree v := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro V _ _ G _ hn h hkn
  classical
  have ih : ∀ (W : Type u) [Fintype W] [DecidableEq W] (G' : SimpleGraph W) [DecidableRel G'.Adj],
      Fintype.card W < Fintype.card V → IsCritical G' k → k < Fintype.card W →
      (k - 1) * Fintype.card W + (k - 3) ≤ ∑ w, G'.degree w :=
    fun W _ _ G' _ hW h' hk' => IH _ (hn ▸ hW) W G' rfl h' hk'
  subst hn
  by_contra hcon
  push Not at hcon
  have hlo : ∀ v, k - 1 ≤ G.degree v := fun v => h.le_degree v
  let e : V → ℕ := fun v => G.degree v - (k - 1)
  have hde : ∀ v, G.degree v = e v + (k - 1) := fun v => by have := hlo v; simp only [e]; omega
  have hsum_e : ∑ v, G.degree v = (k - 1) * Fintype.card V + ∑ v, e v := by
    rw [mul_comm, ← card_univ, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    exact sum_congr rfl (fun v _ => by rw [hde v, add_comm])
  have hE : ∑ v, e v ≤ k - 4 := by omega
  have hsub : ∀ X : Finset V, ∑ v ∈ X, e v ≤ k - 4 := fun X =>
    (sum_le_sum_of_subset (subset_univ X)).trans hE
  -- no `K_k`
  have noKk : ∀ Q : Finset V, G.IsClique (Q : Set V) → Q.card < k := by
    intro Q hQ
    by_contra hge
    push Not at hge
    obtain ⟨Q', hQ', hQ'k⟩ := exists_subset_card_eq hge
    have := h.clique_eq_univ Q' (hQ.subset (by exact_mod_cast hQ')) hQ'k.ge
    rw [this, card_univ] at hQ'k
    omega
  -- claim (7)
  have claim7 : ∀ x y z, G.degree x = k - 1 → G.Adj x y → G.Adj x z → y ≠ z → ¬ G.Adj y z →
      ∃ P : Finset V, y ∈ P ∧ z ∈ P ∧ x ∉ P ∧ P.card = k + 1 ∧
      (∀ x ∈ P, x ≠ y → x ≠ z → ∀ w, G.Adj x w → w ∉ P → k ≤ G.degree x) ∧
      G.IsClique (((P.erase y).erase z : Finset V) : Set V) ∧
      ∀ a ∈ (P.erase y).erase z, G.Adj a y ∨ G.Adj a z := by
    intro x y z hx hxy hxz hyz hn
    obtain ⟨P, hyP, hzP, hPk, hineq, h5, h5b, h7⟩ := glue_package h hyz hn ih
    have hxP : x ∉ P := fun hxP => by
      have := h5 x hxP hxy.ne hxz.ne hxy hxz
      omega
    have hPeq : P.card = k + 1 := by
      by_contra hne
      have hbig : k + 1 < P.card := by omega
      rw [if_pos hbig] at hineq
      have hcut := h.cut_ge Pᶜ ⟨x, by simpa using hxP⟩ ⟨y, by simpa using hyP⟩
      have hc1 : univ.filter (· ∉ Pᶜ) = P := by ext; simp
      have hc2 : ∀ v, G.neighborFinset v ∩ Pᶜ = (G.neighborFinset v).filter (· ∉ P) := fun v => by
        ext; simp
      rw [hc1] at hcut
      simp only [hc2] at hcut
      have hU : (k - 1) * Pᶜ.card ≤ ∑ v ∈ Pᶜ, G.degree v := by
        rw [mul_comm, ← smul_eq_mul]; exact card_nsmul_le_sum _ _ _ (fun v _ => hlo v)
      have hn' : Pᶜ.card + P.card = Fintype.card V := by
        rw [card_compl]; have := card_le_univ P; omega
      have : (k - 1) * Fintype.card V = (k - 1) * Pᶜ.card + (k - 1) * P.card := by
        rw [← hn', mul_add]
      omega
    exact ⟨P, hyP, hzP, hxP, hPeq, h5b, (h7 hPeq).1, (h7 hPeq).2⟩
  -- a low vertex and a `(k-1)`-clique
  obtain ⟨v0, hv0⟩ : ∃ v, G.degree v = k - 1 := by
    by_contra hno
    push Not at hno
    have h1 : ∀ v, 1 ≤ e v := fun v => by have := hlo v; have := hno v; simp only [e]; omega
    have : Fintype.card V ≤ ∑ v, e v := by
      have := card_nsmul_le_sum univ e 1 (fun v _ => h1 v)
      simpa using this
    omega
  obtain ⟨y0, hy0, z0, hz0, hyz0, hn0⟩ : ∃ y ∈ G.neighborFinset v0, ∃ z ∈ G.neighborFinset v0,
      y ≠ z ∧ ¬ G.Adj y z := by
    by_contra hall
    push Not at hall
    have hQ : G.IsClique ((insert v0 (G.neighborFinset v0) : Finset V) : Set V) := by
      intro a ha b hb hab
      simp only [coe_insert, Set.mem_insert_iff, mem_coe] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact absurd rfl hab
      · exact (G.mem_neighborFinset _ _).mp hb
      · exact ((G.mem_neighborFinset _ _).mp ha).symm
      · exact hall a ha b hb hab
    have := noKk _ hQ
    rw [card_insert_of_notMem (by simp), G.card_neighborFinset_eq_degree, hv0] at this
    omega
  obtain ⟨P0, hy0P, hz0P, -, hP0k, -, hS0, -⟩ := claim7 v0 y0 z0 hv0
    ((G.mem_neighborFinset _ _).mp hy0) ((G.mem_neighborFinset _ _).mp hz0) hyz0 hn0
  have hcardS : ∀ (P : Finset V) (y z : V), y ∈ P → z ∈ P → y ≠ z → P.card = k + 1 →
      ((P.erase y).erase z).card = k - 1 := by
    intro P y z hy hz hyz hP
    rw [card_erase_of_mem (mem_erase.mpr ⟨hyz.symm, hz⟩), card_erase_of_mem hy, hP]
    omega
  -- every `(k-1)`-clique has at least three low vertices
  have lowW : ∀ W : Finset V, W.card = k - 1 → 3 ≤ (W.filter (fun x => G.degree x = k - 1)).card := by
    intro W hW
    have hh := card_filter_add_card_filter_not (s := W) (fun x => G.degree x = k - 1)
    have h1 : (W.filter (fun x => ¬ G.degree x = k - 1)).card ≤
        ∑ v ∈ W.filter (fun x => ¬ G.degree x = k - 1), e v := by
      have := card_nsmul_le_sum (W.filter (fun x => ¬ G.degree x = k - 1)) e 1 (fun v hv => by
        have := hlo v; have := (mem_filter.mp hv).2; simp only [e]; omega)
      simpa using this
    have h2 := hsub (W.filter (fun x => ¬ G.degree x = k - 1))
    omega
  -- the unique outside neighbour of a low vertex of a `(k-1)`-clique
  have outside : ∀ (W : Finset V) (x : V), G.IsClique (W : Set V) → W.card = k - 1 → x ∈ W →
      G.degree x = k - 1 → ∃ y, G.neighborFinset x \ W = {y} := by
    intro W x hW hWc hx hxd
    have hi : G.neighborFinset x ∩ W = W.erase x := by
      ext u
      simp only [mem_inter, mem_erase, SimpleGraph.mem_neighborFinset]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1.ne.symm, h2⟩, fun ⟨h1, h2⟩ => ⟨hW hx h2 (Ne.symm h1), h2⟩⟩
    have := card_sdiff_add_card_inter (G.neighborFinset x) W
    rw [hi, card_erase_of_mem hx, G.card_neighborFinset_eq_degree, hxd, hWc] at this
    exact card_eq_one.mp (by have := h.1; omega)
  -- configurations and the maximal one
  let val : Finset V × V → ℕ := fun c =>
    ∑ y ∈ G.neighborFinset c.2 \ c.1, (c.1.filter (G.Adj y)).card
  let Cfg : Finset (Finset V × V) := (univ ×ˢ univ).filter (fun c =>
    G.IsClique (c.1 : Set V) ∧ c.1.card = k - 1 ∧ c.2 ∈ c.1 ∧ G.degree c.2 = k - 1)
  have memCfg : ∀ c, c ∈ Cfg ↔ G.IsClique (c.1 : Set V) ∧ c.1.card = k - 1 ∧ c.2 ∈ c.1 ∧
      G.degree c.2 = k - 1 := fun c => by simp [Cfg]
  have hval : ∀ (W : Finset V) (x y : V), G.neighborFinset x \ W = {y} →
      val (W, x) = (W.filter (G.Adj y)).card := by
    intro W x y hy
    simp only [val, hy, sum_singleton]
  have hCne : Cfg.Nonempty := by
    obtain ⟨x, hx⟩ := card_pos.mp (lt_of_lt_of_le (by norm_num) (lowW _
      (hcardS P0 y0 z0 hy0P hz0P hyz0 hP0k)))
    obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
    exact ⟨((P0.erase y0).erase z0, x), (memCfg _).mpr ⟨hS0, hcardS P0 y0 z0 hy0P hz0P hyz0 hP0k,
      hx1, hx2⟩⟩
  obtain ⟨⟨W, x1⟩, hc, hmax⟩ := Cfg.exists_max_image val hCne
  obtain ⟨hW, hWc, hx1W, hx1d⟩ := (memCfg _).mp hc
  obtain ⟨y1, hy1⟩ := outside W x1 hW hWc hx1W hx1d
  have hy1m : y1 ∈ G.neighborFinset x1 \ W := by rw [hy1]; exact mem_singleton_self _
  have hx1y1 : G.Adj x1 y1 := (G.mem_neighborFinset _ _).mp (mem_sdiff.mp hy1m).1
  have hy1W : y1 ∉ W := (mem_sdiff.mp hy1m).2
  have hvalc : val (W, x1) = (W.filter (G.Adj y1)).card := hval W x1 y1 hy1
  -- `W₁'` is nonempty
  have hW1' : (W.filter (fun w => ¬ G.Adj y1 w)).Nonempty := by
    by_contra hem
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hem
    push Not at hem
    have hQ : G.IsClique ((insert y1 W : Finset V) : Set V) := by
      rw [coe_insert]
      exact hW.insert (fun b hb _ => hem hb)
    have := noKk _ hQ
    rw [card_insert_of_notMem hy1W, hWc] at this
    omega
  obtain ⟨z1, hz1, hzmin⟩ := (W.filter (fun w => ¬ G.Adj y1 w)).exists_min_image (fun v => G.degree v) hW1'
  obtain ⟨hz1W, hy1z1⟩ := mem_filter.mp hz1
  have hx1z1 : x1 ≠ z1 := by rintro rfl; exact hy1z1 hx1y1.symm
  have hyz1 : y1 ≠ z1 := by rintro rfl; exact hy1W hz1W
  obtain ⟨P, hy1P, hz1P, hx1P, hPk, h5b, hS, hSadj⟩ := claim7 x1 y1 z1 hx1d hx1y1
    (hW hx1W hz1W hx1z1) hyz1 hy1z1
  set S := (P.erase y1).erase z1 with hSdef
  have hSc : S.card = k - 1 := hcardS P y1 z1 hy1P hz1P hyz1 hPk
  have memS : ∀ u, u ∈ S ↔ u ∈ P ∧ u ≠ y1 ∧ u ≠ z1 := fun u => by
    simp only [hSdef, mem_erase]; tauto
  -- a second low vertex `x₂ ∈ W` outside `P`
  obtain ⟨x2, hx2⟩ : (((W.filter (fun x => G.degree x = k - 1)).erase x1).erase z1).Nonempty := by
    rw [← card_pos]
    have := lowW W hWc
    have h1 := pred_card_le_card_erase (s := W.filter (fun x => G.degree x = k - 1)) (a := x1)
    have h2 := pred_card_le_card_erase (s := (W.filter (fun x => G.degree x = k - 1)).erase x1)
      (a := z1)
    omega
  simp only [mem_erase, mem_filter] at hx2
  obtain ⟨hx2z1, hx2x1, hx2W, hx2d⟩ := hx2
  have hx2P : x2 ∉ P := by
    intro hx2P
    have := h5b x2 hx2P (fun e => hy1W (e ▸ hx2W)) hx2z1 x1 (hW hx2W hx1W hx2x1) hx1P
    omega
  -- `U ∩ W`
  set j := (W.filter (· ∉ P)).card with hj
  have hj2 : 2 ≤ j := by
    have hsub2 : ({x1, x2} : Finset V) ⊆ W.filter (· ∉ P) := by
      intro u hu
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact mem_filter.mpr ⟨hx1W, hx1P⟩
      · exact mem_filter.mpr ⟨hx2W, hx2P⟩
    have := card_le_card hsub2
    rwa [card_pair (Ne.symm hx2x1)] at this
  have hWP := card_filter_add_card_filter_not (s := W) (· ∈ P)
  have hz1WP : z1 ∈ W.filter (· ∈ P) := mem_filter.mpr ⟨hz1W, hz1P⟩
  have hjk : j ≤ k - 2 := by
    have := card_pos.mpr ⟨z1, hz1WP⟩
    simp only [hj] at *
    omega
  -- `S ∩ W = (W ∩ P) - z₁`
  have hSW : S ∩ W = (W.filter (· ∈ P)).erase z1 := by
    ext u
    simp only [mem_inter, memS, mem_erase, mem_filter]
    constructor
    · rintro ⟨⟨h1, -, h3⟩, h4⟩; exact ⟨h3, h4, h1⟩
    · rintro ⟨h3, h4, h1⟩; exact ⟨⟨h1, fun e => hy1W (e ▸ h4), h3⟩, h4⟩
  have hSWc : (S ∩ W).card = k - 2 - j := by
    rw [hSW, card_erase_of_mem hz1WP]
    simp only [hj] at *
    omega
  rcases Nat.lt_or_ge j (k - 2) with hjlt | hjge
  · -- Case 2
    have hdeg : ∀ w ∈ S ∩ W, k - 1 + j ≤ G.degree w := by
      intro w hw
      obtain ⟨hwS, hwW⟩ := mem_inter.mp hw
      have hsubN : W.erase w ∪ S \ W ⊆ G.neighborFinset w := by
        intro u hu
        rw [SimpleGraph.mem_neighborFinset]
        rcases mem_union.mp hu with hu | hu
        · obtain ⟨hne, huW⟩ := mem_erase.mp hu
          exact hW hwW huW (Ne.symm hne)
        · obtain ⟨huS, huW⟩ := mem_sdiff.mp hu
          exact hS hwS huS (fun e => huW (e ▸ hwW))
      have hdisj : Disjoint (W.erase w) (S \ W) := by
        rw [disjoint_left]
        intro u hu hu'
        exact (mem_sdiff.mp hu').2 (mem_of_mem_erase hu)
      have h1 := card_le_card hsubN
      rw [card_union_eq_card_add_card.mpr hdisj, card_erase_of_mem hwW, hWc,
        G.card_neighborFinset_eq_degree] at h1
      have h2 := card_sdiff_add_card_inter S W
      omega
    have hsumE : (k - 2 - j) * j ≤ ∑ v ∈ S ∩ W, e v := by
      rw [← hSWc, ← smul_eq_mul]
      exact card_nsmul_le_sum _ _ _ (fun w hw => by have := hdeg w hw; simp only [e]; omega)
    have := hsub (S ∩ W)
    exact dks_case2_arith k j (by exact_mod_cast hj2) (by omega) (by
      have h3 : ((k - 2 - j : ℕ) : ℤ) = (k : ℤ) - 2 - j := by omega
      have h4 : ((k - 4 : ℕ) : ℤ) = (k : ℤ) - 4 := by omega
      have : ((k - 2 - j) * j : ℕ) ≤ (k - 4 : ℕ) := hsumE.trans this
      have : (((k - 2 - j) * j : ℕ) : ℤ) ≤ ((k - 4 : ℕ) : ℤ) := by exact_mod_cast this
      push_cast [h3, h4] at this ⊢
      linarith)
  · -- Case 1: `j = k - 2`, so `S ∩ W = ∅`
    have hSW0 : S ∩ W = ∅ := by
      rw [← card_eq_zero, hSWc]; omega
    have hSWd : ∀ u ∈ S, u ∉ W := fun u hu hu' => by
      have : u ∈ S ∩ W := mem_inter.mpr ⟨hu, hu'⟩
      rw [hSW0] at this; exact absurd this (notMem_empty _)
    set s := (S.filter (G.Adj y1)).card with hs
    clear_value s
    have hS2 := card_filter_add_card_filter_not (s := S) (G.Adj y1)
    -- degree of `z₁`
    have hz1deg : 2 * k ≤ G.degree z1 + s + 3 := by
      have hsubN : W.erase z1 ∪ S.filter (fun a => ¬ G.Adj y1 a) ⊆ G.neighborFinset z1 := by
        intro u hu
        rw [SimpleGraph.mem_neighborFinset]
        rcases mem_union.mp hu with hu | hu
        · obtain ⟨hne, huW⟩ := mem_erase.mp hu
          exact hW hz1W huW (Ne.symm hne)
        · obtain ⟨huS, huy⟩ := mem_filter.mp hu
          rcases hSadj u huS with h1 | h1
          · exact absurd h1.symm huy
          · exact h1.symm
      have hdisj : Disjoint (W.erase z1) (S.filter (fun a => ¬ G.Adj y1 a)) := by
        rw [disjoint_left]
        intro u hu hu'
        exact hSWd u (mem_filter.mp hu').1 (mem_of_mem_erase hu)
      have h1 := card_le_card hsubN
      rw [card_union_eq_card_add_card.mpr hdisj, card_erase_of_mem hz1W, hWc,
        G.card_neighborFinset_eq_degree] at h1
      omega
    have hz1S : z1 ∉ S := fun hz => ((memS z1).mp hz).2.2 rfl
    -- some vertex of `S'` is low
    obtain ⟨x0, hx0S', hx0d⟩ : ∃ x0 ∈ S.filter (G.Adj y1), G.degree x0 = k - 1 := by
      by_contra hno
      push Not at hno
      have h1 : s ≤ ∑ v ∈ S.filter (G.Adj y1), e v := by
        rw [hs]
        have := card_nsmul_le_sum (S.filter (G.Adj y1)) e 1 (fun v hv => by
          have := hlo v; have := hno v hv; simp only [e]; omega)
        simpa using this
      have hz1S' : z1 ∉ S.filter (G.Adj y1) := fun hz => hz1S (mem_filter.mp hz).1
      have h2 := hsub (insert z1 (S.filter (G.Adj y1)))
      rw [sum_insert hz1S'] at h2
      have h3 : e z1 + (k - 1) = G.degree z1 := (hde z1).symm
      omega
    obtain ⟨hx0S, hx0y⟩ := mem_filter.mp hx0S'
    -- `(S, x₀)` is a configuration with outside neighbour `y₁`
    have hy1S : y1 ∉ S := fun hy => ((memS y1).mp hy).2.1 rfl
    have hcS : (S, x0) ∈ Cfg := (memCfg _).mpr ⟨hS, hSc, hx0S, hx0d⟩
    obtain ⟨y', hy'⟩ := outside S x0 hS hSc hx0S hx0d
    have hy'1 : y' = y1 := by
      have : y1 ∈ G.neighborFinset x0 \ S :=
        mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr hx0y.symm, hy1S⟩
      rw [hy'] at this; exact (mem_singleton.mp this).symm
    have hsW1 : s ≤ (W.filter (G.Adj y1)).card := by
      have := hmax _ hcS
      rw [hval S x0 y' hy', hy'1, hvalc] at this
      rw [hs]; exact this
    have hs1 : 1 ≤ s := by rw [hs]; exact card_pos.mpr ⟨x0, hx0S'⟩
    have hW1c := card_filter_add_card_filter_not (s := W) (G.Adj y1)
    have hW1'c : 1 ≤ (W.filter (fun w => ¬ G.Adj y1 w)).card := card_pos.mpr hW1'
    -- degree of `y₁`
    have hy1deg : (W.filter (G.Adj y1)).card + s ≤ G.degree y1 := by
      have hsubN : W.filter (G.Adj y1) ∪ S.filter (G.Adj y1) ⊆ G.neighborFinset y1 := by
        intro u hu
        rw [SimpleGraph.mem_neighborFinset]
        rcases mem_union.mp hu with hu | hu
        · exact (mem_filter.mp hu).2
        · exact (mem_filter.mp hu).2
      have hdisj : Disjoint (W.filter (G.Adj y1)) (S.filter (G.Adj y1)) := by
        rw [disjoint_left]
        intro u hu hu'
        exact hSWd u (mem_filter.mp hu').1 (mem_filter.mp hu).1
      have h1 := card_le_card hsubN
      rw [card_union_eq_card_add_card.mpr hdisj, G.card_neighborFinset_eq_degree] at h1
      rw [hs]; exact h1
    -- the excess on `y₁` and `W₁'`
    have hy1W1' : y1 ∉ W.filter (fun w => ¬ G.Adj y1 w) := fun hy => hy1W (mem_filter.mp hy).1
    have h2 := hsub (insert y1 (W.filter (fun w => ¬ G.Adj y1 w)))
    rw [sum_insert hy1W1'] at h2
    have h3 : (W.filter (fun w => ¬ G.Adj y1 w)).card * e z1 ≤
        ∑ v ∈ W.filter (fun w => ¬ G.Adj y1 w), e v := by
      rw [← smul_eq_mul]
      exact card_nsmul_le_sum _ _ _ (fun w hw => by
        have := hzmin w hw; simp only [e]; omega)
    have hey := hde y1
    have hez := hde z1
    have A1n : (W.filter (G.Adj y1)).card + s + 1 ≤ e y1 + k :=
      (Nat.add_le_add_right hy1deg 1).trans (by rw [hey]; omega)
    have A2n : k ≤ e z1 + s + 2 := by omega
    have hWc' : W.card = k - 1 := hWc
    have A3n : (W.filter (G.Adj y1)).card + (W.filter (fun w => ¬ G.Adj y1 w)).card + 1 = k := by
      omega
    exact dks_case1_arith k (W.filter (G.Adj y1)).card (W.filter (fun w => ¬ G.Adj y1 w)).card s
      (e y1) (e z1) (by exact_mod_cast A1n) (by exact_mod_cast A2n) (by exact_mod_cast A3n)
      (by exact_mod_cast hsW1) (by exact_mod_cast hW1'c)
      (by have : e y1 + (W.filter (fun w => ¬ G.Adj y1 w)).card * e z1 + 4 ≤ k := by omega
          exact_mod_cast this)

/-- **Dirac's theorem** (1957). If `k ≥ 4` and `G` is `k`-critical with more than `k` vertices,
then `2m ≥ (k-1)n + k - 3`. -/
theorem dirac {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 4 ≤ k) (h : IsCritical G k) (hn : k < Fintype.card V) :
    (k - 1) * Fintype.card V + (k - 3) ≤ 2 * #G.edgeFinset := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  exact dirac_aux hk _ V G rfl h hn

end AlbertsonComb

#print axioms AlbertsonComb.dirac
