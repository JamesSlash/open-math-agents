/-
# Near range (Sadhu, Prop. 4.4): `NearGlue` proved

Let `H` be `s`-critical on `n = s + c` vertices, `s ≥ 19`, `c ≥ 6`, `4n < 5s` (so `s ≥ 4c + 1`).

* **Main case** (outside the rectangle `s ≤ 5c`, `s ≤ 45`): the reserved routing
  (`AlbertsonComb.reserved_routing`, Sadhu L4.3) gives a weak immersion of `K_s` whose path
  union `P` is edge-disjoint from a complete bipartite `R = K_{c,b}` (non-branch vertices ×
  reserve), both inside `H`. Smoothing (L4.4, `AlbertsonK.smoothing`):
  `4 cr(K_s) ≤ 4 cr(P) + (2s+5c−4)⌊c(c+1)/4⌋`; superadditivity `cr(P) + cr(R) ≤ cr(H)`;
  Kleitman's bound (L2.7) `cr(R) ≥ c(c−1)/5 ⌊b/2⌋⌊(b−1)/2⌋`; `near_arith` closes it.
* **Residual case** (`s ≤ 5c`, `s ≤ 45`, which contains Sadhu's 19 residual pairs): if
  `cr(H) < cr(K_s) ≤ Z(s)` (Harary–Hill), the 12-vertex sampling bound (L2.3 with BK 4(b),
  rounded to `5m − 225` on 12 vertices), Gallai's edge bound and the certificate
  `J(n/s, 1/s) > 0` contradict each other (`near_real`).

Compared with `Defs.NearGlue` as first stated, the residual case needs the Harary–Hill upper
bound; it is added as a premise (`albertson_of` already assumes it).
-/
import AlbertsonA.Large
import AlbertsonA.NearAlg

open OMA.S_opg_crossing_numbers_and_coloring OMA.AlbertsonRegression AlbertsonComb
open OMA.AlbertsonFoundations.Sampling AlbertsonCert

namespace AlbertsonA

/-- Consecutive vertices of a chain are adjacent: the route edges are graph edges. -/
lemma ledges_sub_edgeSet {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} :
    ∀ l : List V, l.IsChain G.Adj → ∀ e ∈ ledges l, e ∈ G.edgeSet
  | a :: b :: l, h, e, he => by
    rw [List.isChain_cons_cons] at h
    simp only [ledges, List.mem_cons] at he
    rcases he with rfl | he
    · exact h.1
    · exact ledges_sub_edgeSet (b :: l) h.2 e he
  | [], _, e, he => by simp [ledges] at he
  | [_], _, e, he => by simp [ledges] at he

section
variable {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} {r c b : ℕ}

/-- The path union of a reserved immersion lies in `H`. -/
lemma pathGraph_le (I : ReservedImmersion H r c b) : I.pathGraph ≤ H := by
  intro u v huv
  simp only [ReservedImmersion.pathGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_setOf_eq] at huv
  obtain ⟨⟨e, he, hs⟩, -⟩ := huv
  exact ledges_sub_edgeSet _ (I.walk e he) _ hs

/-- The reserve `K_{c,b}` (non-branch vertices × `B`) lies in `H`. -/
lemma reserve_le (I : ReservedImmersion H r c b) : bip I.brᶜ I.B ≤ H := by
  intro u v huv
  rw [bip_adj] at huv
  obtain ⟨-, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩ := huv
  · exact I.reserve_adj u (Finset.mem_compl.mp hu) v hv
  · exact (I.reserve_adj v (Finset.mem_compl.mp hv) u hu).symm

/-- The routes avoid every reserve edge. -/
lemma pathGraph_disjoint (I : ReservedImmersion H r c b) :
    Disjoint I.pathGraph.edgeSet (bip I.brᶜ I.B).edgeSet := by
  rw [Set.disjoint_left]
  intro x
  refine Sym2.ind (fun u v => ?_) x
  intro hx hx'
  rw [SimpleGraph.mem_edgeSet] at hx hx'
  simp only [ReservedImmersion.pathGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_setOf_eq] at hx
  obtain ⟨⟨e, he, hs⟩, -⟩ := hx
  rw [bip_adj] at hx'
  obtain ⟨-, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩ := hx'
  · exact I.reserve e he u (Finset.mem_compl.mp hu) v hv hs
  · exact I.reserve e he v (Finset.mem_compl.mp hv) u hu (Sym2.eq_swap ▸ hs)

end

/-- **Near range** (Sadhu Prop. 4.4), for `c = n − s ≥ 6`. -/
theorem nearGlue : NearGlue := by
  intro hK hSm hBK hHH hcert W _ H s hcrit hsn
  obtain ⟨h19, h6, h45⟩ := hsn
  classical
  rw [AlbertsonK.crossingNumber_eq, AlbertsonK.crossingNumber_eq]
  suffices hsuff : CrossingNumber (⊤ : SimpleGraph (Fin s)) ≤ CrossingNumber H by
    exact_mod_cast hsuff
  obtain ⟨c, hc⟩ : ∃ c, Fintype.card W - s = c := ⟨_, rfl⟩
  have hn : Fintype.card W = s + c := by omega
  have hc6 : 6 ≤ c := by omega
  have hcs : 4 * c + 1 ≤ s := by omega
  haveI : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  by_cases hres : s ≤ 5 * c ∧ s ≤ 45
  · -- residual rectangle: sampling + `J > 0`
    by_contra hlt
    rw [not_le] at hlt
    have hKZ : CrossingNumber (⊤ : SimpleGraph (Fin s)) ≤ Zr s := by
      have := hHH s
      rw [AlbertsonK.crossingNumber_eq] at this
      exact_mod_cast this
    have hsR : (25 : ℝ) ≤ s := by exact_mod_cast (show 25 ≤ s by omega)
    have hcrR : (CrossingNumber H : ℝ) ≤ (s : ℝ) ^ 4 * target (1 / s) := by
      rw [target_scale _ (by positivity)]
      have := Zr_le s (by omega)
      have : (CrossingNumber H : ℝ) + 1 ≤ Zr s := by exact_mod_cast hlt.trans_le hKZ
      linarith
    have samp := sampling_lemma H (s := 12) (by norm_num) (by omega) 5 (45 / 2) (fun T hT => by
      have hc12 : Fintype.card (T : Set W) = 12 := by
        rw [← hT]; first | simp | exact (Fintype.card_coe T).trans rfl | convert Fintype.card_coe T
      have h := hBK (T : Set W) (by omega) (H.induce (T : Set W))
      rw [hc12] at h
      exact bk12_int _ _ (by convert h using 3))
    have hg := gallai_edge' hcrit
    set n : ℝ := (Fintype.card W : ℝ) with hnR
    have hn' : n = s + c := by rw [hnR, hn]; push_cast; ring
    have hm : (s : ℝ) ^ 2 * mu .G (n / s) 0 (1 / s) ≤ (H.edgeFinset.card : ℝ) := by
      rw [muG_scale n s (by positivity)]
      have hgR : ((s : ℝ) - 1) * n + (n - s) * (2 * s - n) - 2 ≤ 2 * (H.edgeFinset.card : ℝ) := by
        have : (((s : ℤ) - 1) * Fintype.card W + ((Fintype.card W : ℤ) - s) *
            (2 * s - Fintype.card W) - 2 : ℤ) ≤ 2 * (H.edgeFinset.card : ℤ) := by
          convert hg using 3
        have := (Int.cast_le (R := ℝ)).mpr this
        push_cast at this
        exact this
      nlinarith
    have hcR : (6 : ℝ) ≤ c := by exact_mod_cast hc6
    have hJ := hcert (n / s) (1 / s)
      (by rw [le_div_iff₀ (by positivity), hn']
          have : (s : ℝ) ≤ 5 * c := by exact_mod_cast hres.1
          linarith)
      (by rw [div_le_iff₀ (by positivity), hnR]
          have : (4 * Fintype.card W : ℝ) < 5 * s := by exact_mod_cast h45
          linarith)
      (by rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          have : (s : ℝ) ≤ 45 := by exact_mod_cast hres.2
          linarith)
      (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
    exact near_real n s ((12 : ℕ) : ℝ) (H.edgeFinset.card : ℝ) (CrossingNumber H) (by norm_num)
      (by rw [hn']; linarith) (by positivity) hm samp hcrR hJ
  · -- main case: reserved routing, smoothing, superadditivity, Kleitman
    obtain ⟨I⟩ := reserved_routing hcrit (G := H) (by omega) (by omega)
    rw [hc] at I
    have hS := hSm W H s c _ (by omega) I
    simp only at hS
    have hsup := AlbertsonK.cr_superadd H I.pathGraph (bip I.brᶜ I.B) (pathGraph_le I)
      (reserve_le I) (pathGraph_disjoint I)
    have hdisj : Disjoint I.brᶜ I.B :=
      Finset.disjoint_left.mpr fun x hx hxB => Finset.mem_compl.mp hx (I.B_sub hxB)
    have hk := AlbertsonK.kct_bound I.brᶜ I.B hdisj (by rw [I.card_W]; omega)
    rw [I.card_W, I.card_B] at hk
    have harith := near_arith c s hc6 hcs hres
    have hS' : (4 * CrossingNumber (⊤ : SimpleGraph (Fin s)) : ℝ) ≤
        4 * (CrossingNumber I.pathGraph : ℝ) +
          (((2 * s + 5 * c - 4) * (c * (c + 1) / 4) : ℕ) : ℝ) := by
      have : 4 * CrossingNumber (⊤ : SimpleGraph (Fin s)) ≤ 4 * CrossingNumber I.pathGraph +
          (2 * s + 5 * c - 4) * (c * (c + 1) / 4) := by convert hS using 3
      exact_mod_cast this
    have hsup' : (CrossingNumber I.pathGraph : ℝ) + (CrossingNumber (bip I.brᶜ I.B) : ℝ) ≤
        CrossingNumber H := by
      have : CrossingNumber I.pathGraph + CrossingNumber (bip I.brᶜ I.B) ≤ CrossingNumber H := by
        convert hsup using 2
      exact_mod_cast this
    have hk' : (c : ℝ) * ((c : ℝ) - 1) / 5 * (((s - (c + 1) - 3 * (c + 1) / 2) / 2 : ℕ) : ℝ) *
        ((((s - (c + 1) - 3 * (c + 1) / 2) - 1) / 2 : ℕ) : ℝ) ≤
          (CrossingNumber (bip I.brᶜ I.B) : ℝ) := by
      convert hk using 2
    have : (CrossingNumber (⊤ : SimpleGraph (Fin s)) : ℝ) ≤ CrossingNumber H := by linarith
    exact_mod_cast this

end AlbertsonA

#print axioms AlbertsonA.nearGlue
