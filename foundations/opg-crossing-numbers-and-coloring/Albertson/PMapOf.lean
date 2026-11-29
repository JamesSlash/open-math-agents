import Albertson.PMap

/-!
# The plane map of a planarization

From the planarization `S` of a clean, good, `k`-planar drawing `D` (with Pegden's face data
`P`), build a `PMap` whose darts are the darts of `S.H`, whose owners are the edges of `G`, and
which satisfies `Euler`, `Faces3` and the local `k`-plane axioms.
-/

set_option linter.unusedSectionVars false

open Finset Classical Equiv
noncomputable section

universe u

namespace OMA.AlbertsonFoundations.Maps

open Discharge2 PieceTrack KPlanar

variable {V : Type u} [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
  {D : OrdinaryPolygonalDrawing G} (S : PState G D) (P : PlaneFaceData S.H S.DH)

/-- The dart reversal as a permutation. -/
def revP : Perm S.H.Dart := ⟨SimpleGraph.Dart.symm, SimpleGraph.Dart.symm,
  fun d => SimpleGraph.Dart.symm_symm d, fun d => SimpleGraph.Dart.symm_symm d⟩

/-- The rotation as a permutation. -/
def rotP : Perm S.H.Dart :=
  Equiv.ofBijective (nx S P) (Finite.injective_iff_bijective.mp fun _ _ h => nx_inj S P h)

/-- The plane map of a planarization. -/
abbrev toPMap : PMap.{u} where
  D := S.H.Dart
  W := S.W
  E := G.edgeFinset
  tail d := d.toProd.1
  rev := revP S
  rev_rev d := SimpleGraph.Dart.symm_symm d
  rev_ne d := SimpleGraph.Dart.symm_ne d
  rot := rotP S P
  tail_rot d := nx_fst S P d
  real w := w ∈ Set.range S.ι
  own := own' S P
  own_rev d := own_symm S P d

lemma toPMap_succ : (toPMap S P).succ = P.successor := by
  refine Equiv.ext fun d => ?_; exact (sc_eq S P d).symm

lemma toPMap_nfaces : (toPMap S P).nfaces = Fintype.card (OrbitCharge.Orbit S.H S.DH P) := by
  unfold PMap.nfaces
  exact Fintype.card_congr (Quotient.congr (Equiv.refl _) (fun a b => by
    show (toPMap S P).succ.SameCycle a b ↔ P.successor.SameCycle a b
    rw [toPMap_succ]))

lemma toPMap_euler (hD0 : S.DH.crossingSet.card = 0) (hconn : S.H.Connected)
    (hW : 3 ≤ Fintype.card S.W) (hm : 0 < S.H.edgeFinset.card) : (toPMap S P).Euler := by
  have hF := OrbitCharge.faces_le_orbits S.H S.DH hD0 P hconn hW hm
  have hE := ConnectedEulerFormula S.H S.DH hD0 P hconn
  have h2E := S.H.dart_card_eq_twice_card_edges
  rw [show ∀ inst, @SimpleGraph.edgeFinset S.W S.H inst = S.H.edgeFinset from
    fun _ => by congr; exact Subsingleton.elim _ _] at h2E
  unfold PMap.Euler
  rw [toPMap_nfaces]
  have e1 : Fintype.card (toPMap S P).W = Fintype.card S.W := rfl
  have e2 : Fintype.card (toPMap S P).D = Fintype.card S.H.Dart := rfl
  rw [e1, e2]
  letI : Fintype P.Face := P.faceFintype
  have hF' : (Fintype.card P.Face : ℤ) ≤ Fintype.card (OrbitCharge.Orbit S.H S.DH P) := by
    exact_mod_cast hF
  have h2E' : (Fintype.card S.H.Dart : ℤ) = 2 * S.H.edgeFinset.card := by exact_mod_cast h2E
  linarith

lemma toPMap_faces3 (hconn : S.H.Connected) (hW : 3 ≤ Fintype.card S.W) :
    (toPMap S P).Faces3 := by
  intro d
  have := orbit_ge3 S P hconn hW d
  rw [toPMap_succ]; exact this

lemma rotP_pow (z : S.W) (n : ℕ) (x : {d : S.H.Dart // d.toProd.1 = z}) :
    ((rotP S P) ^ n) x.1 = (((P.clockwiseNext z) ^ n) x).1 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, Perm.mul_apply, pow_succ, Perm.mul_apply]
    show (rotP S P ^ n) (nx S P x.1) = _
    rw [nx_val S P z x]
    exact ih _

lemma mem_dumOf {e : G.edgeFinset} {w : S.W} :
    w ∈ (toPMap S P).dumOf e ↔ IsD S w ∧ ∃ d : S.H.Dart, d.toProd.1 = w ∧ own' S P d = e := by
  unfold PMap.dumOf; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Iff.rfl

lemma dum_vp {e : G.edgeFinset} {w : S.W} (h : w ∈ (toPMap S P).dumOf e) :
    S.DH.vertexPlacement w ∈ edgeCrossings D e := by
  obtain ⟨hw, d, rfl, rfl⟩ := (mem_dumOf S P).mp h
  exact vp_mem_ec S d.toProd.1 hw (P.dartEdge d) (fst_mem S P d)

lemma real_dart_inj {d d' : S.H.Dart} (hr : d.toProd.1 ∈ Set.range S.ι)
    (ht : d.toProd.1 = d'.toProd.1) (ho : own' S P d = own' S P d') : d = d' := by
  obtain ⟨v, hv⟩ := hr
  have hv1 : S.ι v ∈ (P.dartEdge d).1 := by rw [hv]; exact fst_mem S P d
  have hv2 : S.ι v ∈ (P.dartEdge d').1 := by
    rw [hv]; have := fst_mem S P d'; rw [← ht] at this; exact this
  have he := S.real_inj v _ _ hv1 hv2 ho
  have he' : d.edge = d'.edge := by rw [← P.dartEdge_eq, ← P.dartEdge_eq, he]
  rcases (SimpleGraph.dart_edge_eq_iff d d').mp he' with h | h
  · exact h
  · exfalso
    have h1 : d.toProd.1 = d'.toProd.2 := by rw [h]; rfl
    rw [ht] at h1
    exact d'.fst_ne_snd h1

lemma card_inc (v : V) : (univ.filter fun e : G.edgeFinset => v ∈ e.1).card = G.degree v := by
  rw [← SimpleGraph.card_incidenceFinset_eq_degree]
  refine card_bij (fun e _ => e.1) ?_ ?_ ?_
  · intro e he
    simp only [mem_filter, mem_univ, true_and] at he
    rw [SimpleGraph.mem_incidenceFinset]
    exact ⟨SimpleGraph.mem_edgeFinset.mp e.2, he⟩
  · intro a _ b _ h; exact Subtype.ext h
  · intro x hx
    rw [SimpleGraph.mem_incidenceFinset] at hx
    exact ⟨⟨x, SimpleGraph.mem_edgeFinset.mpr hx.1⟩, by simpa using hx.2, rfl⟩

lemma exists_real_dart (v : V) (e : G.edgeFinset) (hv : v ∈ e.1) :
    ∃ d : S.H.Dart, d.toProd.1 = S.ι v ∧ own' S P d = e := by
  have hs := Finset.surj_on_of_inj_on_of_card_le
    (s := univ.filter fun d : S.H.Dart => d.toProd.1 = S.ι v)
    (t := univ.filter fun e : G.edgeFinset => v ∈ e.1)
    (fun d _ => own' S P d)
    (fun d hd => by
      simp only [mem_filter, mem_univ, true_and] at hd ⊢
      exact S.real_mem v _ (by rw [← hd]; exact fst_mem S P d))
    (fun a b ha hb h => by
      simp only [mem_filter, mem_univ, true_and] at ha hb
      exact real_dart_inj S P (by rw [ha]; exact ⟨v, rfl⟩) (by rw [ha, hb]) h)
    (by
      rw [card_inc]
      have := S.H.dart_fst_fiber_card_eq_degree (S.ι v)
      rw [S.deg_real] at this
      rw [← this])
    e (by simpa using hv)
  obtain ⟨d, hd, he⟩ := hs
  simp only [mem_filter, mem_univ, true_and] at hd
  exact ⟨d, hd, he.symm⟩

lemma toPMap_ends (e : G.edgeFinset) :
    (univ.filter fun d : S.H.Dart => d.toProd.1 ∈ Set.range S.ι ∧ own' S P d = e).card = 2 := by
  obtain ⟨x, hx⟩ := e
  induction x using Sym2.ind with
  | h u v =>
    have huv : u ≠ v := by
      have := SimpleGraph.mem_edgeFinset.mp hx
      exact (SimpleGraph.mem_edgeSet G).mp this |>.ne
    obtain ⟨du, hu1, hu2⟩ := exists_real_dart S P u ⟨_, hx⟩ (Sym2.mem_mk_left u v)
    obtain ⟨dv, hv1, hv2⟩ := exists_real_dart S P v ⟨_, hx⟩ (Sym2.mem_mk_right u v)
    have : (univ.filter fun d : S.H.Dart => d.toProd.1 ∈ Set.range S.ι ∧
        own' S P d = ⟨s(u, v), hx⟩) = {du, dv} := by
      ext d
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · rintro ⟨⟨w, hw⟩, ho⟩
        have hwm : w ∈ (own' S P d).1 := S.real_mem w _ (by rw [hw]; exact fst_mem S P d)
        rw [ho] at hwm
        rcases Sym2.mem_iff.mp hwm with rfl | rfl
        · left; exact real_dart_inj S P ⟨w, hw⟩ (by rw [← hw, hu1]) (by rw [ho, hu2])
        · right; exact real_dart_inj S P ⟨w, hw⟩ (by rw [← hw, hv1]) (by rw [ho, hv2])
      · rintro (rfl | rfl)
        · exact ⟨⟨u, hu1.symm⟩, hu2⟩
        · exact ⟨⟨v, hv1.symm⟩, hv2⟩
    rw [this, card_insert_of_notMem, card_singleton]
    rw [mem_singleton]
    intro h
    rw [h, hv1] at hu1
    exact huv (S.ι.injective hu1).symm

lemma toPMap_local {k : ℕ} (hcl : Clean.Clean D) (hg : PlanarizeGood.Good D) (hk : IsKPlanar D k) :
    (toPMap S P).Local k := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun e => by convert toPMap_ends S P e using 3,
    fun (d : S.H.Dart) => d.fst_ne_snd, ?_⟩
  · intro d hd
    have := card_rot S d.toProd.1 hd
    rw [Fintype.card_subtype] at this
    exact this
  · intro w hw
    have := card_rot S w hw
    obtain ⟨⟨d, hd⟩⟩ : Nonempty {d : S.H.Dart // d.toProd.1 = w} :=
      Fintype.card_pos_iff.mp (by omega)
    exact ⟨d, hd⟩
  · intro d d' h
    obtain ⟨n, hn⟩ := P.clockwiseNext_transitive d.toProd.1 ⟨d, rfl⟩ ⟨d', h.symm⟩
    refine ⟨n, ?_⟩
    rw [zpow_natCast]
    show ((rotP S P) ^ n) (⟨d, rfl⟩ : {x : S.H.Dart // x.toProd.1 = d.toProd.1}).1 = d'
    rw [rotP_pow, hn]
  · intro d hd; exact alt' S P hcl d hd
  · intro d hd; exact own_nx2 S P hcl d hd
  · intro (d : S.H.Dart) (d' : S.H.Dart) (hr : d.toProd.1 ∈ Set.range S.ι)
      (ht : d.toProd.1 = d'.toProd.1) (ho : own' S P d = own' S P d')
    obtain ⟨v, hv⟩ := hr
    have hv1 : S.ι v ∈ (P.dartEdge d).1 := by rw [hv]; exact fst_mem S P d
    have hv2 : S.ι v ∈ (P.dartEdge d').1 := by
      rw [hv]; have := fst_mem S P d'; rw [← ht] at this; exact this
    have he := S.real_inj v _ _ hv1 hv2 ho
    have he' : d.edge = d'.edge := by rw [← P.dartEdge_eq, ← P.dartEdge_eq, he]
    rcases (SimpleGraph.dart_edge_eq_iff d d').mp he' with h | h
    · exact h
    · exfalso
      have h1 : d.toProd.1 = d'.toProd.2 := by rw [h]; rfl
      rw [ht] at h1
      exact d'.fst_ne_snd h1
  · intro e
    calc ((toPMap S P).dumOf e).card ≤ (edgeCrossings D e).card :=
          card_le_card_of_injOn (fun w => S.DH.vertexPlacement w)
            (fun w hw => dum_vp S P hw) (fun x _ y _ h => S.DH.vertexPlacement_injective h)
      _ ≤ k := hk e
  · intro e f hef
    rw [card_le_one]
    intro w hw w' hw'
    rw [mem_inter] at hw hw'
    have a1 := dum_vp S P hw.1; have a2 := dum_vp S P hw.2
    have b1 := dum_vp S P hw'.1; have b2 := dum_vp S P hw'.2
    unfold edgeCrossings at a1 a2 b1 b2
    rw [mem_filter] at a1 a2 b1 b2
    exact S.DH.vertexPlacement_injective (hg.2 e f hef _ _ a1.2 a2.2 b1.2 b2.2)
  · intro e f hef hadj
    obtain ⟨(d : S.H.Dart), (d' : S.H.Dart), (hr : d.toProd.1 ∈ Set.range S.ι),
      (ht : d.toProd.1 = d'.toProd.1), rfl, rfl⟩ := hadj
    obtain ⟨v, hv⟩ := hr
    have hv1 : v ∈ (own' S P d).1 := S.real_mem v _ (by rw [hv]; exact fst_mem S P d)
    have hv2 : v ∈ (own' S P d').1 :=
      S.real_mem v _ (by rw [hv]; have := fst_mem S P d'; rw [← ht] at this; exact this)
    rw [Finset.disjoint_left]
    intro w hw hw'
    obtain ⟨hwD, x, rfl, hx⟩ := (mem_dumOf S P).mp hw
    obtain ⟨-, y, hy, hyo⟩ := (mem_dumOf S P).mp hw'
    obtain ⟨g, h, hgh, hdisj, hinc, -, -⟩ := S.dummy x.toProd.1 hwD
    have m1 : own' S P x = g ∨ own' S P x = h := hinc _ (fst_mem S P x)
    have m2 : own' S P y = g ∨ own' S P y = h := hinc _ (by rw [← hy]; exact fst_mem S P y)
    have hef' : own' S P d ≠ own' S P d' := hef
    have hx' : own' S P x = own' S P d := hx
    have hyo' : own' S P y = own' S P d' := hyo
    rw [hx'] at m1; rw [hyo'] at m2
    clear hef
    rcases m1 with m1 | m1 <;> rcases m2 with m2 | m2
    · exact hef' (m1.trans m2.symm)
    · rw [m1] at hv1; rw [m2] at hv2; exact hdisj v hv1 hv2
    · rw [m1] at hv1; rw [m2] at hv2; exact hdisj v hv2 hv1
    · exact hef' (m1.trans m2.symm)
  · intro e
    refine ⟨S.tpos e, fun (d : S.H.Dart) (hd : d.toProd.1 ∉ Set.range S.ι) (ho : own' S P d = e) => ?_⟩
    have hz : IsD S d.toProd.1 := hd
    have hf2 : (nx S P (nx S P d)).toProd.1 = d.toProd.1 := by rw [nx_fst, nx_fst]
    have hne : P.dartEdge d ≠ P.dartEdge (nx S P (nx S P d)) := by
      intro h
      have he' : d.edge = (nx S P (nx S P d)).edge := by
        rw [← P.dartEdge_eq, ← P.dartEdge_eq, h]
      rcases (SimpleGraph.dart_edge_eq_iff _ _).mp he' with h | h
      · exact (rot_facts S P d hz).2.1 h.symm
      · have h1 : d.toProd.1 = (nx S P (nx S P d)).toProd.2 :=
          (congrArg (fun x : S.H.Dart => x.toProd.1) h).trans rfl
        exact (nx S P (nx S P d)).fst_ne_snd (hf2.trans h1)
    have hm := S.tmono d.toProd.1 d.toProd.2 (nx S P (nx S P d)).toProd.2 (P.dartEdge d)
      (P.dartEdge (nx S P (nx S P d))) hd (by rw [P.dartEdge_eq]; rfl)
      (by rw [P.dartEdge_eq, ← hf2]; rfl) hne (own_nx2 S P hcl d hz).symm
    rw [← ho]
    exact hm

end OMA.AlbertsonFoundations.Maps
