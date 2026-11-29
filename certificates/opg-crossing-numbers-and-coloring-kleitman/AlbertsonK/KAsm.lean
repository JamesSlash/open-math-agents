/-
# Assembly: parity data `KP` from a drawing of `K_{5,n}` without adjacent crossings
-/
import AlbertsonK.KRank

open Set Filter Topology Schoenflies OMA.S_opg_crossing_numbers_and_coloring

set_option linter.unusedSectionVars false

noncomputable section

namespace AlbertsonK

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [Fintype H.edgeSet]
  {D : OrdinaryPolygonalDrawing H} {B : Finset V}

/-- Five blacks `f i`, whites `B`, and the edges `E u i = u (f i)`. -/
structure KS (D : OrdinaryPolygonalDrawing H) (B : Finset V) where
  f : Fin 5 → V
  hf : Function.Injective f
  E : B → Fin 5 → H.edgeFinset
  hE : ∀ u i, (E u i).1 = s(u.1, f i)
  hWB : ∀ (u : B) i, u.1 ≠ f i

namespace KS

variable (S : KS D B)

def eL (u : B) (i : Fin 5) : List Plane := vl D (S.E u i) u.1
def bL (u : B) (i : Fin 5) : List Plane := vl D (S.E u i) (S.f i)

lemma memW (u : B) (i : Fin 5) : u.1 ∈ ((S.E u i : H.edgeFinset) : Sym2 V) := by
  rw [S.hE]; exact Sym2.mem_mk_left _ _
lemma memB (u : B) (i : Fin 5) : S.f i ∈ ((S.E u i : H.edgeFinset) : Sym2 V) := by
  rw [S.hE]; exact Sym2.mem_mk_right _ _

lemma E_inj {u v : B} {i j : Fin 5} (h : S.E u i = S.E v j) : u = v ∧ i = j := by
  have h' := congrArg Subtype.val h
  rw [S.hE, S.hE] at h'
  rcases Sym2.eq_iff.1 h' with ⟨h1, h2⟩ | ⟨h1, -⟩
  · exact ⟨Subtype.ext h1, S.hf h2⟩
  · exact absurd h1 (S.hWB u j)

lemma notin {u v : B} {i j : Fin 5} (huv : u ≠ v) (hij : i ≠ j) :
    u.1 ∉ ((S.E v j : H.edgeFinset) : Sym2 V) ∧ S.f i ∉ ((S.E v j : H.edgeFinset) : Sym2 V) := by
  rw [S.hE]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases Sym2.mem_iff.1 h with h | h
    · exact huv (Subtype.ext h)
    · exact S.hWB u j h
  · rcases Sym2.mem_iff.1 h with h | h
    · exact S.hWB v i h.symm
    · exact hij (S.hf h)

lemma eL_rev (u : B) (i : Fin 5) : (S.eL u i).reverse = S.bL u i :=
  vl_rev D _ (S.memW u i) (S.memB u i) (S.hWB u i)
lemma bL_rev (u : B) (i : Fin 5) : (S.bL u i).reverse = S.eL u i := by
  rw [← S.eL_rev, List.reverse_reverse]

lemma nd_eL (u : B) (i : Fin 5) : ∀ s ∈ sl (S.eL u i), s.1 ≠ s.2 := arc_nd (arc_vl D _ _)
lemma nd_bL (u : B) (i : Fin 5) : ∀ s ∈ sl (S.bL u i), s.1 ≠ s.2 := arc_nd (arc_vl D _ _)

lemma head_bL (u : B) (i : Fin 5) : (S.bL u i).head? = some (D.vertexPlacement (S.f i)) := by
  obtain ⟨r, h⟩ := vl_shape D (S.E u i) (S.memB u i); rw [bL, h]; rfl
lemma last_bL (u : B) (i : Fin 5) : (S.bL u i).getLast? = some (D.vertexPlacement u.1) :=
  vl_last D _ (S.memB u i) (S.memW u i) (S.hWB u i).symm

lemma poly_bL (u : B) (i : Fin 5) : poly (S.bL u i) = (D.edgeArc (S.E u i)).carrier := poly_vl D _ _
lemma poly_eL (u : B) (i : Fin 5) : poly (S.eL u i) = (D.edgeArc (S.E u i)).carrier := poly_vl D _ _

/-- Index of a natural number modulo 5. -/
def ix (k : ℕ) : Fin 5 := ⟨k % 5, Nat.mod_lt _ (by norm_num)⟩

/-- Everything the chosen translation must satisfy. -/
def Good (hadj : D.adjacentEdgeCrossingCount = 0) (δ : Plane) : Prop :=
  (∀ u v : B, ∀ t : Fin 10, u ≠ v →
    ((PX δ (S.eL u (ix (trp t).2.1)) (S.eL v (ix (trp t).2.2)) +
      PX δ (S.eL v (ix (trp t).2.1)) (S.eL u (ix (trp t).2.2)) +
      PX δ (S.eL v (ix (trp t).1)) (S.eL u (ix (trp t).2.1)) +
      PX δ (S.eL v (ix (trp t).1)) (S.eL u (ix (trp t).2.2)) +
      PX δ (S.eL u (ix (trp t).1)) (S.eL v (ix (trp t).2.1)) +
      PX δ (S.eL u (ix (trp t).1)) (S.eL v (ix (trp t).2.2)) : ℕ) : ZMod 2) =
    1 + bit (cyc3 (D.vertexPlacement u.1) (sec D (S.E u (ix (trp t).1)) u.1)
        (sec D (S.E u (ix (trp t).2.1)) u.1) (sec D (S.E u (ix (trp t).2.2)) u.1)) +
      bit (cyc3 (D.vertexPlacement v.1) (sec D (S.E v (ix (trp t).1)) v.1)
        (sec D (S.E v (ix (trp t).2.1)) v.1) (sec D (S.E v (ix (trp t).2.2)) v.1))) ∧
  (∀ i j : Fin 5, ∀ u v w : B, i ≠ j → u ≠ v → u ≠ w → v ≠ w →
    ((PX δ (S.bL v i) (S.bL w j) + PX δ (S.bL v j) (S.bL w i) + PX δ (S.bL u j) (S.bL v i) +
      PX δ (S.bL u j) (S.bL w i) + PX δ (S.bL u i) (S.bL v j) + PX δ (S.bL u i) (S.bL w j) : ℕ) :
        ZMod 2) =
    1 + bit (cyc3 (D.vertexPlacement (S.f i)) (sec D (S.E u i) (S.f i)) (sec D (S.E v i) (S.f i))
        (sec D (S.E w i) (S.f i))) +
      bit (cyc3 (D.vertexPlacement (S.f j)) (sec D (S.E u j) (S.f j)) (sec D (S.E v j) (S.f j))
        (sec D (S.E w j) (S.f j)))) ∧
  (∀ u v : B, ∀ i j : Fin 5, PX δ (S.eL u i) (S.eL v j) = PX δ (S.bL u i) (S.bL v j)) ∧
  (∀ u v : B, ∀ i j : Fin 5, u ≠ v → i ≠ j →
    ((PX δ (S.bL v j) (S.bL u i) : ℕ) : ZMod 2) = PX δ (S.bL u i) (S.bL v j)) ∧
  (∀ u v : B, ∀ i j : Fin 5,
    Disjoint (D.edgeArc (S.E u i)).carrier (D.edgeArc (S.E v j)).carrier →
      PX δ (S.eL u i) (S.eL v j) = 0)

lemma Gev.imp {p : Prop} {P : Plane → Prop} (h : p → Gev P) : Gev (fun δ => p → P δ) := by
  by_cases hp : p
  · exact (h hp).mono fun δ h' _ => h'
  · exact Gev.of_ev (Eventually.of_forall fun δ h' => absurd h' hp)

lemma Gev.all {α : Type*} [Fintype α] {P : α → Plane → Prop} (h : ∀ a, Gev (P a)) :
    Gev (fun δ => ∀ a, P a δ) :=
  (Gev.finset Finset.univ fun a _ => h a).mono fun δ h' a => h' a (Finset.mem_univ a)

lemma trp_ne : ∀ t : Fin 10, (trp t).1 % 5 ≠ (trp t).2.1 % 5 ∧ (trp t).1 % 5 ≠ (trp t).2.2 % 5 ∧
    (trp t).2.1 % 5 ≠ (trp t).2.2 % 5 := by decide

lemma ix_ne {a b : ℕ} (h : a % 5 ≠ b % 5) : ix a ≠ ix b := fun e => h (congrArg Fin.val e)

theorem exists_good (hadj : D.adjacentEdgeCrossingCount = 0) : ∃ δ, S.Good hadj δ := by
  refine Gev.exists ?_
  refine ((Gev.all fun u => Gev.all fun v => Gev.all fun t => Gev.imp fun huv => ?_).and
    ((Gev.all fun i => Gev.all fun j => Gev.all fun u => Gev.all fun v => Gev.all fun w =>
      Gev.imp fun hij => Gev.imp fun huv => Gev.imp fun huw => Gev.imp fun hvw => ?_).and
    ((Gev.all fun u => Gev.all fun v => Gev.all fun i => Gev.all fun j => ?_).and
    ((Gev.all fun u => Gev.all fun v => Gev.all fun i => Gev.all fun j =>
      Gev.imp fun huv => Gev.imp fun hij => ?_).and
    (Gev.all fun u => Gev.all fun v => Gev.all fun i => Gev.all fun j => Gev.imp fun hd => ?_))))).mono
    fun δ h => h
  · obtain ⟨n1, n2, n3⟩ := trp_ne t
    have hu : u.1 ≠ v.1 := fun e => huv (Subtype.ext e)
    exact k23D D hadj hu ((S.hf.ne (ix_ne n1))) (S.hf.ne (ix_ne n2)) (S.hf.ne (ix_ne n3))
      (S.hWB _ _) (S.hWB _ _) (S.hWB _ _) (S.hWB _ _) (S.hWB _ _) (S.hWB _ _) _ _ _ _ _ _
      (S.hE _ _) (S.hE _ _) (S.hE _ _) (S.hE _ _) (S.hE _ _) (S.hE _ _)
  · have sw : ∀ (x : B) (k : Fin 5), (S.E x k).1 = s(S.f k, x.1) := fun x k => by
      rw [S.hE, Sym2.eq_swap]
    exact k23D D hadj (S.hf.ne hij) (fun e => huv (Subtype.ext e)) (fun e => huw (Subtype.ext e))
      (fun e => hvw (Subtype.ext e)) (S.hWB _ _).symm (S.hWB _ _).symm (S.hWB _ _).symm
      (S.hWB _ _).symm (S.hWB _ _).symm (S.hWB _ _).symm _ _ _ _ _ _
      (sw u i) (sw v i) (sw w i) (sw u j) (sw v j) (sw w j)
  · refine (PX_rev (S.nd_bL u i) (S.nd_bL v j)).mono fun δ h => ?_
    rw [bL_rev, bL_rev] at h; exact h
  · obtain ⟨a1, a2⟩ := S.notin huv hij
    obtain ⟨b1, b2⟩ := S.notin (Ne.symm huv) (Ne.symm hij)
    refine PX_symm (S.nd_bL u i) (S.nd_bL v j) (S.head_bL u i) (S.last_bL u i) (S.head_bL v j)
      (S.last_bL v j) ?_ ?_ ?_ ?_
    · rw [poly_bL]; exact far_end D a2
    · rw [poly_bL]; exact far_end D a1
    · rw [poly_bL]; exact far_end D b2
    · rw [poly_bL]; exact far_end D b1
  · refine Gev.of_ev ((blk_far fun s hs t ht => ?_).mono fun δ h => h)
    rw [← S.poly_eL, ← S.poly_eL] at hd
    exact hd.mono (sl_seg_sub _ s hs) (sl_seg_sub _ t ht)

end KS

end AlbertsonK

#print axioms AlbertsonK.KS.exists_good
