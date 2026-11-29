/-
# Assembly, part 2: the parity data `KP` of a good translation
-/
import AlbertsonK.KAsm

open Set Filter Topology Schoenflies OMA.S_opg_crossing_numbers_and_coloring

set_option linter.unusedSectionVars false

noncomputable section

namespace AlbertsonK

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [Fintype H.edgeSet]
  {D : OrdinaryPolygonalDrawing H} {B : Finset V}

namespace KS

variable (S : KS D B) {R : ℝ} (hR : Rad D R)

/-- Angle of edge `u (f i)` at the white `u`. -/
def θ (u : B) (i : Fin 5) : ℝ := ang (dir D (S.E u i) u.1)
/-- Angle of edge `v (f i)` at the black `f i`. -/
def φ (i : Fin 5) (v : B) : ℝ := ang (dir D (S.E v i) (S.f i))

include hR in
lemma θ_inj (u : B) : Function.Injective (S.θ u) := by
  intro i j h; by_contra hij
  refine ang_ne (hR.norm_dir (S.memW u i)) (hR.norm_dir (S.memW u j))
    (hR.dir_ne (S.memW u i) (S.memW u j) fun e => hij (S.E_inj e).2) h

include hR in
lemma φ_inj (i : Fin 5) : Function.Injective (S.φ i) := by
  intro u v h; by_contra huv
  refine ang_ne (hR.norm_dir (S.memB u i)) (hR.norm_dir (S.memB v i))
    (hR.dir_ne (S.memB u i) (S.memB v i) fun e => huv (S.E_inj e).1) h

include hR in
lemma cyc3W (u : B) {a b c : Fin 5} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    cyc3 (D.vertexPlacement u.1) (sec D (S.E u a) u.1) (sec D (S.E u b) u.1) (sec D (S.E u c) u.1) =
      cycR (S.θ u a) (S.θ u b) (S.θ u c) :=
  cyc3_ang (hR.sec_ne (S.memW u a)) (hR.sec_ne (S.memW u b)) (hR.sec_ne (S.memW u c))
    (hR.dir_ne (S.memW u a) (S.memW u b) fun e => hab (S.E_inj e).2)
    (hR.dir_ne (S.memW u b) (S.memW u c) fun e => hbc (S.E_inj e).2)
    (hR.dir_ne (S.memW u a) (S.memW u c) fun e => hac (S.E_inj e).2)

include hR in
lemma cyc3B (i : Fin 5) {u v w : B} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    cyc3 (D.vertexPlacement (S.f i)) (sec D (S.E u i) (S.f i)) (sec D (S.E v i) (S.f i))
      (sec D (S.E w i) (S.f i)) = cycR (S.φ i u) (S.φ i v) (S.φ i w) :=
  cyc3_ang (hR.sec_ne (S.memB u i)) (hR.sec_ne (S.memB v i)) (hR.sec_ne (S.memB w i))
    (hR.dir_ne (S.memB u i) (S.memB v i) fun e => huv (S.E_inj e).1)
    (hR.dir_ne (S.memB v i) (S.memB w i) fun e => hvw (S.E_inj e).1)
    (hR.dir_ne (S.memB u i) (S.memB w i) fun e => huw (S.E_inj e).1)

lemma bits (a b : Bool) :
    (1 + bit a + bit b : ZMod 2) = ((if a = b then 1 else 0 : ℕ) : ZMod 2) := by
  cases a <;> cases b <;> decide

lemma mod_of_cast {a : ℕ} {c : Prop} [Decidable c] (h : (a : ZMod 2) = ((if c then 1 else 0 : ℕ) : ZMod 2)) :
    a % 2 = if c then 1 else 0 := by
  have := (ZMod.natCast_eq_natCast_iff' _ _ 2).1 h
  rw [this]; split <;> rfl

lemma tq_trp : ∀ t < 10,
    bi (tq t).1 = (trp t).1 ∧ bj (tq t).1 = (trp t).2.1 ∧ bi (tq t).2.1 = (trp t).1 ∧
    bj (tq t).2.1 = (trp t).2.2 ∧ bi (tq t).2.2 = (trp t).2.1 ∧ bj (tq t).2.2 = (trp t).2.2 := by
  decide

lemma bij_ne : ∀ q < 10, bi q % 5 ≠ bj q % 5 := by decide

variable (δ : Plane)

/-- Parity of crossings of the translated `u (f i)` with `v (f j)`. -/
def Q (u : B) (i : Fin 5) (v : B) (j : Fin 5) : ℕ := PX δ (S.eL u i) (S.eL v j) % 2

def Xf (u v : B) (q : ℕ) : ℕ :=
  S.Q δ u (ix (bi q)) v (ix (bj q)) + S.Q δ v (ix (bi q)) u (ix (bj q))

lemma Q_cast (u : B) (i : Fin 5) (v : B) (j : Fin 5) :
    ((S.Q δ u i v j : ℕ) : ZMod 2) = (PX δ (S.eL u i) (S.eL v j) : ZMod 2) := ZMod.natCast_mod _ _

variable (hadj : D.adjacentEdgeCrossingCount = 0)

/-- The parity data. -/
def kp (hG : S.Good hadj δ) : KP B where
  π u := Classical.choose (exists_rot (S.θ_inj hR u))
  γ i := rnk (S.φ (ix i))
  γinj i := rnk_inj (S.φ_inj hR _)
  X := S.Xf δ
  Xsymm u v q := add_comm _ _
  lawW u v huv t ht := by
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := tq_trp t ht
    obtain ⟨n1, n2, n3⟩ := trp_ne ⟨t, ht⟩
    have hW := hG.1 u v ⟨t, ht⟩ huv
    simp only [Fin.val_mk] at hW n1 n2 n3
    have hu : KTab.bit (KTab.ov (Classical.choose (exists_rot (S.θ_inj hR u)))) t =
        cycR (S.θ u (ix (trp t).1)) (S.θ u (ix (trp t).2.1)) (S.θ u (ix (trp t).2.2)) :=
      (Classical.choose_spec (exists_rot (S.θ_inj hR u))) t ht
    have hv : KTab.bit (KTab.ov (Classical.choose (exists_rot (S.θ_inj hR v)))) t =
        cycR (S.θ v (ix (trp t).1)) (S.θ v (ix (trp t).2.1)) (S.θ v (ix (trp t).2.2)) :=
      (Classical.choose_spec (exists_rot (S.θ_inj hR v))) t ht
    rw [S.cyc3W hR u (ix_ne n1) (ix_ne n3) (ix_ne n2), S.cyc3W hR v (ix_ne n1) (ix_ne n3) (ix_ne n2),
      ← hu, ← hv, bits] at hW
    apply mod_of_cast
    rw [← hW]
    simp only [Xf, e1, e2, e3, e4, e5, e6]
    push_cast [Q_cast]
    ring
  lawB q hq u v w huv huw hvw := by
    have hij := ix_ne (bij_ne q hq)
    have hB := hG.2.1 (ix (bi q)) (ix (bj q)) u v w hij huv huw hvw
    rw [S.cyc3B hR _ huv hvw huw, S.cyc3B hR _ huv hvw huw, ← cycN_rnk (S.φ_inj hR _),
      ← cycN_rnk (S.φ_inj hR _), bits] at hB
    apply mod_of_cast
    rw [← hB]
    have R := hG.2.2.1
    have Sy := hG.2.2.2.1
    simp only [Xf]
    push_cast [Q_cast, R]
    rw [Sy u v _ _ huv hij.symm, Sy u w _ _ huw hij.symm, Sy v w _ _ hvw hij.symm]
    ring

end KS

end AlbertsonK

#print axioms AlbertsonK.KS.kp
