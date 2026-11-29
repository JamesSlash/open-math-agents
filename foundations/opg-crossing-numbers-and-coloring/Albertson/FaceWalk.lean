import Albertson.FaceSimple

/-!
# Walking along owner edges while avoiding a vertex

Using the monotone potential along each owner edge, every dart not leaving `w` is joined, by a
walk that never turns at `w`, to a dart at a real vertex `≠ w` of the same owner; if `w` is not on
the owner at all, a real dart reaches the *other* end of its owner.  These transfer the map cut
of `PMap.face_rep_cut` to a cut of the drawn graph.
-/

set_option linter.unusedSectionVars false

open Finset Equiv Classical
noncomputable section

namespace OMA.AlbertsonFoundations.Maps

namespace PMap

variable (M : PMap.{u})

/-- Monotone potentials along owners that also separate the two ends of every piece. -/
def Mono2 : Prop := ∀ e, ∃ t : M.W → ℚ, (∀ d, M.own d = e → t (M.head d) ≠ t (M.tail d)) ∧
  ∀ d, ¬ M.real (M.tail d) → M.own d = e →
    (t (M.head d) - t (M.tail d)) * (t (M.head (M.rot (M.rot d))) - t (M.tail d)) < 0

lemma av_rev (w : M.W) (d : M.D) : Relation.EqvGen (M.avoid w) d (M.rev d) :=
  Relation.EqvGen.rel _ _ (Or.inl rfl)

lemma av_rot (w : M.W) (d : M.D) (h : M.tail d ≠ w) : Relation.EqvGen (M.avoid w) d (M.rot d) :=
  Relation.EqvGen.rel _ _ (Or.inr ⟨h, rfl⟩)

lemma head_rev' (d : M.D) : M.head (M.rev d) = M.tail d := by
  unfold head; rw [M.rev_rev]

lemma walk_up (hst : ∀ d, ¬ M.real (M.tail d) → M.own (M.rot (M.rot d)) = M.own d)
    (w : M.W) (g : M.E) (t : M.W → ℚ)
    (hm : ∀ d, ¬ M.real (M.tail d) → M.own d = g →
      (t (M.head d) - t (M.tail d)) * (t (M.head (M.rot (M.rot d))) - t (M.tail d)) < 0) :
    ∀ n (d : M.D), (univ.filter fun z => t (M.tail d) < t z).card = n → M.own d = g →
      t (M.tail d) < t (M.head d) →
      (t (M.tail d) < t w ∧ ∃ x, M.own x = g ∧ M.tail x = w) ∨
      ∃ r, Relation.EqvGen (M.avoid w) d r ∧ M.real (M.tail r) ∧ M.tail r ≠ w ∧ M.own r = g ∧
        t (M.tail d) < t (M.tail r) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro d hn hg hlt
  by_cases hw : M.head d = w
  · exact Or.inl ⟨hw ▸ hlt, M.rev d, by rw [M.own_rev, hg], hw⟩
  by_cases hr : M.real (M.head d)
  · exact Or.inr ⟨M.rev d, M.av_rev w d, hr, hw, by rw [M.own_rev, hg], hlt⟩
  set d' := M.rot (M.rot (M.rev d)) with hd'
  have hrt : M.tail (M.rev d) = M.head d := rfl
  have hown : M.own d' = g := by rw [hd', hst _ hr, M.own_rev, hg]
  have ht' : M.tail d' = M.head d := by rw [hd', M.tail_rot, M.tail_rot]; rfl
  have hmono := hm (M.rev d) hr (by rw [M.own_rev, hg])
  rw [head_rev', hrt] at hmono
  have hup : t (M.tail d') < t (M.head d') := by
    rw [ht']
    by_contra hc; push Not at hc
    have : 0 ≤ (t (M.tail d) - t (M.head d)) * (t (M.head d') - t (M.head d)) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    linarith
  have hlt' : (univ.filter fun z => t (M.tail d') < t z).card < n := by
    rw [← hn]
    apply card_lt_card
    rw [ht']
    refine ⟨fun z hz => ?_, fun hsub => ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hz ⊢; linarith
    · have := hsub (show M.head d ∈ univ.filter fun z => t (M.tail d) < t z by simpa using hlt)
      simp at this
  have hc : Relation.EqvGen (M.avoid w) d d' :=
    Relation.EqvGen.trans _ _ _ (M.av_rev w d) (Relation.EqvGen.trans _ _ _
      (M.av_rot w _ (by rw [hrt]; exact hw)) (M.av_rot w _ (by rw [M.tail_rot, hrt]; exact hw)))
  rcases ih _ hlt' d' rfl hown hup with ⟨h1, h2⟩ | ⟨r, h1, h2, h3, h4, h5⟩
  · left; rw [ht'] at h1; exact ⟨by linarith, h2⟩
  · right; rw [ht'] at h5; exact ⟨r, Relation.EqvGen.trans _ _ _ hc h1, h2, h3, h4, by linarith⟩

lemma neg_mono (g : M.E) (t : M.W → ℚ)
    (hm : ∀ d, ¬ M.real (M.tail d) → M.own d = g →
      (t (M.head d) - t (M.tail d)) * (t (M.head (M.rot (M.rot d))) - t (M.tail d)) < 0) :
    ∀ d, ¬ M.real (M.tail d) → M.own d = g →
      ((-t) (M.head d) - (-t) (M.tail d)) * ((-t) (M.head (M.rot (M.rot d))) - (-t) (M.tail d)) < 0 := by
  intro d h1 h2
  have := hm d h1 h2
  simp only [Pi.neg_apply]
  linarith [show (-t (M.head d) - -t (M.tail d)) * (-t (M.head (M.rot (M.rot d))) - -t (M.tail d)) =
    (t (M.head d) - t (M.tail d)) * (t (M.head (M.rot (M.rot d))) - t (M.tail d)) by ring]

/-- Any dart not at `w` reaches a real dart `≠ w` of the same owner avoiding `w`. -/
theorem reach_real {k : ℕ} (hl : M.Local k) (hm2 : M.Mono2) (w : M.W) (d : M.D)
    (hd : M.tail d ≠ w) :
    ∃ r, Relation.EqvGen (M.avoid w) d r ∧ M.real (M.tail r) ∧ M.tail r ≠ w ∧
      M.own r = M.own d := by
  by_cases hr : M.real (M.tail d)
  · exact ⟨d, Relation.EqvGen.refl _, hr, hd, rfl⟩
  obtain ⟨t, -, hm⟩ := hm2 (M.own d)
  set d2 := M.rot (M.rot d)
  have hc2 : Relation.EqvGen (M.avoid w) d d2 :=
    Relation.EqvGen.trans _ _ _ (M.av_rot w d hd) (M.av_rot w _ (by rw [M.tail_rot]; exact hd))
  have ht2 : M.tail d2 = M.tail d := by simp only [d2, M.tail_rot]
  have ho2 : M.own d2 = M.own d := hl.straight d hr
  have hmd := hm d hr rfl
  -- generic finish: `x` goes up, `y` goes down
  have fin : ∀ x y : M.D, Relation.EqvGen (M.avoid w) d x → Relation.EqvGen (M.avoid w) d y →
      M.tail x = M.tail d → M.tail y = M.tail d → M.own x = M.own d → M.own y = M.own d →
      t (M.tail d) < t (M.head x) → t (M.head y) < t (M.tail d) →
      ∃ r, Relation.EqvGen (M.avoid w) d r ∧ M.real (M.tail r) ∧ M.tail r ≠ w ∧
        M.own r = M.own d := by
    intro x y cx cy tx ty ox oy ux uy
    rcases M.walk_up hl.straight w (M.own d) t hm _ x rfl ox (by rw [tx]; exact ux) with
      ⟨h1, -⟩ | ⟨r, h1, h2, h3, h4, -⟩
    · rcases M.walk_up hl.straight w (M.own d) (-t) (M.neg_mono _ t hm) _ y rfl oy
        (by simp only [Pi.neg_apply]; rw [ty]; linarith) with
        ⟨h1', -⟩ | ⟨r, h1', h2, h3, h4, -⟩
      · simp only [Pi.neg_apply] at h1'; rw [tx] at h1; rw [ty] at h1'; linarith
      · exact ⟨r, Relation.EqvGen.trans _ _ _ cy h1', h2, h3, h4⟩
    · exact ⟨r, Relation.EqvGen.trans _ _ _ cx h1, h2, h3, h4⟩
  rcases lt_or_gt_of_ne (show t (M.head d) - t (M.tail d) ≠ 0 by
      intro h; rw [h, zero_mul] at hmd; exact lt_irrefl _ hmd) with h | h
  · have : 0 < t (M.head d2) - t (M.tail d) := by
      by_contra hc; push Not at hc; nlinarith
    exact fin d2 d hc2 (Relation.EqvGen.refl _) ht2 rfl ho2 rfl (by linarith) (by linarith)
  · have : t (M.head d2) - t (M.tail d) < 0 := by
      by_contra hc; push Not at hc; nlinarith
    exact fin d d2 (Relation.EqvGen.refl _) hc2 rfl ht2 rfl ho2 (by linarith) (by linarith)

/-- A real dart whose owner avoids `w` reaches the other end of its owner. -/
theorem reach_other {k : ℕ} (hl : M.Local k) (hm2 : M.Mono2) (w : M.W) (d : M.D)
    (hnot : ∀ x, M.own x = M.own d → M.tail x ≠ w) :
    ∃ r, Relation.EqvGen (M.avoid w) d r ∧ M.real (M.tail r) ∧ M.own r = M.own d ∧
      M.tail r ≠ M.tail d := by
  obtain ⟨t, hs, hm⟩ := hm2 (M.own d)
  rcases lt_or_gt_of_ne (hs d rfl) with h | h
  · rcases M.walk_up hl.straight w (M.own d) (-t) (M.neg_mono _ t hm) _ d rfl rfl
        (by simp only [Pi.neg_apply]; linarith) with ⟨-, x, hx, hxw⟩ | ⟨r, h1, h2, -, h4, h5⟩
    · exact absurd hxw (hnot x hx)
    · exact ⟨r, h1, h2, h4, fun he => by rw [he] at h5; exact lt_irrefl _ h5⟩
  · rcases M.walk_up hl.straight w (M.own d) t hm _ d rfl rfl h with
      ⟨-, x, hx, hxw⟩ | ⟨r, h1, h2, -, h4, h5⟩
    · exact absurd hxw (hnot x hx)
    · exact ⟨r, h1, h2, h4, fun he => by rw [he] at h5; exact lt_irrefl _ h5⟩

/-- Darts at the same vertex `≠ w` are joined by rotation steps. -/
theorem reach_rot {k : ℕ} (hl : M.Local k) (w : M.W) (d d' : M.D) (ht : M.tail d = M.tail d')
    (hw : M.tail d ≠ w) : Relation.EqvGen (M.avoid w) d d' := by
  obtain ⟨n, -, hn⟩ := (hl.rot_cyc d d' ht).exists_pow_eq'
  rw [← hn]
  clear hn
  induction n with
  | zero => exact Relation.EqvGen.refl _
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    exact Relation.EqvGen.trans _ _ _ ih (M.av_rot w _ (by rw [rot_pow_tail]; exact hw))

end PMap

end OMA.AlbertsonFoundations.Maps

#print axioms OMA.AlbertsonFoundations.Maps.PMap.reach_real
#print axioms OMA.AlbertsonFoundations.Maps.PMap.reach_other
#print axioms OMA.AlbertsonFoundations.Maps.PMap.reach_rot
