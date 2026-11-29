/-
# Join decomposition of critical graphs (module 1 / first half of module 5)

If the complement of a `k`-critical graph `G` is disconnected, then `G` is the join of two
nonempty induced subgraphs which are `a`- and `b`-critical with `a + b = k`.
This is the structural part of Gallai's decomposition (T. Gallai, Kritische Graphen II,
Magyar Tud. Akad. Mat. Kutató Int. Közl. 8 (1963)), as used in
A. Sadhu, "A Proof of Albertson's Conjecture" (arXiv:2609.01682v3), Lemma 2.5.
-/
import AlbertsonComb.Join

namespace AlbertsonComb

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}

/-- Criticality is invariant under graph isomorphism. -/
theorem IsCritical.of_iso {V' : Type*} {G' : SimpleGraph V'} (e : G ≃g G') (h : IsCritical G k) :
    IsCritical G' k := by
  obtain ⟨hk, hnc, hsub⟩ := h
  refine ⟨hk, fun hc => hnc (hc.of_hom e.toHom), fun K hK => ?_⟩
  let K₀ : G.Subgraph := K.map e.symm.toHom
  have hne : K₀ ≠ ⊤ := by
    intro heq; apply hK; rw [eq_top_iff]; constructor
    · intro y _
      have : e.symm y ∈ K₀.verts := by rw [heq]; trivial
      obtain ⟨x, hx, hxy⟩ := this
      have : x = y := e.symm.injective hxy
      exact this ▸ hx
    · intro x y hxy
      have : K₀.Adj (e.symm x) (e.symm y) := by rw [heq]; exact e.symm.map_adj_iff.mpr hxy
      obtain ⟨a, b, hab, ha, hb⟩ := this
      have h1 : a = x := e.symm.injective ha
      have h2 : b = y := e.symm.injective hb
      exact h1 ▸ h2 ▸ hab
  refine (hsub K₀ hne).of_hom ⟨fun x => ⟨e.symm x.1, ⟨x.1, x.2, rfl⟩⟩, fun {x y} hxy => ?_⟩
  exact ⟨x.1, y.1, hxy, rfl, rfl⟩

/-- The join is commutative up to isomorphism. -/
def joinComm : join G H ≃g join H G where
  toEquiv := Equiv.sumComm V W
  map_rel_iff' := by rintro (a|a) (b|b) <;> simp [join]

/-- The subgraph `K ∨ H` of `G ∨ H` for a subgraph `K` of `G`. -/
def joinSubLeft (K : G.Subgraph) : (join G H).Subgraph where
  verts := Sum.inl '' K.verts ∪ Set.range Sum.inr
  Adj x y := match x, y with
    | .inl p, .inl q => K.Adj p q
    | .inr p, .inr q => H.Adj p q
    | .inl p, .inr _ => p ∈ K.verts
    | .inr _, .inl q => q ∈ K.verts
  adj_sub := by
    rintro (p|p) (q|q) h
    · exact K.adj_sub h
    · trivial
    · trivial
    · exact h
  edge_vert := by
    rintro (p|p) (q|q) h
    · exact Or.inl ⟨p, K.edge_vert h, rfl⟩
    · exact Or.inl ⟨p, h, rfl⟩
    · exact Or.inr ⟨p, rfl⟩
    · exact Or.inr ⟨p, rfl⟩
  symm := ⟨by
    rintro (p|p) (q|q) h
    · exact K.adj_symm h
    · exact h
    · exact h
    · exact H.adj_symm h⟩

/-- **Factors of a critical join are critical**, with additive critical indices. -/
theorem IsCritical.join_left [Fintype V] [Fintype W] (h : IsCritical (join G H) k) {a b : ℕ}
    (ha : G.chromaticNumber = a) (hb : H.chromaticNumber = b) (ha0 : 0 < a) :
    IsCritical G a ∧ a + b = k := by
  classical
  have hab : a + b = k := by
    have := h.chromaticNumber
    rw [chromaticNumber_join, ha, hb] at this
    exact_mod_cast this
  have hHb : ∀ b', H.Colorable b' → b ≤ b' := fun b' hc =>
    ENat.natCast_le_natCast.mp (hb ▸ hc.chromaticNumber_le)
  refine ⟨⟨ha0, fun hc => ?_, fun K hK => ?_⟩, hab⟩
  · have := ENat.natCast_le_natCast.mp (ha ▸ hc.chromaticNumber_le); omega
  · have hne : joinSubLeft (H := H) K ≠ ⊤ := by
      intro heq; apply hK; rw [eq_top_iff]; constructor
      · intro x _
        have : Sum.inl x ∈ (joinSubLeft (H := H) K).verts := by rw [heq]; trivial
        rcases this with ⟨y, hy, hyx⟩ | ⟨y, hy⟩
        · exact Sum.inl_injective hyx ▸ hy
        · cases hy
      · intro x y hxy
        have : (joinSubLeft (H := H) K).Adj (.inl x) (.inl y) := by rw [heq]; exact hxy
        exact this
    obtain ⟨c⟩ := h.2.2 _ hne
    have hcol : (join K.coe H).Colorable (k - 1) := by
      refine ⟨c.comp ⟨fun x => match x with
        | .inl p => ⟨.inl p.1, Or.inl ⟨p.1, p.2, rfl⟩⟩
        | .inr q => ⟨.inr q, Or.inr ⟨q, rfl⟩⟩, ?_⟩⟩
      rintro (p|p) (q|q) hpq
      · exact hpq
      · exact p.2
      · exact q.2
      · exact hpq
    obtain ⟨a', b', hle, hK', hH'⟩ := colorable_join_iff.mp hcol
    have := hHb b' hH'
    exact hK'.mono (by omega)

theorem IsCritical.join_right [Fintype V] [Fintype W] (h : IsCritical (join G H) k) {a b : ℕ}
    (ha : G.chromaticNumber = a) (hb : H.chromaticNumber = b) (hb0 : 0 < b) :
    IsCritical H b ∧ a + b = k := by
  obtain ⟨h1, h2⟩ := (h.of_iso joinComm).join_left hb ha hb0
  exact ⟨h1, by omega⟩

/-- If every vertex of `S` is adjacent to every vertex outside `S`, then `G` is the join of
the induced subgraphs on `S` and on its complement. -/
def joinIsoOfComplete (S : Set V) [DecidablePred (· ∈ S)]
    (hS : ∀ x ∈ S, ∀ y ∉ S, G.Adj x y) : join (G.induce S) (G.induce Sᶜ) ≃g G where
  toEquiv := Equiv.sumCompl (· ∈ S)
  map_rel_iff' := by
    rintro (⟨x, hx⟩|⟨x, hx⟩) (⟨y, hy⟩|⟨y, hy⟩)
    · change G.Adj x y ↔ _; simp [join]
    · change G.Adj x y ↔ _; simpa [join] using hS x hx y hy
    · change G.Adj x y ↔ _; simpa [join] using (hS y hy x hx).symm
    · change G.Adj x y ↔ _; simp [join]

/-- **Gallai decomposition, structural part (Sadhu, Lemma 2.5).** If `G` is `k`-critical and
its complement is disconnected, then `V = S ⊔ Sᶜ` with both parts nonempty, `G` is the join of
`G[S]` and `G[Sᶜ]`, and these are `a`- and `b`-critical with `a, b ≥ 1` and `a + b = k`. -/
theorem IsCritical.decompose_of_compl_not_connected [Fintype V] (h : IsCritical G k)
    (hc : ¬ Gᶜ.Connected) :
    ∃ S : Set V, S.Nonempty ∧ Sᶜ.Nonempty ∧ (∀ x ∈ S, ∀ y ∉ S, G.Adj x y) ∧
      ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = k ∧
        IsCritical (G.induce S) a ∧ IsCritical (G.induce Sᶜ) b := by
  classical
  have hne : Nonempty V := by
    by_contra hV
    have : IsEmpty V := not_nonempty_iff.mp hV
    exact h.2.1 (SimpleGraph.Colorable.of_isEmpty _)
  have hpc : ¬ Gᶜ.Preconnected := fun hp => hc ⟨hp⟩
  obtain ⟨u, w, huw⟩ : ∃ u w, ¬ Gᶜ.Reachable u w := by
    by_contra hall; push Not at hall; exact hpc hall
  let S : Set V := {x | Gᶜ.Reachable u x}
  have hS : ∀ x ∈ S, ∀ y ∉ S, G.Adj x y := by
    intro x hx y hy
    by_contra hxy
    have hne : x ≠ y := by rintro rfl; exact hy hx
    exact hy (hx.trans (SimpleGraph.Adj.reachable (by simp [SimpleGraph.compl_adj, hne, hxy])))
  have hSne : S.Nonempty := ⟨u, SimpleGraph.Reachable.refl u⟩
  have hScne : Sᶜ.Nonempty := ⟨w, huw⟩
  let e := joinIsoOfComplete S hS
  have hJ : IsCritical (join (G.induce S) (G.induce Sᶜ)) k := h.of_iso e.symm
  obtain ⟨a, ha⟩ := exists_chromaticNumber_eq (G.induce S)
  obtain ⟨b, hb⟩ := exists_chromaticNumber_eq (G.induce Sᶜ)
  have ha0 : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · have : Nonempty S := hSne.to_subtype
      rw [h0, Nat.cast_zero, SimpleGraph.chromaticNumber_eq_zero_iff] at ha
      exact absurd ha (not_isEmpty_of_nonempty _)
    · exact h0
  have hb0 : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · have : Nonempty ↥Sᶜ := hScne.to_subtype
      rw [h0, Nat.cast_zero, SimpleGraph.chromaticNumber_eq_zero_iff] at hb
      exact absurd hb (not_isEmpty_of_nonempty _)
    · exact h0
  obtain ⟨h1, hab⟩ := hJ.join_left ha hb ha0
  obtain ⟨h2, -⟩ := hJ.join_right ha hb hb0
  exact ⟨S, hSne, hScne, hS, a, b, ha0, hb0, hab, h1, h2⟩

end AlbertsonComb

#print axioms AlbertsonComb.IsCritical.of_iso
#print axioms AlbertsonComb.IsCritical.join_left
#print axioms AlbertsonComb.IsCritical.decompose_of_compl_not_connected
