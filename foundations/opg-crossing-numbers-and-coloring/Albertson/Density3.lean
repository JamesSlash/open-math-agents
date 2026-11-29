import Albertson.ConfigC
import Albertson.MapDensity
import Albertson.Density2

/-!
# The 3-planar density `|E| ≤ 11/2 (n - 2)`

Goetze, Hoffmann, Rutter, Ueckerdt (arXiv 2503.08365): the LP certificate (`Trails.lean`)
together with the configuration inequality (`ConfigC.lean`) on filled planarizations.
-/

open Finset Classical

universe u

namespace OMA.AlbertsonFoundations.Maps

open PieceTrack KPlanar Discharge2 PlanarizeGood

theorem mapBound3 : MapBound.{u} 3 (11 / 2) :=
  mapBound3_of_config fun M _ h3 hl _ hf => PMap.configC M hl hf h3

/-- **3-planar density** (Goetze–Hoffmann–Rutter–Ueckerdt). -/
theorem density3 (V : Type u) [Fintype V] : KPlanarDensity V 3 (11 / 2) :=
  kdensity_of_mapBound (by norm_num) mapBound3 V

/-- The density chain with the 0- to 3-planar inputs discharged. -/
theorem chain_of4 {V : Type u} [Fintype V] (hn : 3 ≤ Fintype.card V)
    (h4 : KPlanarDensity V 4 6) (G : SimpleGraph V) [Fintype G.edgeSet] :
    (5 : ℝ) * G.edgeFinset.card - 47 / 2 * ((Fintype.card V : ℝ) - 2) ≤ CrossingNumber G :=
  Density2.chain_of''' hn (density3 V) h4 G

end OMA.AlbertsonFoundations.Maps

#print axioms OMA.AlbertsonFoundations.Maps.PMap.configC
#print axioms OMA.AlbertsonFoundations.Maps.density3
#print axioms OMA.AlbertsonFoundations.Maps.chain_of4

/-- Self-check: `density3` and `density2` instantiate the very same predicate. -/
example (V : Type) [Fintype V] :
    OMA.AlbertsonFoundations.KPlanar.KPlanarDensity V 2 5 ∧
      OMA.AlbertsonFoundations.KPlanar.KPlanarDensity V 3 (11 / 2) :=
  ⟨OMA.AlbertsonFoundations.Density2.density2, OMA.AlbertsonFoundations.Maps.density3 V⟩
