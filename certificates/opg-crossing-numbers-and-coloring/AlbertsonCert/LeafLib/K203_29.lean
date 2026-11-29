/- Kernel checks of library leaves 290..299 for BK constant 203/9.
Certificate data: A. Sadhu, verification archive for "A Proof of Albertson's Conjecture"
(Zenodo record 23304827, concept DOI 10.5281/zenodo.22719759). -/
import AlbertsonCert.NoKS

namespace AlbertsonCert

theorem lk203_290 :
    leafCheck 203 9 (⟨⟨265, 7, 128⟩, ⟨28, 1, 32⟩, ⟨3, 1, 76⟩⟩, ⟨.C, 16, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_291 :
    leafCheck 203 9 (⟨⟨129, 7, 64⟩, ⟨29, 1, 32⟩, ⟨3, 1, 76⟩⟩, ⟨.C, 16, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_292 :
    leafCheck 203 9 (⟨⟨122, 7, 64⟩, ⟨15, 1, 16⟩, ⟨1, 1, 38⟩⟩, ⟨.C, 15, 10, .G⟩) = true := by
  decide +kernel

theorem lk203_293 :
    leafCheck 203 9 (⟨⟨129, 7, 64⟩, ⟨15, 1, 16⟩, ⟨1, 1, 38⟩⟩, ⟨.C, 18, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_294 :
    leafCheck 203 9 (⟨⟨68, 7, 32⟩, ⟨0, 1, 4⟩, ⟨0, 1, 19⟩⟩, ⟨.F, 35, 0, .Q3⟩) = true := by
  decide +kernel

theorem lk203_295 :
    leafCheck 203 9 (⟨⟨68, 7, 32⟩, ⟨1, 1, 4⟩, ⟨0, 1, 19⟩⟩, ⟨.F, 33, 0, .Q2⟩) = true := by
  decide +kernel

theorem lk203_296 :
    leafCheck 203 9 (⟨⟨68, 7, 32⟩, ⟨4, 1, 8⟩, ⟨0, 1, 19⟩⟩, ⟨.F, 32, 0, .Q2⟩) = true := by
  decide +kernel

theorem lk203_297 :
    leafCheck 203 9 (⟨⟨68, 7, 32⟩, ⟨10, 1, 16⟩, ⟨0, 1, 38⟩⟩, ⟨.F, 30, 0, .Q2⟩) = true := by
  decide +kernel

theorem lk203_298 :
    leafCheck 203 9 (⟨⟨136, 7, 64⟩, ⟨11, 1, 16⟩, ⟨0, 1, 38⟩⟩, ⟨.F, 28, 0, .Q2⟩) = true := by
  decide +kernel

theorem lk203_299 :
    leafCheck 203 9 (⟨⟨143, 7, 64⟩, ⟨22, 1, 32⟩, ⟨0, 1, 76⟩⟩, ⟨.F, 29, 0, .Q2⟩) = true := by
  decide +kernel

end AlbertsonCert
