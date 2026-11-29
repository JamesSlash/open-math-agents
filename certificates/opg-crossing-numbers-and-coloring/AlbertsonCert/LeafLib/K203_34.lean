/- Kernel checks of library leaves 340..349 for BK constant 203/9.
Certificate data: A. Sadhu, verification archive for "A Proof of Albertson's Conjecture"
(Zenodo record 23304827, concept DOI 10.5281/zenodo.22719759). -/
import AlbertsonCert.NoKS

namespace AlbertsonCert

theorem lk203_340 :
    leafCheck 203 9 (⟨⟨272, 7, 128⟩, ⟨27, 1, 32⟩, ⟨0, 1, 152⟩⟩, ⟨.C, 18, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_341 :
    leafCheck 203 9 (⟨⟨272, 7, 128⟩, ⟨54, 1, 64⟩, ⟨1, 1, 152⟩⟩, ⟨.C, 18, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_342 :
    leafCheck 203 9 (⟨⟨544, 7, 256⟩, ⟨55, 1, 64⟩, ⟨1, 1, 152⟩⟩, ⟨.C, 17, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_343 :
    leafCheck 203 9 (⟨⟨551, 7, 256⟩, ⟨55, 1, 64⟩, ⟨1, 1, 152⟩⟩, ⟨.C, 18, 10, .R⟩) = true := by
  decide +kernel

theorem lk203_344 :
    leafCheck 203 9 (⟨⟨279, 7, 128⟩, ⟨27, 1, 32⟩, ⟨0, 1, 76⟩⟩, ⟨.C, 18, 10, .R⟩) = true := by
  decide +kernel

theorem lk203_345 :
    leafCheck 203 9 (⟨⟨272, 7, 128⟩, ⟨26, 1, 32⟩, ⟨1, 1, 76⟩⟩, ⟨.C, 18, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_346 :
    leafCheck 203 9 (⟨⟨279, 7, 128⟩, ⟨26, 1, 32⟩, ⟨1, 1, 76⟩⟩, ⟨.F, 27, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_347 :
    leafCheck 203 9 (⟨⟨544, 7, 256⟩, ⟨54, 1, 64⟩, ⟨2, 1, 152⟩⟩, ⟨.C, 17, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_348 :
    leafCheck 203 9 (⟨⟨551, 7, 256⟩, ⟨54, 1, 64⟩, ⟨2, 1, 152⟩⟩, ⟨.C, 18, 10, .R⟩) = true := by
  decide +kernel

theorem lk203_349 :
    leafCheck 203 9 (⟨⟨544, 7, 256⟩, ⟨55, 1, 64⟩, ⟨2, 1, 152⟩⟩, ⟨.C, 17, 10, .Q2⟩) = true := by
  decide +kernel

end AlbertsonCert
