/- Kernel checks of library leaves 360..369 for BK constant 203/9.
Certificate data: A. Sadhu, verification archive for "A Proof of Albertson's Conjecture"
(Zenodo record 23304827, concept DOI 10.5281/zenodo.22719759). -/
import AlbertsonCert.NoKS

namespace AlbertsonCert

theorem lk203_360 :
    leafCheck 203 9 (⟨⟨279, 7, 128⟩, ⟨51, 1, 64⟩, ⟨4, 1, 152⟩⟩, ⟨.F, 28, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_361 :
    leafCheck 203 9 (⟨⟨558, 7, 256⟩, ⟨50, 1, 64⟩, ⟨5, 1, 152⟩⟩, ⟨.C, 19, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_362 :
    leafCheck 203 9 (⟨⟨565, 7, 256⟩, ⟨50, 1, 64⟩, ⟨5, 1, 152⟩⟩, ⟨.F, 29, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_363 :
    leafCheck 203 9 (⟨⟨279, 7, 128⟩, ⟨51, 1, 64⟩, ⟨5, 1, 152⟩⟩, ⟨.F, 29, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_364 :
    leafCheck 203 9 (⟨⟨272, 7, 128⟩, ⟨24, 1, 32⟩, ⟨3, 1, 76⟩⟩, ⟨.F, 28, 0, .Q2⟩) = true := by
  decide +kernel

theorem lk203_365 :
    leafCheck 203 9 (⟨⟨279, 7, 128⟩, ⟨48, 1, 64⟩, ⟨6, 1, 152⟩⟩, ⟨.F, 29, 0, .Q2⟩) = true := by
  decide +kernel

theorem lk203_366 :
    leafCheck 203 9 (⟨⟨279, 7, 128⟩, ⟨49, 1, 64⟩, ⟨6, 1, 152⟩⟩, ⟨.C, 20, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_367 :
    leafCheck 203 9 (⟨⟨279, 7, 128⟩, ⟨48, 1, 64⟩, ⟨7, 1, 152⟩⟩, ⟨.F, 29, 0, .Q2⟩) = true := by
  decide +kernel

theorem lk203_368 :
    leafCheck 203 9 (⟨⟨558, 7, 256⟩, ⟨49, 1, 64⟩, ⟨14, 1, 304⟩⟩, ⟨.F, 28, 0, .Q2⟩) = true := by
  decide +kernel

theorem lk203_369 :
    leafCheck 203 9 (⟨⟨558, 7, 256⟩, ⟨49, 1, 64⟩, ⟨15, 1, 304⟩⟩, ⟨.F, 28, 0, .D⟩) = true := by
  decide +kernel

end AlbertsonCert
