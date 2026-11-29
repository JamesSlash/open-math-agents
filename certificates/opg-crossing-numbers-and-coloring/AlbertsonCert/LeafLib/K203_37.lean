/- Kernel checks of library leaves 370..379 for BK constant 203/9.
Certificate data: A. Sadhu, verification archive for "A Proof of Albertson's Conjecture"
(Zenodo record 23304827, concept DOI 10.5281/zenodo.22719759). -/
import AlbertsonCert.NoKS

namespace AlbertsonCert

theorem lk203_370 :
    leafCheck 203 9 (⟨⟨565, 7, 256⟩, ⟨49, 1, 64⟩, ⟨7, 1, 152⟩⟩, ⟨.F, 30, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_371 :
    leafCheck 203 9 (⟨⟨272, 7, 128⟩, ⟨50, 1, 64⟩, ⟨6, 1, 152⟩⟩, ⟨.F, 28, 0, .Q2⟩) = true := by
  decide +kernel

theorem lk203_372 :
    leafCheck 203 9 (⟨⟨272, 7, 128⟩, ⟨51, 1, 64⟩, ⟨6, 1, 152⟩⟩, ⟨.C, 18, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_373 :
    leafCheck 203 9 (⟨⟨544, 7, 256⟩, ⟨50, 1, 64⟩, ⟨7, 1, 152⟩⟩, ⟨.F, 28, 0, .Q2⟩) = true := by
  decide +kernel

theorem lk203_374 :
    leafCheck 203 9 (⟨⟨551, 7, 256⟩, ⟨50, 1, 64⟩, ⟨14, 1, 304⟩⟩, ⟨.C, 19, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_375 :
    leafCheck 203 9 (⟨⟨551, 7, 256⟩, ⟨100, 1, 128⟩, ⟨15, 1, 304⟩⟩, ⟨.F, 28, 0, .Q2⟩) = true := by
  decide +kernel

theorem lk203_376 :
    leafCheck 203 9 (⟨⟨551, 7, 256⟩, ⟨101, 1, 128⟩, ⟨15, 1, 304⟩⟩, ⟨.C, 18, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_377 :
    leafCheck 203 9 (⟨⟨544, 7, 256⟩, ⟨51, 1, 64⟩, ⟨7, 1, 152⟩⟩, ⟨.C, 18, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_378 :
    leafCheck 203 9 (⟨⟨551, 7, 256⟩, ⟨51, 1, 64⟩, ⟨7, 1, 152⟩⟩, ⟨.C, 18, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_379 :
    leafCheck 203 9 (⟨⟨279, 7, 128⟩, ⟨25, 1, 32⟩, ⟨3, 1, 76⟩⟩, ⟨.F, 30, 0, .R⟩) = true := by
  decide +kernel

end AlbertsonCert
