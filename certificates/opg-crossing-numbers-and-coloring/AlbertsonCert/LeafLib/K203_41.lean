/- Kernel checks of library leaves 410..419 for BK constant 203/9.
Certificate data: A. Sadhu, verification archive for "A Proof of Albertson's Conjecture"
(Zenodo record 23304827, concept DOI 10.5281/zenodo.22719759). -/
import AlbertsonCert.NoKS

namespace AlbertsonCert

theorem lk203_410 :
    leafCheck 203 9 (⟨⟨1088, 7, 512⟩, ⟨104, 1, 128⟩, ⟨14, 1, 304⟩⟩, ⟨.C, 17, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_411 :
    leafCheck 203 9 (⟨⟨1095, 7, 512⟩, ⟨104, 1, 128⟩, ⟨14, 1, 304⟩⟩, ⟨.C, 17, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_412 :
    leafCheck 203 9 (⟨⟨544, 7, 256⟩, ⟨105, 1, 128⟩, ⟨14, 1, 304⟩⟩, ⟨.C, 17, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_413 :
    leafCheck 203 9 (⟨⟨544, 7, 256⟩, ⟨52, 1, 64⟩, ⟨15, 1, 304⟩⟩, ⟨.C, 17, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_414 :
    leafCheck 203 9 (⟨⟨551, 7, 256⟩, ⟨52, 1, 64⟩, ⟨7, 1, 152⟩⟩, ⟨.F, 29, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_415 :
    leafCheck 203 9 (⟨⟨272, 7, 128⟩, ⟨53, 1, 64⟩, ⟨7, 1, 152⟩⟩, ⟨.C, 17, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_416 :
    leafCheck 203 9 (⟨⟨279, 7, 128⟩, ⟨26, 1, 32⟩, ⟨3, 1, 76⟩⟩, ⟨.F, 30, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_417 :
    leafCheck 203 9 (⟨⟨136, 7, 64⟩, ⟨27, 1, 32⟩, ⟨3, 1, 76⟩⟩, ⟨.C, 19, 11, .R⟩) = true := by
  decide +kernel

theorem lk203_418 :
    leafCheck 203 9 (⟨⟨143, 7, 64⟩, ⟨13, 1, 16⟩, ⟨1, 1, 38⟩⟩, ⟨.C, 20, 10, .R⟩) = true := by
  decide +kernel

theorem lk203_419 :
    leafCheck 203 9 (⟨⟨68, 7, 32⟩, ⟨7, 1, 8⟩, ⟨0, 1, 19⟩⟩, ⟨.C, 18, 10, .R⟩) = true := by
  decide +kernel

end AlbertsonCert
