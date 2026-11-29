/- Kernel checks of library leaves 390..399 for BK constant 203/9.
Certificate data: A. Sadhu, verification archive for "A Proof of Albertson's Conjecture"
(Zenodo record 23304827, concept DOI 10.5281/zenodo.22719759). -/
import AlbertsonCert.NoKS

namespace AlbertsonCert

theorem lk203_390 :
    leafCheck 203 9 (⟨⟨1095, 7, 512⟩, ⟨107, 1, 128⟩, ⟨11, 1, 304⟩⟩, ⟨.F, 27, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_391 :
    leafCheck 203 9 (⟨⟨551, 7, 256⟩, ⟨53, 1, 64⟩, ⟨5, 1, 152⟩⟩, ⟨.F, 27, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_392 :
    leafCheck 203 9 (⟨⟨279, 7, 128⟩, ⟨26, 1, 32⟩, ⟨2, 1, 76⟩⟩, ⟨.F, 28, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_393 :
    leafCheck 203 9 (⟨⟨544, 7, 256⟩, ⟨54, 1, 64⟩, ⟨8, 1, 304⟩⟩, ⟨.C, 17, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_394 :
    leafCheck 203 9 (⟨⟨544, 7, 256⟩, ⟨108, 1, 128⟩, ⟨9, 1, 304⟩⟩, ⟨.C, 17, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_395 :
    leafCheck 203 9 (⟨⟨544, 7, 256⟩, ⟨109, 1, 128⟩, ⟨9, 1, 304⟩⟩, ⟨.F, 27, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_396 :
    leafCheck 203 9 (⟨⟨551, 7, 256⟩, ⟨54, 1, 64⟩, ⟨4, 1, 152⟩⟩, ⟨.F, 27, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_397 :
    leafCheck 203 9 (⟨⟨272, 7, 128⟩, ⟨55, 1, 64⟩, ⟨4, 1, 152⟩⟩, ⟨.C, 18, 11, .R⟩) = true := by
  decide +kernel

theorem lk203_398 :
    leafCheck 203 9 (⟨⟨272, 7, 128⟩, ⟨27, 1, 32⟩, ⟨5, 1, 152⟩⟩, ⟨.C, 18, 11, .R⟩) = true := by
  decide +kernel

theorem lk203_399 :
    leafCheck 203 9 (⟨⟨279, 7, 128⟩, ⟨27, 1, 32⟩, ⟨2, 1, 76⟩⟩, ⟨.C, 19, 11, .R⟩) = true := by
  decide +kernel

end AlbertsonCert
