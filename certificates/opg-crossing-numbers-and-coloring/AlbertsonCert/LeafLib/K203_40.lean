/- Kernel checks of library leaves 400..409 for BK constant 203/9.
Certificate data: A. Sadhu, verification archive for "A Proof of Albertson's Conjecture"
(Zenodo record 23304827, concept DOI 10.5281/zenodo.22719759). -/
import AlbertsonCert.NoKS

namespace AlbertsonCert

theorem lk203_400 :
    leafCheck 203 9 (⟨⟨544, 7, 256⟩, ⟨52, 1, 64⟩, ⟨12, 1, 304⟩⟩, ⟨.C, 18, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_401 :
    leafCheck 203 9 (⟨⟨544, 7, 256⟩, ⟨104, 1, 128⟩, ⟨13, 1, 304⟩⟩, ⟨.C, 17, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_402 :
    leafCheck 203 9 (⟨⟨1088, 7, 512⟩, ⟨105, 1, 128⟩, ⟨13, 1, 304⟩⟩, ⟨.C, 17, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_403 :
    leafCheck 203 9 (⟨⟨1095, 7, 512⟩, ⟨105, 1, 128⟩, ⟨13, 1, 304⟩⟩, ⟨.F, 28, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_404 :
    leafCheck 203 9 (⟨⟨551, 7, 256⟩, ⟨52, 1, 64⟩, ⟨6, 1, 152⟩⟩, ⟨.F, 28, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_405 :
    leafCheck 203 9 (⟨⟨1088, 7, 512⟩, ⟨106, 1, 128⟩, ⟨12, 1, 304⟩⟩, ⟨.C, 17, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_406 :
    leafCheck 203 9 (⟨⟨1095, 7, 512⟩, ⟨106, 1, 128⟩, ⟨12, 1, 304⟩⟩, ⟨.F, 27, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_407 :
    leafCheck 203 9 (⟨⟨544, 7, 256⟩, ⟨107, 1, 128⟩, ⟨12, 1, 304⟩⟩, ⟨.F, 27, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_408 :
    leafCheck 203 9 (⟨⟨544, 7, 256⟩, ⟨53, 1, 64⟩, ⟨13, 1, 304⟩⟩, ⟨.C, 17, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_409 :
    leafCheck 203 9 (⟨⟨551, 7, 256⟩, ⟨53, 1, 64⟩, ⟨6, 1, 152⟩⟩, ⟨.F, 28, 0, .R⟩) = true := by
  decide +kernel

end AlbertsonCert
