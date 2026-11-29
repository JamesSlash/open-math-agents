/- Kernel checks of library leaves 380..389 for BK constant 203/9.
Certificate data: A. Sadhu, verification archive for "A Proof of Albertson's Conjecture"
(Zenodo record 23304827, concept DOI 10.5281/zenodo.22719759). -/
import AlbertsonCert.NoKS

namespace AlbertsonCert

theorem lk203_380 :
    leafCheck 203 9 (⟨⟨143, 7, 64⟩, ⟨12, 1, 16⟩, ⟨1, 1, 38⟩⟩, ⟨.F, 31, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_381 :
    leafCheck 203 9 (⟨⟨272, 7, 128⟩, ⟨52, 1, 64⟩, ⟨4, 1, 152⟩⟩, ⟨.C, 18, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_382 :
    leafCheck 203 9 (⟨⟨544, 7, 256⟩, ⟨53, 1, 64⟩, ⟨4, 1, 152⟩⟩, ⟨.C, 17, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_383 :
    leafCheck 203 9 (⟨⟨551, 7, 256⟩, ⟨53, 1, 64⟩, ⟨4, 1, 152⟩⟩, ⟨.F, 27, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_384 :
    leafCheck 203 9 (⟨⟨544, 7, 256⟩, ⟨52, 1, 64⟩, ⟨5, 1, 152⟩⟩, ⟨.C, 18, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_385 :
    leafCheck 203 9 (⟨⟨551, 7, 256⟩, ⟨52, 1, 64⟩, ⟨10, 1, 304⟩⟩, ⟨.C, 18, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_386 :
    leafCheck 203 9 (⟨⟨551, 7, 256⟩, ⟨52, 1, 64⟩, ⟨11, 1, 304⟩⟩, ⟨.F, 28, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_387 :
    leafCheck 203 9 (⟨⟨544, 7, 256⟩, ⟨53, 1, 64⟩, ⟨10, 1, 304⟩⟩, ⟨.C, 17, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_388 :
    leafCheck 203 9 (⟨⟨544, 7, 256⟩, ⟨106, 1, 128⟩, ⟨11, 1, 304⟩⟩, ⟨.C, 17, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_389 :
    leafCheck 203 9 (⟨⟨1088, 7, 512⟩, ⟨107, 1, 128⟩, ⟨11, 1, 304⟩⟩, ⟨.C, 17, 10, .Q2⟩) = true := by
  decide +kernel

end AlbertsonCert
