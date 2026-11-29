/- Kernel checks of library leaves 350..359 for BK constant 203/9.
Certificate data: A. Sadhu, verification archive for "A Proof of Albertson's Conjecture"
(Zenodo record 23304827, concept DOI 10.5281/zenodo.22719759). -/
import AlbertsonCert.NoKS

namespace AlbertsonCert

theorem lk203_350 :
    leafCheck 203 9 (⟨⟨551, 7, 256⟩, ⟨55, 1, 64⟩, ⟨2, 1, 152⟩⟩, ⟨.C, 17, 10, .R⟩) = true := by
  decide +kernel

theorem lk203_351 :
    leafCheck 203 9 (⟨⟨544, 7, 256⟩, ⟨54, 1, 64⟩, ⟨3, 1, 152⟩⟩, ⟨.C, 17, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_352 :
    leafCheck 203 9 (⟨⟨551, 7, 256⟩, ⟨54, 1, 64⟩, ⟨3, 1, 152⟩⟩, ⟨.F, 26, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_353 :
    leafCheck 203 9 (⟨⟨272, 7, 128⟩, ⟨55, 1, 64⟩, ⟨3, 1, 152⟩⟩, ⟨.C, 17, 10, .R⟩) = true := by
  decide +kernel

theorem lk203_354 :
    leafCheck 203 9 (⟨⟨279, 7, 128⟩, ⟨27, 1, 32⟩, ⟨1, 1, 76⟩⟩, ⟨.C, 18, 10, .R⟩) = true := by
  decide +kernel

theorem lk203_355 :
    leafCheck 203 9 (⟨⟨143, 7, 64⟩, ⟨13, 1, 16⟩, ⟨0, 1, 38⟩⟩, ⟨.C, 20, 10, .R⟩) = true := by
  decide +kernel

theorem lk203_356 :
    leafCheck 203 9 (⟨⟨136, 7, 64⟩, ⟨24, 1, 32⟩, ⟨2, 1, 76⟩⟩, ⟨.C, 19, 9, .Q2⟩) = true := by
  decide +kernel

theorem lk203_357 :
    leafCheck 203 9 (⟨⟨272, 7, 128⟩, ⟨25, 1, 32⟩, ⟨2, 1, 76⟩⟩, ⟨.C, 17, 9, .Q2⟩) = true := by
  decide +kernel

theorem lk203_358 :
    leafCheck 203 9 (⟨⟨558, 7, 256⟩, ⟨50, 1, 64⟩, ⟨4, 1, 152⟩⟩, ⟨.C, 19, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_359 :
    leafCheck 203 9 (⟨⟨565, 7, 256⟩, ⟨50, 1, 64⟩, ⟨4, 1, 152⟩⟩, ⟨.F, 29, 0, .R⟩) = true := by
  decide +kernel

end AlbertsonCert
