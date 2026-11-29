/- Kernel checks of library leaves 330..339 for BK constant 203/9.
Certificate data: A. Sadhu, verification archive for "A Proof of Albertson's Conjecture"
(Zenodo record 23304827, concept DOI 10.5281/zenodo.22719759). -/
import AlbertsonCert.NoKS

namespace AlbertsonCert

theorem lk203_330 :
    leafCheck 203 9 (⟨⟨286, 7, 128⟩, ⟨49, 1, 64⟩, ⟨2, 1, 152⟩⟩, ⟨.F, 28, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_331 :
    leafCheck 203 9 (⟨⟨286, 7, 128⟩, ⟨24, 1, 32⟩, ⟨3, 1, 152⟩⟩, ⟨.F, 29, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_332 :
    leafCheck 203 9 (⟨⟨293, 7, 128⟩, ⟨24, 1, 32⟩, ⟨1, 1, 76⟩⟩, ⟨.F, 30, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_333 :
    leafCheck 203 9 (⟨⟨143, 7, 64⟩, ⟨25, 1, 32⟩, ⟨1, 1, 76⟩⟩, ⟨.F, 30, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_334 :
    leafCheck 203 9 (⟨⟨272, 7, 128⟩, ⟨26, 1, 32⟩, ⟨0, 1, 76⟩⟩, ⟨.C, 18, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_335 :
    leafCheck 203 9 (⟨⟨279, 7, 128⟩, ⟨52, 1, 64⟩, ⟨0, 1, 152⟩⟩, ⟨.C, 18, 9, .Q2⟩) = true := by
  decide +kernel

theorem lk203_336 :
    leafCheck 203 9 (⟨⟨279, 7, 128⟩, ⟨53, 1, 64⟩, ⟨0, 1, 152⟩⟩, ⟨.C, 19, 10, .R⟩) = true := by
  decide +kernel

theorem lk203_337 :
    leafCheck 203 9 (⟨⟨558, 7, 256⟩, ⟨52, 1, 64⟩, ⟨1, 1, 152⟩⟩, ⟨.C, 19, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_338 :
    leafCheck 203 9 (⟨⟨565, 7, 256⟩, ⟨52, 1, 64⟩, ⟨1, 1, 152⟩⟩, ⟨.F, 27, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_339 :
    leafCheck 203 9 (⟨⟨279, 7, 128⟩, ⟨53, 1, 64⟩, ⟨1, 1, 152⟩⟩, ⟨.F, 27, 0, .R⟩) = true := by
  decide +kernel

end AlbertsonCert
