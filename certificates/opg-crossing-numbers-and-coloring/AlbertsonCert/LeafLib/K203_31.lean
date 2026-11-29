/- Kernel checks of library leaves 310..319 for BK constant 203/9.
Certificate data: A. Sadhu, verification archive for "A Proof of Albertson's Conjecture"
(Zenodo record 23304827, concept DOI 10.5281/zenodo.22719759). -/
import AlbertsonCert.NoKS

namespace AlbertsonCert

theorem lk203_310 :
    leafCheck 203 9 (⟨⟨286, 7, 128⟩, ⟨47, 1, 64⟩, ⟨5, 1, 152⟩⟩, ⟨.F, 30, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_311 :
    leafCheck 203 9 (⟨⟨293, 7, 128⟩, ⟨23, 1, 32⟩, ⟨2, 1, 76⟩⟩, ⟨.F, 32, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_312 :
    leafCheck 203 9 (⟨⟨286, 7, 128⟩, ⟨22, 1, 32⟩, ⟨3, 1, 76⟩⟩, ⟨.F, 30, 0, .Q2⟩) = true := by
  decide +kernel

theorem lk203_313 :
    leafCheck 203 9 (⟨⟨293, 7, 128⟩, ⟨22, 1, 32⟩, ⟨3, 1, 76⟩⟩, ⟨.F, 33, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_314 :
    leafCheck 203 9 (⟨⟨286, 7, 128⟩, ⟨46, 1, 64⟩, ⟨6, 1, 152⟩⟩, ⟨.F, 30, 0, .Q2⟩) = true := by
  decide +kernel

theorem lk203_315 :
    leafCheck 203 9 (⟨⟨286, 7, 128⟩, ⟨47, 1, 64⟩, ⟨6, 1, 152⟩⟩, ⟨.F, 31, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_316 :
    leafCheck 203 9 (⟨⟨286, 7, 128⟩, ⟨23, 1, 32⟩, ⟨7, 1, 152⟩⟩, ⟨.F, 30, 0, .D⟩) = true := by
  decide +kernel

theorem lk203_317 :
    leafCheck 203 9 (⟨⟨293, 7, 128⟩, ⟨23, 1, 32⟩, ⟨3, 1, 76⟩⟩, ⟨.F, 32, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_318 :
    leafCheck 203 9 (⟨⟨136, 7, 64⟩, ⟨24, 1, 32⟩, ⟨0, 1, 76⟩⟩, ⟨.F, 27, 0, .Q2⟩) = true := by
  decide +kernel

theorem lk203_319 :
    leafCheck 203 9 (⟨⟨136, 7, 64⟩, ⟨25, 1, 32⟩, ⟨0, 1, 76⟩⟩, ⟨.C, 18, 9, .Q2⟩) = true := by
  decide +kernel

end AlbertsonCert
