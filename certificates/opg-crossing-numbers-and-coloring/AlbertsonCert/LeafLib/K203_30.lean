/- Kernel checks of library leaves 300..309 for BK constant 203/9.
Certificate data: A. Sadhu, verification archive for "A Proof of Albertson's Conjecture"
(Zenodo record 23304827, concept DOI 10.5281/zenodo.22719759). -/
import AlbertsonCert.NoKS

namespace AlbertsonCert

theorem lk203_300 :
    leafCheck 203 9 (⟨⟨286, 7, 128⟩, ⟨23, 1, 32⟩, ⟨0, 1, 76⟩⟩, ⟨.F, 28, 0, .Q2⟩) = true := by
  decide +kernel

theorem lk203_301 :
    leafCheck 203 9 (⟨⟨293, 7, 128⟩, ⟨23, 1, 32⟩, ⟨0, 1, 76⟩⟩, ⟨.F, 30, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_302 :
    leafCheck 203 9 (⟨⟨143, 7, 64⟩, ⟨22, 1, 32⟩, ⟨1, 1, 76⟩⟩, ⟨.F, 30, 0, .Q2⟩) = true := by
  decide +kernel

theorem lk203_303 :
    leafCheck 203 9 (⟨⟨286, 7, 128⟩, ⟨23, 1, 32⟩, ⟨1, 1, 76⟩⟩, ⟨.F, 29, 0, .Q2⟩) = true := by
  decide +kernel

theorem lk203_304 :
    leafCheck 203 9 (⟨⟨293, 7, 128⟩, ⟨23, 1, 32⟩, ⟨1, 1, 76⟩⟩, ⟨.F, 30, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_305 :
    leafCheck 203 9 (⟨⟨68, 7, 32⟩, ⟨10, 1, 16⟩, ⟨1, 1, 38⟩⟩, ⟨.F, 31, 0, .Q2⟩) = true := by
  decide +kernel

theorem lk203_306 :
    leafCheck 203 9 (⟨⟨136, 7, 64⟩, ⟨11, 1, 16⟩, ⟨1, 1, 38⟩⟩, ⟨.F, 30, 0, .Q2⟩) = true := by
  decide +kernel

theorem lk203_307 :
    leafCheck 203 9 (⟨⟨143, 7, 64⟩, ⟨22, 1, 32⟩, ⟨2, 1, 76⟩⟩, ⟨.F, 30, 0, .Q2⟩) = true := by
  decide +kernel

theorem lk203_308 :
    leafCheck 203 9 (⟨⟨286, 7, 128⟩, ⟨23, 1, 32⟩, ⟨4, 1, 152⟩⟩, ⟨.F, 29, 0, .Q2⟩) = true := by
  decide +kernel

theorem lk203_309 :
    leafCheck 203 9 (⟨⟨286, 7, 128⟩, ⟨46, 1, 64⟩, ⟨5, 1, 152⟩⟩, ⟨.F, 30, 0, .Q2⟩) = true := by
  decide +kernel

end AlbertsonCert
