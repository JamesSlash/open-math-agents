/- Kernel checks of library leaves 60..69 for BK constant 203/9.
Certificate data: A. Sadhu, verification archive for "A Proof of Albertson's Conjecture"
(Zenodo record 23304827, concept DOI 10.5281/zenodo.22719759). -/
import AlbertsonCert.NoKS

namespace AlbertsonCert

theorem lk203_60 :
    leafCheck 203 9 (⟨⟨2148, 7, 1024⟩, ⟨220, 1, 256⟩, ⟨22, 1, 608⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_61 :
    leafCheck 203 9 (⟨⟨2155, 7, 1024⟩, ⟨220, 1, 256⟩, ⟨22, 1, 608⟩⟩, ⟨.F, 27, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_62 :
    leafCheck 203 9 (⟨⟨1074, 7, 512⟩, ⟨221, 1, 256⟩, ⟨22, 1, 608⟩⟩, ⟨.C, 16, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_63 :
    leafCheck 203 9 (⟨⟨2148, 7, 1024⟩, ⟨220, 1, 256⟩, ⟨23, 1, 608⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_64 :
    leafCheck 203 9 (⟨⟨2155, 7, 1024⟩, ⟨220, 1, 256⟩, ⟨23, 1, 608⟩⟩, ⟨.F, 27, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_65 :
    leafCheck 203 9 (⟨⟨1074, 7, 512⟩, ⟨221, 1, 256⟩, ⟨23, 1, 608⟩⟩, ⟨.C, 16, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_66 :
    leafCheck 203 9 (⟨⟨1081, 7, 512⟩, ⟨110, 1, 128⟩, ⟨11, 1, 304⟩⟩, ⟨.F, 27, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_67 :
    leafCheck 203 9 (⟨⟨537, 7, 256⟩, ⟨111, 1, 128⟩, ⟨11, 1, 304⟩⟩, ⟨.C, 17, 11, .R⟩) = true := by
  decide +kernel

theorem lk203_68 :
    leafCheck 203 9 (⟨⟨258, 7, 128⟩, ⟨26, 1, 32⟩, ⟨3, 1, 76⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_69 :
    leafCheck 203 9 (⟨⟨265, 7, 128⟩, ⟨52, 1, 64⟩, ⟨6, 1, 152⟩⟩, ⟨.C, 17, 10, .Q2⟩) = true := by
  decide +kernel

end AlbertsonCert
