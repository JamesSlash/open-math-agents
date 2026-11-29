/- Kernel checks of library leaves 30..39 for BK constant 203/9.
Certificate data: A. Sadhu, verification archive for "A Proof of Albertson's Conjecture"
(Zenodo record 23304827, concept DOI 10.5281/zenodo.22719759). -/
import AlbertsonCert.NoKS

namespace AlbertsonCert

theorem lk203_30 :
    leafCheck 203 9 (⟨⟨530, 7, 256⟩, ⟨55, 1, 64⟩, ⟨4, 1, 152⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_31 :
    leafCheck 203 9 (⟨⟨537, 7, 256⟩, ⟨110, 1, 128⟩, ⟨8, 1, 304⟩⟩, ⟨.C, 17, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_32 :
    leafCheck 203 9 (⟨⟨1074, 7, 512⟩, ⟨111, 1, 128⟩, ⟨8, 1, 304⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_33 :
    leafCheck 203 9 (⟨⟨1081, 7, 512⟩, ⟨111, 1, 128⟩, ⟨8, 1, 304⟩⟩, ⟨.C, 17, 10, .R⟩) = true := by
  decide +kernel

theorem lk203_34 :
    leafCheck 203 9 (⟨⟨1074, 7, 512⟩, ⟨110, 1, 128⟩, ⟨9, 1, 304⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_35 :
    leafCheck 203 9 (⟨⟨1081, 7, 512⟩, ⟨110, 1, 128⟩, ⟨9, 1, 304⟩⟩, ⟨.F, 26, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_36 :
    leafCheck 203 9 (⟨⟨1074, 7, 512⟩, ⟨111, 1, 128⟩, ⟨9, 1, 304⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_37 :
    leafCheck 203 9 (⟨⟨1081, 7, 512⟩, ⟨111, 1, 128⟩, ⟨9, 1, 304⟩⟩, ⟨.C, 17, 10, .R⟩) = true := by
  decide +kernel

theorem lk203_38 :
    leafCheck 203 9 (⟨⟨530, 7, 256⟩, ⟨54, 1, 64⟩, ⟨5, 1, 152⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_39 :
    leafCheck 203 9 (⟨⟨537, 7, 256⟩, ⟨54, 1, 64⟩, ⟨10, 1, 304⟩⟩, ⟨.C, 17, 10, .Q2⟩) = true := by
  decide +kernel

end AlbertsonCert
