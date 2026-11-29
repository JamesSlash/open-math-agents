/- Kernel checks of library leaves 50..59 for BK constant 203/9.
Certificate data: A. Sadhu, verification archive for "A Proof of Albertson's Conjecture"
(Zenodo record 23304827, concept DOI 10.5281/zenodo.22719759). -/
import AlbertsonCert.NoKS

namespace AlbertsonCert

theorem lk203_50 :
    leafCheck 203 9 (⟨⟨530, 7, 256⟩, ⟨55, 1, 64⟩, ⟨10, 1, 304⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_51 :
    leafCheck 203 9 (⟨⟨530, 7, 256⟩, ⟨110, 1, 128⟩, ⟨11, 1, 304⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_52 :
    leafCheck 203 9 (⟨⟨1060, 7, 512⟩, ⟨111, 1, 128⟩, ⟨11, 1, 304⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_53 :
    leafCheck 203 9 (⟨⟨1067, 7, 512⟩, ⟨111, 1, 128⟩, ⟨11, 1, 304⟩⟩, ⟨.C, 16, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_54 :
    leafCheck 203 9 (⟨⟨1074, 7, 512⟩, ⟨110, 1, 128⟩, ⟨10, 1, 304⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_55 :
    leafCheck 203 9 (⟨⟨1081, 7, 512⟩, ⟨110, 1, 128⟩, ⟨10, 1, 304⟩⟩, ⟨.F, 27, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_56 :
    leafCheck 203 9 (⟨⟨1074, 7, 512⟩, ⟨222, 1, 256⟩, ⟨20, 1, 608⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_57 :
    leafCheck 203 9 (⟨⟨1074, 7, 512⟩, ⟨223, 1, 256⟩, ⟨20, 1, 608⟩⟩, ⟨.C, 17, 11, .R⟩) = true := by
  decide +kernel

theorem lk203_58 :
    leafCheck 203 9 (⟨⟨1074, 7, 512⟩, ⟨111, 1, 128⟩, ⟨21, 1, 608⟩⟩, ⟨.C, 16, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_59 :
    leafCheck 203 9 (⟨⟨1081, 7, 512⟩, ⟨111, 1, 128⟩, ⟨10, 1, 304⟩⟩, ⟨.C, 17, 11, .R⟩) = true := by
  decide +kernel

end AlbertsonCert
