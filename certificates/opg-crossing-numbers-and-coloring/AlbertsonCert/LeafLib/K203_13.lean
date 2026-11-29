/- Kernel checks of library leaves 130..139 for BK constant 203/9.
Certificate data: A. Sadhu, verification archive for "A Proof of Albertson's Conjecture"
(Zenodo record 23304827, concept DOI 10.5281/zenodo.22719759). -/
import AlbertsonCert.NoKS

namespace AlbertsonCert

theorem lk203_130 :
    leafCheck 203 9 (⟨⟨2113, 7, 1024⟩, ⟨220, 1, 256⟩, ⟨29, 1, 608⟩⟩, ⟨.C, 16, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_131 :
    leafCheck 203 9 (⟨⟨1053, 7, 512⟩, ⟨221, 1, 256⟩, ⟨29, 1, 608⟩⟩, ⟨.C, 15, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_132 :
    leafCheck 203 9 (⟨⟨523, 7, 256⟩, ⟨111, 1, 128⟩, ⟨14, 1, 304⟩⟩, ⟨.C, 15, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_133 :
    leafCheck 203 9 (⟨⟨523, 7, 256⟩, ⟨55, 1, 64⟩, ⟨15, 1, 304⟩⟩, ⟨.C, 15, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_134 :
    leafCheck 203 9 (⟨⟨530, 7, 256⟩, ⟨54, 1, 64⟩, ⟨12, 1, 304⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_135 :
    leafCheck 203 9 (⟨⟨530, 7, 256⟩, ⟨108, 1, 128⟩, ⟨13, 1, 304⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_136 :
    leafCheck 203 9 (⟨⟨1060, 7, 512⟩, ⟨109, 1, 128⟩, ⟨13, 1, 304⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_137 :
    leafCheck 203 9 (⟨⟨1067, 7, 512⟩, ⟨109, 1, 128⟩, ⟨13, 1, 304⟩⟩, ⟨.C, 16, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_138 :
    leafCheck 203 9 (⟨⟨1074, 7, 512⟩, ⟨108, 1, 128⟩, ⟨12, 1, 304⟩⟩, ⟨.C, 17, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_139 :
    leafCheck 203 9 (⟨⟨1081, 7, 512⟩, ⟨216, 1, 256⟩, ⟨24, 1, 608⟩⟩, ⟨.C, 17, 10, .Q2⟩) = true := by
  decide +kernel

end AlbertsonCert
