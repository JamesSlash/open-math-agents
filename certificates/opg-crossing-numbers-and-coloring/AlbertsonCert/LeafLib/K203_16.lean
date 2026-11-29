/- Kernel checks of library leaves 160..169 for BK constant 203/9.
Certificate data: A. Sadhu, verification archive for "A Proof of Albertson's Conjecture"
(Zenodo record 23304827, concept DOI 10.5281/zenodo.22719759). -/
import AlbertsonCert.NoKS

namespace AlbertsonCert

theorem lk203_160 :
    leafCheck 203 9 (⟨⟨2148, 7, 1024⟩, ⟨217, 1, 256⟩, ⟨26, 1, 608⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_161 :
    leafCheck 203 9 (⟨⟨2155, 7, 1024⟩, ⟨217, 1, 256⟩, ⟨26, 1, 608⟩⟩, ⟨.C, 17, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_162 :
    leafCheck 203 9 (⟨⟨2148, 7, 1024⟩, ⟨216, 1, 256⟩, ⟨27, 1, 608⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_163 :
    leafCheck 203 9 (⟨⟨2155, 7, 1024⟩, ⟨216, 1, 256⟩, ⟨27, 1, 608⟩⟩, ⟨.C, 17, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_164 :
    leafCheck 203 9 (⟨⟨1074, 7, 512⟩, ⟨217, 1, 256⟩, ⟨27, 1, 608⟩⟩, ⟨.C, 16, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_165 :
    leafCheck 203 9 (⟨⟨1081, 7, 512⟩, ⟨108, 1, 128⟩, ⟨13, 1, 304⟩⟩, ⟨.C, 17, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_166 :
    leafCheck 203 9 (⟨⟨537, 7, 256⟩, ⟨109, 1, 128⟩, ⟨13, 1, 304⟩⟩, ⟨.C, 16, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_167 :
    leafCheck 203 9 (⟨⟨1060, 7, 512⟩, ⟨110, 1, 128⟩, ⟨12, 1, 304⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_168 :
    leafCheck 203 9 (⟨⟨1067, 7, 512⟩, ⟨110, 1, 128⟩, ⟨12, 1, 304⟩⟩, ⟨.C, 16, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_169 :
    leafCheck 203 9 (⟨⟨1060, 7, 512⟩, ⟨222, 1, 256⟩, ⟨24, 1, 608⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

end AlbertsonCert
