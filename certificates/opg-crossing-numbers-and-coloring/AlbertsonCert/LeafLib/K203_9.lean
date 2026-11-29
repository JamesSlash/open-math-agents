/- Kernel checks of library leaves 90..99 for BK constant 203/9.
Certificate data: A. Sadhu, verification archive for "A Proof of Albertson's Conjecture"
(Zenodo record 23304827, concept DOI 10.5281/zenodo.22719759). -/
import AlbertsonCert.NoKS

namespace AlbertsonCert

theorem lk203_90 :
    leafCheck 203 9 (⟨⟨1053, 7, 512⟩, ⟨111, 1, 128⟩, ⟨24, 1, 608⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_91 :
    leafCheck 203 9 (⟨⟨1053, 7, 512⟩, ⟨222, 1, 256⟩, ⟨25, 1, 608⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_92 :
    leafCheck 203 9 (⟨⟨2106, 7, 1024⟩, ⟨223, 1, 256⟩, ⟨25, 1, 608⟩⟩, ⟨.C, 15, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_93 :
    leafCheck 203 9 (⟨⟨2113, 7, 1024⟩, ⟨223, 1, 256⟩, ⟨50, 1, 1216⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_94 :
    leafCheck 203 9 (⟨⟨2113, 7, 1024⟩, ⟨223, 1, 256⟩, ⟨51, 1, 1216⟩⟩, ⟨.C, 16, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_95 :
    leafCheck 203 9 (⟨⟨1046, 7, 512⟩, ⟨110, 1, 128⟩, ⟨13, 1, 304⟩⟩, ⟨.C, 15, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_96 :
    leafCheck 203 9 (⟨⟨1053, 7, 512⟩, ⟨110, 1, 128⟩, ⟨26, 1, 608⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_97 :
    leafCheck 203 9 (⟨⟨1053, 7, 512⟩, ⟨220, 1, 256⟩, ⟨27, 1, 608⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_98 :
    leafCheck 203 9 (⟨⟨2106, 7, 1024⟩, ⟨221, 1, 256⟩, ⟨27, 1, 608⟩⟩, ⟨.C, 15, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_99 :
    leafCheck 203 9 (⟨⟨2113, 7, 1024⟩, ⟨221, 1, 256⟩, ⟨27, 1, 608⟩⟩, ⟨.C, 16, 10, .D⟩) = true := by
  decide +kernel

end AlbertsonCert
