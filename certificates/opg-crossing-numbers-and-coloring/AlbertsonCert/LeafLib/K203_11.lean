/- Kernel checks of library leaves 110..119 for BK constant 203/9.
Certificate data: A. Sadhu, verification archive for "A Proof of Albertson's Conjecture"
(Zenodo record 23304827, concept DOI 10.5281/zenodo.22719759). -/
import AlbertsonCert.NoKS

namespace AlbertsonCert

theorem lk203_110 :
    leafCheck 203 9 (⟨⟨516, 7, 256⟩, ⟨54, 1, 64⟩, ⟨7, 1, 152⟩⟩, ⟨.C, 15, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_111 :
    leafCheck 203 9 (⟨⟨523, 7, 256⟩, ⟨54, 1, 64⟩, ⟨14, 1, 304⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_112 :
    leafCheck 203 9 (⟨⟨523, 7, 256⟩, ⟨108, 1, 128⟩, ⟨15, 1, 304⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_113 :
    leafCheck 203 9 (⟨⟨1046, 7, 512⟩, ⟨109, 1, 128⟩, ⟨30, 1, 608⟩⟩, ⟨.C, 15, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_114 :
    leafCheck 203 9 (⟨⟨1046, 7, 512⟩, ⟨218, 1, 256⟩, ⟨31, 1, 608⟩⟩, ⟨.C, 15, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_115 :
    leafCheck 203 9 (⟨⟨1046, 7, 512⟩, ⟨219, 1, 256⟩, ⟨31, 1, 608⟩⟩, ⟨.C, 15, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_116 :
    leafCheck 203 9 (⟨⟨1053, 7, 512⟩, ⟨109, 1, 128⟩, ⟨15, 1, 304⟩⟩, ⟨.C, 16, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_117 :
    leafCheck 203 9 (⟨⟨516, 7, 256⟩, ⟨55, 1, 64⟩, ⟨14, 1, 304⟩⟩, ⟨.C, 15, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_118 :
    leafCheck 203 9 (⟨⟨516, 7, 256⟩, ⟨110, 1, 128⟩, ⟨15, 1, 304⟩⟩, ⟨.C, 16, 11, .Q2⟩) = true := by
  decide +kernel

theorem lk203_119 :
    leafCheck 203 9 (⟨⟨1032, 7, 512⟩, ⟨111, 1, 128⟩, ⟨30, 1, 608⟩⟩, ⟨.C, 15, 10, .Q2⟩) = true := by
  decide +kernel

end AlbertsonCert
