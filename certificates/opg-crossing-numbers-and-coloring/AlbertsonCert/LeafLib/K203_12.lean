/- Kernel checks of library leaves 120..129 for BK constant 203/9.
Certificate data: A. Sadhu, verification archive for "A Proof of Albertson's Conjecture"
(Zenodo record 23304827, concept DOI 10.5281/zenodo.22719759). -/
import AlbertsonCert.NoKS

namespace AlbertsonCert

theorem lk203_120 :
    leafCheck 203 9 (⟨⟨1032, 7, 512⟩, ⟨111, 1, 128⟩, ⟨31, 1, 608⟩⟩, ⟨.C, 15, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_121 :
    leafCheck 203 9 (⟨⟨1039, 7, 512⟩, ⟨111, 1, 128⟩, ⟨15, 1, 304⟩⟩, ⟨.C, 16, 11, .D⟩) = true := by
  decide +kernel

theorem lk203_122 :
    leafCheck 203 9 (⟨⟨1046, 7, 512⟩, ⟨110, 1, 128⟩, ⟨14, 1, 304⟩⟩, ⟨.C, 15, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_123 :
    leafCheck 203 9 (⟨⟨2106, 7, 1024⟩, ⟨220, 1, 256⟩, ⟨28, 1, 608⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_124 :
    leafCheck 203 9 (⟨⟨2113, 7, 1024⟩, ⟨220, 1, 256⟩, ⟨28, 1, 608⟩⟩, ⟨.C, 16, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_125 :
    leafCheck 203 9 (⟨⟨2106, 7, 1024⟩, ⟨221, 1, 256⟩, ⟨56, 1, 1216⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_126 :
    leafCheck 203 9 (⟨⟨2106, 7, 1024⟩, ⟨221, 1, 256⟩, ⟨57, 1, 1216⟩⟩, ⟨.C, 15, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_127 :
    leafCheck 203 9 (⟨⟨2113, 7, 1024⟩, ⟨221, 1, 256⟩, ⟨28, 1, 608⟩⟩, ⟨.C, 16, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_128 :
    leafCheck 203 9 (⟨⟨2106, 7, 1024⟩, ⟨220, 1, 256⟩, ⟨58, 1, 1216⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_129 :
    leafCheck 203 9 (⟨⟨2106, 7, 1024⟩, ⟨220, 1, 256⟩, ⟨59, 1, 1216⟩⟩, ⟨.C, 15, 10, .D⟩) = true := by
  decide +kernel

end AlbertsonCert
