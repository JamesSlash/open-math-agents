/- Kernel checks of library leaves 140..149 for BK constant 203/9.
Certificate data: A. Sadhu, verification archive for "A Proof of Albertson's Conjecture"
(Zenodo record 23304827, concept DOI 10.5281/zenodo.22719759). -/
import AlbertsonCert.NoKS

namespace AlbertsonCert

theorem lk203_140 :
    leafCheck 203 9 (⟨⟨2162, 7, 1024⟩, ⟨217, 1, 256⟩, ⟨24, 1, 608⟩⟩, ⟨.C, 17, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_141 :
    leafCheck 203 9 (⟨⟨2169, 7, 1024⟩, ⟨217, 1, 256⟩, ⟨24, 1, 608⟩⟩, ⟨.F, 27, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_142 :
    leafCheck 203 9 (⟨⟨1081, 7, 512⟩, ⟨108, 1, 128⟩, ⟨25, 1, 608⟩⟩, ⟨.C, 17, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_143 :
    leafCheck 203 9 (⟨⟨2148, 7, 1024⟩, ⟨218, 1, 256⟩, ⟨24, 1, 608⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_144 :
    leafCheck 203 9 (⟨⟨2155, 7, 1024⟩, ⟨218, 1, 256⟩, ⟨48, 1, 1216⟩⟩, ⟨.C, 17, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_145 :
    leafCheck 203 9 (⟨⟨2155, 7, 1024⟩, ⟨436, 1, 512⟩, ⟨49, 1, 1216⟩⟩, ⟨.C, 17, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_146 :
    leafCheck 203 9 (⟨⟨4310, 7, 2048⟩, ⟨437, 1, 512⟩, ⟨49, 1, 1216⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_147 :
    leafCheck 203 9 (⟨⟨4317, 7, 2048⟩, ⟨437, 1, 512⟩, ⟨49, 1, 1216⟩⟩, ⟨.F, 27, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_148 :
    leafCheck 203 9 (⟨⟨2148, 7, 1024⟩, ⟨219, 1, 256⟩, ⟨24, 1, 608⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_149 :
    leafCheck 203 9 (⟨⟨4310, 7, 2048⟩, ⟨438, 1, 512⟩, ⟨48, 1, 1216⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

end AlbertsonCert
