/- Kernel checks of library leaves 150..159 for BK constant 203/9.
Certificate data: A. Sadhu, verification archive for "A Proof of Albertson's Conjecture"
(Zenodo record 23304827, concept DOI 10.5281/zenodo.22719759). -/
import AlbertsonCert.NoKS

namespace AlbertsonCert

theorem lk203_150 :
    leafCheck 203 9 (⟨⟨4317, 7, 2048⟩, ⟨438, 1, 512⟩, ⟨48, 1, 1216⟩⟩, ⟨.F, 27, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_151 :
    leafCheck 203 9 (⟨⟨2155, 7, 1024⟩, ⟨439, 1, 512⟩, ⟨48, 1, 1216⟩⟩, ⟨.F, 27, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_152 :
    leafCheck 203 9 (⟨⟨2155, 7, 1024⟩, ⟨219, 1, 256⟩, ⟨49, 1, 1216⟩⟩, ⟨.F, 27, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_153 :
    leafCheck 203 9 (⟨⟨2148, 7, 1024⟩, ⟨218, 1, 256⟩, ⟨25, 1, 608⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_154 :
    leafCheck 203 9 (⟨⟨2155, 7, 1024⟩, ⟨436, 1, 512⟩, ⟨50, 1, 1216⟩⟩, ⟨.C, 17, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_155 :
    leafCheck 203 9 (⟨⟨2155, 7, 1024⟩, ⟨437, 1, 512⟩, ⟨50, 1, 1216⟩⟩, ⟨.C, 16, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_156 :
    leafCheck 203 9 (⟨⟨2155, 7, 1024⟩, ⟨218, 1, 256⟩, ⟨51, 1, 1216⟩⟩, ⟨.C, 16, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_157 :
    leafCheck 203 9 (⟨⟨1074, 7, 512⟩, ⟨219, 1, 256⟩, ⟨25, 1, 608⟩⟩, ⟨.C, 16, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_158 :
    leafCheck 203 9 (⟨⟨1081, 7, 512⟩, ⟨109, 1, 128⟩, ⟨12, 1, 304⟩⟩, ⟨.F, 27, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_159 :
    leafCheck 203 9 (⟨⟨1074, 7, 512⟩, ⟨216, 1, 256⟩, ⟨26, 1, 608⟩⟩, ⟨.C, 17, 10, .Q2⟩) = true := by
  decide +kernel

end AlbertsonCert
