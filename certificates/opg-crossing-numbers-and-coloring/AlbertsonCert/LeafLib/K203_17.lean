/- Kernel checks of library leaves 170..179 for BK constant 203/9.
Certificate data: A. Sadhu, verification archive for "A Proof of Albertson's Conjecture"
(Zenodo record 23304827, concept DOI 10.5281/zenodo.22719759). -/
import AlbertsonCert.NoKS

namespace AlbertsonCert

theorem lk203_170 :
    leafCheck 203 9 (⟨⟨1060, 7, 512⟩, ⟨223, 1, 256⟩, ⟨24, 1, 608⟩⟩, ⟨.C, 16, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_171 :
    leafCheck 203 9 (⟨⟨1060, 7, 512⟩, ⟨111, 1, 128⟩, ⟨25, 1, 608⟩⟩, ⟨.C, 16, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_172 :
    leafCheck 203 9 (⟨⟨1067, 7, 512⟩, ⟨111, 1, 128⟩, ⟨12, 1, 304⟩⟩, ⟨.C, 16, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_173 :
    leafCheck 203 9 (⟨⟨1060, 7, 512⟩, ⟨220, 1, 256⟩, ⟨26, 1, 608⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_174 :
    leafCheck 203 9 (⟨⟨1060, 7, 512⟩, ⟨221, 1, 256⟩, ⟨26, 1, 608⟩⟩, ⟨.C, 16, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_175 :
    leafCheck 203 9 (⟨⟨1060, 7, 512⟩, ⟨110, 1, 128⟩, ⟨27, 1, 608⟩⟩, ⟨.C, 16, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_176 :
    leafCheck 203 9 (⟨⟨1067, 7, 512⟩, ⟨110, 1, 128⟩, ⟨13, 1, 304⟩⟩, ⟨.C, 16, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_177 :
    leafCheck 203 9 (⟨⟨530, 7, 256⟩, ⟨111, 1, 128⟩, ⟨13, 1, 304⟩⟩, ⟨.C, 16, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_178 :
    leafCheck 203 9 (⟨⟨537, 7, 256⟩, ⟨55, 1, 64⟩, ⟨6, 1, 152⟩⟩, ⟨.C, 16, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_179 :
    leafCheck 203 9 (⟨⟨265, 7, 128⟩, ⟨27, 1, 32⟩, ⟨7, 1, 152⟩⟩, ⟨.C, 16, 10, .D⟩) = true := by
  decide +kernel

end AlbertsonCert
