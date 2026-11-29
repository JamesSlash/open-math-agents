/- Kernel checks of library leaves 210..219 for BK constant 203/9.
Certificate data: A. Sadhu, verification archive for "A Proof of Albertson's Conjecture"
(Zenodo record 23304827, concept DOI 10.5281/zenodo.22719759). -/
import AlbertsonCert.NoKS

namespace AlbertsonCert

theorem lk203_210 :
    leafCheck 203 9 (⟨⟨1018, 7, 512⟩, ⟨112, 1, 128⟩, ⟨15, 1, 304⟩⟩, ⟨.C, 15, 11, .Q2⟩) = true := by
  decide +kernel

theorem lk203_211 :
    leafCheck 203 9 (⟨⟨1025, 7, 512⟩, ⟨224, 1, 256⟩, ⟨30, 1, 608⟩⟩, ⟨.C, 15, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_212 :
    leafCheck 203 9 (⟨⟨2050, 7, 1024⟩, ⟨225, 1, 256⟩, ⟨30, 1, 608⟩⟩, ⟨.C, 15, 11, .Q2⟩) = true := by
  decide +kernel

theorem lk203_213 :
    leafCheck 203 9 (⟨⟨2057, 7, 1024⟩, ⟨225, 1, 256⟩, ⟨30, 1, 608⟩⟩, ⟨.C, 15, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_214 :
    leafCheck 203 9 (⟨⟨2050, 7, 1024⟩, ⟨224, 1, 256⟩, ⟨31, 1, 608⟩⟩, ⟨.C, 15, 11, .Q2⟩) = true := by
  decide +kernel

theorem lk203_215 :
    leafCheck 203 9 (⟨⟨2057, 7, 1024⟩, ⟨224, 1, 256⟩, ⟨31, 1, 608⟩⟩, ⟨.C, 15, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_216 :
    leafCheck 203 9 (⟨⟨1025, 7, 512⟩, ⟨225, 1, 256⟩, ⟨31, 1, 608⟩⟩, ⟨.C, 15, 11, .D⟩) = true := by
  decide +kernel

theorem lk203_217 :
    leafCheck 203 9 (⟨⟨1018, 7, 512⟩, ⟨226, 1, 256⟩, ⟨30, 1, 608⟩⟩, ⟨.C, 15, 11, .Q2⟩) = true := by
  decide +kernel

theorem lk203_218 :
    leafCheck 203 9 (⟨⟨1018, 7, 512⟩, ⟨227, 1, 256⟩, ⟨30, 1, 608⟩⟩, ⟨.C, 15, 11, .D⟩) = true := by
  decide +kernel

theorem lk203_219 :
    leafCheck 203 9 (⟨⟨1018, 7, 512⟩, ⟨113, 1, 128⟩, ⟨31, 1, 608⟩⟩, ⟨.C, 15, 11, .D⟩) = true := by
  decide +kernel

end AlbertsonCert
