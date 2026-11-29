/- Kernel checks of library leaves 100..109 for BK constant 203/9.
Certificate data: A. Sadhu, verification archive for "A Proof of Albertson's Conjecture"
(Zenodo record 23304827, concept DOI 10.5281/zenodo.22719759). -/
import AlbertsonCert.NoKS

namespace AlbertsonCert

theorem lk203_100 :
    leafCheck 203 9 (⟨⟨1046, 7, 512⟩, ⟨111, 1, 128⟩, ⟨13, 1, 304⟩⟩, ⟨.C, 15, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_101 :
    leafCheck 203 9 (⟨⟨2106, 7, 1024⟩, ⟨222, 1, 256⟩, ⟨26, 1, 608⟩⟩, ⟨.C, 15, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_102 :
    leafCheck 203 9 (⟨⟨2113, 7, 1024⟩, ⟨222, 1, 256⟩, ⟨52, 1, 1216⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_103 :
    leafCheck 203 9 (⟨⟨2113, 7, 1024⟩, ⟨222, 1, 256⟩, ⟨53, 1, 1216⟩⟩, ⟨.C, 16, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_104 :
    leafCheck 203 9 (⟨⟨2106, 7, 1024⟩, ⟨223, 1, 256⟩, ⟨26, 1, 608⟩⟩, ⟨.C, 15, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_105 :
    leafCheck 203 9 (⟨⟨2113, 7, 1024⟩, ⟨223, 1, 256⟩, ⟨26, 1, 608⟩⟩, ⟨.C, 16, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_106 :
    leafCheck 203 9 (⟨⟨2106, 7, 1024⟩, ⟨222, 1, 256⟩, ⟨54, 1, 1216⟩⟩, ⟨.C, 15, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_107 :
    leafCheck 203 9 (⟨⟨2106, 7, 1024⟩, ⟨222, 1, 256⟩, ⟨55, 1, 1216⟩⟩, ⟨.C, 15, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_108 :
    leafCheck 203 9 (⟨⟨2113, 7, 1024⟩, ⟨222, 1, 256⟩, ⟨27, 1, 608⟩⟩, ⟨.C, 16, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_109 :
    leafCheck 203 9 (⟨⟨1053, 7, 512⟩, ⟨223, 1, 256⟩, ⟨27, 1, 608⟩⟩, ⟨.C, 15, 10, .D⟩) = true := by
  decide +kernel

end AlbertsonCert
