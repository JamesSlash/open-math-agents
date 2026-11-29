/- Kernel checks of library leaves 40..49 for BK constant 203/9.
Certificate data: A. Sadhu, verification archive for "A Proof of Albertson's Conjecture"
(Zenodo record 23304827, concept DOI 10.5281/zenodo.22719759). -/
import AlbertsonCert.NoKS

namespace AlbertsonCert

theorem lk203_40 :
    leafCheck 203 9 (⟨⟨537, 7, 256⟩, ⟨108, 1, 128⟩, ⟨11, 1, 304⟩⟩, ⟨.C, 17, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_41 :
    leafCheck 203 9 (⟨⟨1074, 7, 512⟩, ⟨109, 1, 128⟩, ⟨22, 1, 608⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_42 :
    leafCheck 203 9 (⟨⟨1074, 7, 512⟩, ⟨218, 1, 256⟩, ⟨23, 1, 608⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_43 :
    leafCheck 203 9 (⟨⟨2148, 7, 1024⟩, ⟨219, 1, 256⟩, ⟨23, 1, 608⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_44 :
    leafCheck 203 9 (⟨⟨2155, 7, 1024⟩, ⟨219, 1, 256⟩, ⟨46, 1, 1216⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_45 :
    leafCheck 203 9 (⟨⟨2155, 7, 1024⟩, ⟨438, 1, 512⟩, ⟨47, 1, 1216⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_46 :
    leafCheck 203 9 (⟨⟨2155, 7, 1024⟩, ⟨439, 1, 512⟩, ⟨47, 1, 1216⟩⟩, ⟨.F, 27, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_47 :
    leafCheck 203 9 (⟨⟨1081, 7, 512⟩, ⟨218, 1, 256⟩, ⟨22, 1, 608⟩⟩, ⟨.C, 17, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_48 :
    leafCheck 203 9 (⟨⟨1081, 7, 512⟩, ⟨219, 1, 256⟩, ⟨22, 1, 608⟩⟩, ⟨.F, 27, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_49 :
    leafCheck 203 9 (⟨⟨1081, 7, 512⟩, ⟨109, 1, 128⟩, ⟨23, 1, 608⟩⟩, ⟨.F, 27, 0, .R⟩) = true := by
  decide +kernel

end AlbertsonCert
