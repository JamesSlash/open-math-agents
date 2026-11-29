/- Kernel checks of library leaves 80..89 for BK constant 203/9.
Certificate data: A. Sadhu, verification archive for "A Proof of Albertson's Conjecture"
(Zenodo record 23304827, concept DOI 10.5281/zenodo.22719759). -/
import AlbertsonCert.NoKS

namespace AlbertsonCert

theorem lk203_80 :
    leafCheck 203 9 (⟨⟨1074, 7, 512⟩, ⟨214, 1, 256⟩, ⟨28, 1, 608⟩⟩, ⟨.C, 17, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_81 :
    leafCheck 203 9 (⟨⟨2148, 7, 1024⟩, ⟨215, 1, 256⟩, ⟨28, 1, 608⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_82 :
    leafCheck 203 9 (⟨⟨2155, 7, 1024⟩, ⟨215, 1, 256⟩, ⟨28, 1, 608⟩⟩, ⟨.C, 17, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_83 :
    leafCheck 203 9 (⟨⟨1074, 7, 512⟩, ⟨107, 1, 128⟩, ⟨29, 1, 608⟩⟩, ⟨.C, 17, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_84 :
    leafCheck 203 9 (⟨⟨1081, 7, 512⟩, ⟨107, 1, 128⟩, ⟨14, 1, 304⟩⟩, ⟨.C, 17, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_85 :
    leafCheck 203 9 (⟨⟨537, 7, 256⟩, ⟨53, 1, 64⟩, ⟨15, 1, 304⟩⟩, ⟨.C, 17, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_86 :
    leafCheck 203 9 (⟨⟨258, 7, 128⟩, ⟨54, 1, 64⟩, ⟨6, 1, 152⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_87 :
    leafCheck 203 9 (⟨⟨516, 7, 256⟩, ⟨55, 1, 64⟩, ⟨6, 1, 152⟩⟩, ⟨.C, 16, 11, .Q2⟩) = true := by
  decide +kernel

theorem lk203_88 :
    leafCheck 203 9 (⟨⟨523, 7, 256⟩, ⟨110, 1, 128⟩, ⟨12, 1, 304⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_89 :
    leafCheck 203 9 (⟨⟨1046, 7, 512⟩, ⟨111, 1, 128⟩, ⟨12, 1, 304⟩⟩, ⟨.C, 15, 10, .Q2⟩) = true := by
  decide +kernel

end AlbertsonCert
