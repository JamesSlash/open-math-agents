/- Kernel checks of library leaves 70..79 for BK constant 203/9.
Certificate data: A. Sadhu, verification archive for "A Proof of Albertson's Conjecture"
(Zenodo record 23304827, concept DOI 10.5281/zenodo.22719759). -/
import AlbertsonCert.NoKS

namespace AlbertsonCert

theorem lk203_70 :
    leafCheck 203 9 (⟨⟨530, 7, 256⟩, ⟨53, 1, 64⟩, ⟨6, 1, 152⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_71 :
    leafCheck 203 9 (⟨⟨537, 7, 256⟩, ⟨53, 1, 64⟩, ⟨12, 1, 304⟩⟩, ⟨.C, 17, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_72 :
    leafCheck 203 9 (⟨⟨537, 7, 256⟩, ⟨106, 1, 128⟩, ⟨13, 1, 304⟩⟩, ⟨.C, 17, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_73 :
    leafCheck 203 9 (⟨⟨1074, 7, 512⟩, ⟨107, 1, 128⟩, ⟨13, 1, 304⟩⟩, ⟨.C, 17, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_74 :
    leafCheck 203 9 (⟨⟨1081, 7, 512⟩, ⟨107, 1, 128⟩, ⟨13, 1, 304⟩⟩, ⟨.C, 17, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_75 :
    leafCheck 203 9 (⟨⟨265, 7, 128⟩, ⟨52, 1, 64⟩, ⟨7, 1, 152⟩⟩, ⟨.C, 17, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_76 :
    leafCheck 203 9 (⟨⟨530, 7, 256⟩, ⟨53, 1, 64⟩, ⟨14, 1, 304⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_77 :
    leafCheck 203 9 (⟨⟨530, 7, 256⟩, ⟨106, 1, 128⟩, ⟨15, 1, 304⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_78 :
    leafCheck 203 9 (⟨⟨530, 7, 256⟩, ⟨107, 1, 128⟩, ⟨15, 1, 304⟩⟩, ⟨.C, 16, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_79 :
    leafCheck 203 9 (⟨⟨537, 7, 256⟩, ⟨106, 1, 128⟩, ⟨14, 1, 304⟩⟩, ⟨.C, 17, 10, .Q2⟩) = true := by
  decide +kernel

end AlbertsonCert
