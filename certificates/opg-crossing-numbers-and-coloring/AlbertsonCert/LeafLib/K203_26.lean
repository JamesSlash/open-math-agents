/- Kernel checks of library leaves 260..269 for BK constant 203/9.
Certificate data: A. Sadhu, verification archive for "A Proof of Albertson's Conjecture"
(Zenodo record 23304827, concept DOI 10.5281/zenodo.22719759). -/
import AlbertsonCert.NoKS

namespace AlbertsonCert

theorem lk203_260 :
    leafCheck 203 9 (⟨⟨1060, 7, 512⟩, ⟨113, 1, 128⟩, ⟨21, 1, 608⟩⟩, ⟨.C, 16, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_261 :
    leafCheck 203 9 (⟨⟨1067, 7, 512⟩, ⟨113, 1, 128⟩, ⟨10, 1, 304⟩⟩, ⟨.C, 16, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_262 :
    leafCheck 203 9 (⟨⟨1060, 7, 512⟩, ⟨224, 1, 256⟩, ⟨22, 1, 608⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_263 :
    leafCheck 203 9 (⟨⟨1060, 7, 512⟩, ⟨225, 1, 256⟩, ⟨22, 1, 608⟩⟩, ⟨.C, 16, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_264 :
    leafCheck 203 9 (⟨⟨1060, 7, 512⟩, ⟨112, 1, 128⟩, ⟨23, 1, 608⟩⟩, ⟨.C, 16, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_265 :
    leafCheck 203 9 (⟨⟨1067, 7, 512⟩, ⟨112, 1, 128⟩, ⟨11, 1, 304⟩⟩, ⟨.C, 16, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_266 :
    leafCheck 203 9 (⟨⟨530, 7, 256⟩, ⟨113, 1, 128⟩, ⟨11, 1, 304⟩⟩, ⟨.C, 16, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_267 :
    leafCheck 203 9 (⟨⟨537, 7, 256⟩, ⟨56, 1, 64⟩, ⟨5, 1, 152⟩⟩, ⟨.C, 17, 11, .R⟩) = true := by
  decide +kernel

theorem lk203_268 :
    leafCheck 203 9 (⟨⟨265, 7, 128⟩, ⟨57, 1, 64⟩, ⟨5, 1, 152⟩⟩, ⟨.C, 16, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_269 :
    leafCheck 203 9 (⟨⟨258, 7, 128⟩, ⟨29, 1, 32⟩, ⟨4, 1, 152⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

end AlbertsonCert
