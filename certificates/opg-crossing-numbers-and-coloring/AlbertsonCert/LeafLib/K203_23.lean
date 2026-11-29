/- Kernel checks of library leaves 230..239 for BK constant 203/9.
Certificate data: A. Sadhu, verification archive for "A Proof of Albertson's Conjecture"
(Zenodo record 23304827, concept DOI 10.5281/zenodo.22719759). -/
import AlbertsonCert.NoKS

namespace AlbertsonCert

theorem lk203_230 :
    leafCheck 203 9 (⟨⟨251, 7, 128⟩, ⟨59, 1, 64⟩, ⟨6, 1, 152⟩⟩, ⟨.C, 15, 10, .G⟩) = true := by
  decide +kernel

theorem lk203_231 :
    leafCheck 203 9 (⟨⟨251, 7, 128⟩, ⟨29, 1, 32⟩, ⟨7, 1, 152⟩⟩, ⟨.C, 15, 10, .G⟩) = true := by
  decide +kernel

theorem lk203_232 :
    leafCheck 203 9 (⟨⟨258, 7, 128⟩, ⟨28, 1, 32⟩, ⟨4, 1, 152⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_233 :
    leafCheck 203 9 (⟨⟨516, 7, 256⟩, ⟨56, 1, 64⟩, ⟨5, 1, 152⟩⟩, ⟨.C, 15, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_234 :
    leafCheck 203 9 (⟨⟨523, 7, 256⟩, ⟨56, 1, 64⟩, ⟨10, 1, 304⟩⟩, ⟨.C, 15, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_235 :
    leafCheck 203 9 (⟨⟨523, 7, 256⟩, ⟨112, 1, 128⟩, ⟨11, 1, 304⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_236 :
    leafCheck 203 9 (⟨⟨1046, 7, 512⟩, ⟨113, 1, 128⟩, ⟨11, 1, 304⟩⟩, ⟨.C, 16, 11, .Q2⟩) = true := by
  decide +kernel

theorem lk203_237 :
    leafCheck 203 9 (⟨⟨1053, 7, 512⟩, ⟨226, 1, 256⟩, ⟨22, 1, 608⟩⟩, ⟨.C, 15, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_238 :
    leafCheck 203 9 (⟨⟨1053, 7, 512⟩, ⟨227, 1, 256⟩, ⟨22, 1, 608⟩⟩, ⟨.C, 15, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_239 :
    leafCheck 203 9 (⟨⟨1053, 7, 512⟩, ⟨113, 1, 128⟩, ⟨23, 1, 608⟩⟩, ⟨.C, 15, 10, .D⟩) = true := by
  decide +kernel

end AlbertsonCert
