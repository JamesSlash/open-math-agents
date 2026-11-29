/- Kernel checks of library leaves 220..229 for BK constant 203/9.
Certificate data: A. Sadhu, verification archive for "A Proof of Albertson's Conjecture"
(Zenodo record 23304827, concept DOI 10.5281/zenodo.22719759). -/
import AlbertsonCert.NoKS

namespace AlbertsonCert

theorem lk203_220 :
    leafCheck 203 9 (⟨⟨1025, 7, 512⟩, ⟨113, 1, 128⟩, ⟨15, 1, 304⟩⟩, ⟨.C, 15, 11, .D⟩) = true := by
  decide +kernel

theorem lk203_221 :
    leafCheck 203 9 (⟨⟨502, 7, 256⟩, ⟨57, 1, 64⟩, ⟨7, 1, 152⟩⟩, ⟨.C, 15, 11, .G⟩) = true := by
  decide +kernel

theorem lk203_222 :
    leafCheck 203 9 (⟨⟨1018, 7, 512⟩, ⟨114, 1, 128⟩, ⟨28, 1, 608⟩⟩, ⟨.C, 15, 11, .Q2⟩) = true := by
  decide +kernel

theorem lk203_223 :
    leafCheck 203 9 (⟨⟨1018, 7, 512⟩, ⟨114, 1, 128⟩, ⟨29, 1, 608⟩⟩, ⟨.C, 15, 11, .G⟩) = true := by
  decide +kernel

theorem lk203_224 :
    leafCheck 203 9 (⟨⟨1025, 7, 512⟩, ⟨114, 1, 128⟩, ⟨14, 1, 304⟩⟩, ⟨.C, 15, 11, .D⟩) = true := by
  decide +kernel

theorem lk203_225 :
    leafCheck 203 9 (⟨⟨509, 7, 256⟩, ⟨115, 1, 128⟩, ⟨14, 1, 304⟩⟩, ⟨.C, 15, 11, .D⟩) = true := by
  decide +kernel

theorem lk203_226 :
    leafCheck 203 9 (⟨⟨509, 7, 256⟩, ⟨57, 1, 64⟩, ⟨15, 1, 304⟩⟩, ⟨.C, 15, 11, .D⟩) = true := by
  decide +kernel

theorem lk203_227 :
    leafCheck 203 9 (⟨⟨244, 7, 128⟩, ⟨29, 1, 32⟩, ⟨3, 1, 76⟩⟩, ⟨.C, 14, 11, .G⟩) = true := by
  decide +kernel

theorem lk203_228 :
    leafCheck 203 9 (⟨⟨502, 7, 256⟩, ⟨58, 1, 64⟩, ⟨6, 1, 152⟩⟩, ⟨.C, 15, 11, .G⟩) = true := by
  decide +kernel

theorem lk203_229 :
    leafCheck 203 9 (⟨⟨509, 7, 256⟩, ⟨58, 1, 64⟩, ⟨6, 1, 152⟩⟩, ⟨.C, 15, 10, .D⟩) = true := by
  decide +kernel

end AlbertsonCert
