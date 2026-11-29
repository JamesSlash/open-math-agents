/- Kernel checks of library leaves 250..259 for BK constant 203/9.
Certificate data: A. Sadhu, verification archive for "A Proof of Albertson's Conjecture"
(Zenodo record 23304827, concept DOI 10.5281/zenodo.22719759). -/
import AlbertsonCert.NoKS

namespace AlbertsonCert

theorem lk203_250 :
    leafCheck 203 9 (⟨⟨1060, 7, 512⟩, ⟨114, 1, 128⟩, ⟨8, 1, 304⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_251 :
    leafCheck 203 9 (⟨⟨1067, 7, 512⟩, ⟨114, 1, 128⟩, ⟨8, 1, 304⟩⟩, ⟨.C, 17, 11, .R⟩) = true := by
  decide +kernel

theorem lk203_252 :
    leafCheck 203 9 (⟨⟨530, 7, 256⟩, ⟨115, 1, 128⟩, ⟨8, 1, 304⟩⟩, ⟨.C, 16, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_253 :
    leafCheck 203 9 (⟨⟨530, 7, 256⟩, ⟨57, 1, 64⟩, ⟨9, 1, 304⟩⟩, ⟨.C, 16, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_254 :
    leafCheck 203 9 (⟨⟨537, 7, 256⟩, ⟨57, 1, 64⟩, ⟨4, 1, 152⟩⟩, ⟨.C, 17, 11, .R⟩) = true := by
  decide +kernel

theorem lk203_255 :
    leafCheck 203 9 (⟨⟨1060, 7, 512⟩, ⟨112, 1, 128⟩, ⟨10, 1, 304⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_256 :
    leafCheck 203 9 (⟨⟨1067, 7, 512⟩, ⟨224, 1, 256⟩, ⟨20, 1, 608⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_257 :
    leafCheck 203 9 (⟨⟨1067, 7, 512⟩, ⟨225, 1, 256⟩, ⟨20, 1, 608⟩⟩, ⟨.C, 16, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_258 :
    leafCheck 203 9 (⟨⟨1067, 7, 512⟩, ⟨112, 1, 128⟩, ⟨21, 1, 608⟩⟩, ⟨.C, 16, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_259 :
    leafCheck 203 9 (⟨⟨1060, 7, 512⟩, ⟨113, 1, 128⟩, ⟨20, 1, 608⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

end AlbertsonCert
