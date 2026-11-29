/- Kernel checks of library leaves 240..249 for BK constant 203/9.
Certificate data: A. Sadhu, verification archive for "A Proof of Albertson's Conjecture"
(Zenodo record 23304827, concept DOI 10.5281/zenodo.22719759). -/
import AlbertsonCert.NoKS

namespace AlbertsonCert

theorem lk203_240 :
    leafCheck 203 9 (⟨⟨516, 7, 256⟩, ⟨57, 1, 64⟩, ⟨5, 1, 152⟩⟩, ⟨.C, 15, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_241 :
    leafCheck 203 9 (⟨⟨523, 7, 256⟩, ⟨57, 1, 64⟩, ⟨5, 1, 152⟩⟩, ⟨.C, 15, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_242 :
    leafCheck 203 9 (⟨⟨530, 7, 256⟩, ⟨56, 1, 64⟩, ⟨8, 1, 304⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_243 :
    leafCheck 203 9 (⟨⟨530, 7, 256⟩, ⟨112, 1, 128⟩, ⟨9, 1, 304⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_244 :
    leafCheck 203 9 (⟨⟨1060, 7, 512⟩, ⟨113, 1, 128⟩, ⟨9, 1, 304⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_245 :
    leafCheck 203 9 (⟨⟨1067, 7, 512⟩, ⟨113, 1, 128⟩, ⟨9, 1, 304⟩⟩, ⟨.C, 16, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_246 :
    leafCheck 203 9 (⟨⟨1074, 7, 512⟩, ⟨112, 1, 128⟩, ⟨8, 1, 304⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_247 :
    leafCheck 203 9 (⟨⟨1081, 7, 512⟩, ⟨112, 1, 128⟩, ⟨8, 1, 304⟩⟩, ⟨.C, 16, 10, .R⟩) = true := by
  decide +kernel

theorem lk203_248 :
    leafCheck 203 9 (⟨⟨537, 7, 256⟩, ⟨113, 1, 128⟩, ⟨8, 1, 304⟩⟩, ⟨.C, 17, 11, .R⟩) = true := by
  decide +kernel

theorem lk203_249 :
    leafCheck 203 9 (⟨⟨537, 7, 256⟩, ⟨56, 1, 64⟩, ⟨9, 1, 304⟩⟩, ⟨.C, 17, 11, .R⟩) = true := by
  decide +kernel

end AlbertsonCert
