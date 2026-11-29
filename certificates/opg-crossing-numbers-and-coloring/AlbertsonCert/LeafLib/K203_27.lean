/- Kernel checks of library leaves 270..279 for BK constant 203/9.
Certificate data: A. Sadhu, verification archive for "A Proof of Albertson's Conjecture"
(Zenodo record 23304827, concept DOI 10.5281/zenodo.22719759). -/
import AlbertsonCert.NoKS

namespace AlbertsonCert

theorem lk203_270 :
    leafCheck 203 9 (⟨⟨258, 7, 128⟩, ⟨29, 1, 32⟩, ⟨5, 1, 152⟩⟩, ⟨.C, 15, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_271 :
    leafCheck 203 9 (⟨⟨265, 7, 128⟩, ⟨29, 1, 32⟩, ⟨2, 1, 76⟩⟩, ⟨.C, 17, 10, .R⟩) = true := by
  decide +kernel

theorem lk203_272 :
    leafCheck 203 9 (⟨⟨516, 7, 256⟩, ⟨56, 1, 64⟩, ⟨12, 1, 304⟩⟩, ⟨.C, 15, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_273 :
    leafCheck 203 9 (⟨⟨516, 7, 256⟩, ⟨112, 1, 128⟩, ⟨13, 1, 304⟩⟩, ⟨.C, 15, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_274 :
    leafCheck 203 9 (⟨⟨1032, 7, 512⟩, ⟨113, 1, 128⟩, ⟨13, 1, 304⟩⟩, ⟨.C, 15, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_275 :
    leafCheck 203 9 (⟨⟨1039, 7, 512⟩, ⟨113, 1, 128⟩, ⟨13, 1, 304⟩⟩, ⟨.C, 15, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_276 :
    leafCheck 203 9 (⟨⟨1046, 7, 512⟩, ⟨112, 1, 128⟩, ⟨12, 1, 304⟩⟩, ⟨.C, 15, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_277 :
    leafCheck 203 9 (⟨⟨1053, 7, 512⟩, ⟨224, 1, 256⟩, ⟨24, 1, 608⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_278 :
    leafCheck 203 9 (⟨⟨1053, 7, 512⟩, ⟨225, 1, 256⟩, ⟨24, 1, 608⟩⟩, ⟨.C, 15, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_279 :
    leafCheck 203 9 (⟨⟨1053, 7, 512⟩, ⟨112, 1, 128⟩, ⟨25, 1, 608⟩⟩, ⟨.C, 15, 10, .D⟩) = true := by
  decide +kernel

end AlbertsonCert
