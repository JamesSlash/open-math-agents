/- Kernel checks of library leaves 280..289 for BK constant 203/9.
Certificate data: A. Sadhu, verification archive for "A Proof of Albertson's Conjecture"
(Zenodo record 23304827, concept DOI 10.5281/zenodo.22719759). -/
import AlbertsonCert.NoKS

namespace AlbertsonCert

theorem lk203_280 :
    leafCheck 203 9 (⟨⟨523, 7, 256⟩, ⟨113, 1, 128⟩, ⟨12, 1, 304⟩⟩, ⟨.C, 16, 11, .D⟩) = true := by
  decide +kernel

theorem lk203_281 :
    leafCheck 203 9 (⟨⟨523, 7, 256⟩, ⟨56, 1, 64⟩, ⟨13, 1, 304⟩⟩, ⟨.C, 15, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_282 :
    leafCheck 203 9 (⟨⟨258, 7, 128⟩, ⟨57, 1, 64⟩, ⟨6, 1, 152⟩⟩, ⟨.C, 15, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_283 :
    leafCheck 203 9 (⟨⟨1032, 7, 512⟩, ⟨112, 1, 128⟩, ⟨28, 1, 608⟩⟩, ⟨.C, 15, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_284 :
    leafCheck 203 9 (⟨⟨1032, 7, 512⟩, ⟨112, 1, 128⟩, ⟨29, 1, 608⟩⟩, ⟨.C, 15, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_285 :
    leafCheck 203 9 (⟨⟨1039, 7, 512⟩, ⟨112, 1, 128⟩, ⟨14, 1, 304⟩⟩, ⟨.C, 15, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_286 :
    leafCheck 203 9 (⟨⟨516, 7, 256⟩, ⟨113, 1, 128⟩, ⟨14, 1, 304⟩⟩, ⟨.C, 15, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_287 :
    leafCheck 203 9 (⟨⟨516, 7, 256⟩, ⟨56, 1, 64⟩, ⟨15, 1, 304⟩⟩, ⟨.C, 15, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_288 :
    leafCheck 203 9 (⟨⟨523, 7, 256⟩, ⟨56, 1, 64⟩, ⟨7, 1, 152⟩⟩, ⟨.C, 16, 11, .D⟩) = true := by
  decide +kernel

theorem lk203_289 :
    leafCheck 203 9 (⟨⟨258, 7, 128⟩, ⟨57, 1, 64⟩, ⟨7, 1, 152⟩⟩, ⟨.C, 16, 11, .D⟩) = true := by
  decide +kernel

end AlbertsonCert
