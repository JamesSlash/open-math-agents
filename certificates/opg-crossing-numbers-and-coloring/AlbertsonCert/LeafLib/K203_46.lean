/- Kernel checks of library leaves 460..469 for BK constant 203/9.
Certificate data: A. Sadhu, verification archive for "A Proof of Albertson's Conjecture"
(Zenodo record 23304827, concept DOI 10.5281/zenodo.22719759). -/
import AlbertsonCert.NoKS

namespace AlbertsonCert

theorem lk203_460 :
    leafCheck 203 9 (⟨⟨89, 7, 32⟩, ⟨1, 1, 4⟩, ⟨0, 1, 19⟩⟩, ⟨.F, 41, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_461 :
    leafCheck 203 9 (⟨⟨89, 7, 32⟩, ⟨2, 1, 4⟩, ⟨0, 1, 19⟩⟩, ⟨.F, 40, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_462 :
    leafCheck 203 9 (⟨⟨89, 7, 32⟩, ⟨3, 1, 4⟩, ⟨0, 1, 19⟩⟩, ⟨.C, 31, 10, .R⟩) = true := by
  decide +kernel

theorem lk203_463 :
    leafCheck 203 9 (⟨⟨488, 7, 256⟩, ⟨28, 1, 32⟩, ⟨3, 1, 76⟩⟩, ⟨.C, 13, 9, .G⟩) = true := by
  decide +kernel

theorem lk203_464 :
    leafCheck 203 9 (⟨⟨990, 7, 512⟩, ⟨28, 1, 32⟩, ⟨3, 1, 76⟩⟩, ⟨.C, 13, 10, .G⟩) = true := by
  decide +kernel

theorem lk203_465 :
    leafCheck 203 9 (⟨⟨1994, 7, 1024⟩, ⟨28, 1, 32⟩, ⟨3, 1, 76⟩⟩, ⟨.C, 14, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_466 :
    leafCheck 203 9 (⟨⟨8004, 7, 4096⟩, ⟨28, 1, 32⟩, ⟨6, 1, 152⟩⟩, ⟨.C, 13, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_467 :
    leafCheck 203 9 (⟨⟨8004, 7, 4096⟩, ⟨28, 1, 32⟩, ⟨7, 1, 152⟩⟩, ⟨.C, 13, 10, .G⟩) = true := by
  decide +kernel

theorem lk203_468 :
    leafCheck 203 9 (⟨⟨8011, 7, 4096⟩, ⟨28, 1, 32⟩, ⟨6, 1, 152⟩⟩, ⟨.C, 13, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_469 :
    leafCheck 203 9 (⟨⟨8011, 7, 4096⟩, ⟨28, 1, 32⟩, ⟨7, 1, 152⟩⟩, ⟨.C, 13, 10, .G⟩) = true := by
  decide +kernel

end AlbertsonCert
