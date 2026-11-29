/- Kernel checks of library leaves 470..479 for BK constant 203/9.
Certificate data: A. Sadhu, verification archive for "A Proof of Albertson's Conjecture"
(Zenodo record 23304827, concept DOI 10.5281/zenodo.22719759). -/
import AlbertsonCert.NoKS

namespace AlbertsonCert

theorem lk203_470 :
    leafCheck 203 9 (⟨⟨8018, 7, 4096⟩, ⟨28, 1, 32⟩, ⟨6, 1, 152⟩⟩, ⟨.C, 13, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_471 :
    leafCheck 203 9 (⟨⟨8018, 7, 4096⟩, ⟨28, 1, 32⟩, ⟨7, 1, 152⟩⟩, ⟨.C, 13, 10, .G⟩) = true := by
  decide +kernel

theorem lk203_472 :
    leafCheck 203 9 (⟨⟨8025, 7, 4096⟩, ⟨28, 1, 32⟩, ⟨6, 1, 152⟩⟩, ⟨.C, 13, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_473 :
    leafCheck 203 9 (⟨⟨8025, 7, 4096⟩, ⟨28, 1, 32⟩, ⟨7, 1, 152⟩⟩, ⟨.C, 14, 10, .G⟩) = true := by
  decide +kernel

theorem lk203_474 :
    leafCheck 203 9 (⟨⟨488, 7, 256⟩, ⟨29, 1, 32⟩, ⟨3, 1, 76⟩⟩, ⟨.C, 12, 9, .G⟩) = true := by
  decide +kernel

theorem lk203_475 :
    leafCheck 203 9 (⟨⟨990, 7, 512⟩, ⟨29, 1, 32⟩, ⟨3, 1, 76⟩⟩, ⟨.C, 13, 9, .G⟩) = true := by
  decide +kernel

theorem lk203_476 :
    leafCheck 203 9 (⟨⟨7976, 7, 4096⟩, ⟨29, 1, 32⟩, ⟨6, 1, 152⟩⟩, ⟨.C, 13, 9, .G⟩) = true := by
  decide +kernel

theorem lk203_477 :
    leafCheck 203 9 (⟨⟨7976, 7, 4096⟩, ⟨29, 1, 32⟩, ⟨7, 1, 152⟩⟩, ⟨.C, 14, 11, .D⟩) = true := by
  decide +kernel

theorem lk203_478 :
    leafCheck 203 9 (⟨⟨7983, 7, 4096⟩, ⟨29, 1, 32⟩, ⟨6, 1, 152⟩⟩, ⟨.C, 13, 9, .G⟩) = true := by
  decide +kernel

theorem lk203_479 :
    leafCheck 203 9 (⟨⟨7983, 7, 4096⟩, ⟨29, 1, 32⟩, ⟨7, 1, 152⟩⟩, ⟨.C, 14, 11, .D⟩) = true := by
  decide +kernel

end AlbertsonCert
