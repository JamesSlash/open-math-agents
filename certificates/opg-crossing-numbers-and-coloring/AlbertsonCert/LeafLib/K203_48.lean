/- Kernel checks of library leaves 480..489 for BK constant 203/9.
Certificate data: A. Sadhu, verification archive for "A Proof of Albertson's Conjecture"
(Zenodo record 23304827, concept DOI 10.5281/zenodo.22719759). -/
import AlbertsonCert.NoKS

namespace AlbertsonCert

theorem lk203_480 :
    leafCheck 203 9 (⟨⟨7990, 7, 4096⟩, ⟨29, 1, 32⟩, ⟨6, 1, 152⟩⟩, ⟨.C, 13, 9, .G⟩) = true := by
  decide +kernel

theorem lk203_481 :
    leafCheck 203 9 (⟨⟨7990, 7, 4096⟩, ⟨29, 1, 32⟩, ⟨7, 1, 152⟩⟩, ⟨.C, 14, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_482 :
    leafCheck 203 9 (⟨⟨7997, 7, 4096⟩, ⟨29, 1, 32⟩, ⟨3, 1, 76⟩⟩, ⟨.C, 13, 9, .G⟩) = true := by
  decide +kernel

theorem lk203_483 :
    leafCheck 203 9 (⟨⟨8004, 7, 4096⟩, ⟨29, 1, 32⟩, ⟨6, 1, 152⟩⟩, ⟨.C, 14, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_484 :
    leafCheck 203 9 (⟨⟨8004, 7, 4096⟩, ⟨29, 1, 32⟩, ⟨7, 1, 152⟩⟩, ⟨.C, 14, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_485 :
    leafCheck 203 9 (⟨⟨8011, 7, 4096⟩, ⟨29, 1, 32⟩, ⟨6, 1, 152⟩⟩, ⟨.C, 14, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_486 :
    leafCheck 203 9 (⟨⟨8011, 7, 4096⟩, ⟨29, 1, 32⟩, ⟨7, 1, 152⟩⟩, ⟨.C, 14, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_487 :
    leafCheck 203 9 (⟨⟨8018, 7, 4096⟩, ⟨29, 1, 32⟩, ⟨6, 1, 152⟩⟩, ⟨.C, 14, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_488 :
    leafCheck 203 9 (⟨⟨8018, 7, 4096⟩, ⟨29, 1, 32⟩, ⟨7, 1, 152⟩⟩, ⟨.C, 14, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_489 :
    leafCheck 203 9 (⟨⟨8025, 7, 4096⟩, ⟨29, 1, 32⟩, ⟨6, 1, 152⟩⟩, ⟨.C, 14, 10, .Q2⟩) = true := by
  decide +kernel

end AlbertsonCert
