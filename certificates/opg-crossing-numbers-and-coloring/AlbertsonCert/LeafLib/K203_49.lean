/- Kernel checks of library leaves 490..491 for BK constant 203/9.
Certificate data: A. Sadhu, verification archive for "A Proof of Albertson's Conjecture"
(Zenodo record 23304827, concept DOI 10.5281/zenodo.22719759). -/
import AlbertsonCert.NoKS

namespace AlbertsonCert

theorem lk203_490 :
    leafCheck 203 9 (⟨⟨8025, 7, 4096⟩, ⟨29, 1, 32⟩, ⟨7, 1, 152⟩⟩, ⟨.C, 14, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_491 :
    leafCheck 203 9 (⟨⟨122, 7, 64⟩, ⟨15, 1, 16⟩, ⟨1, 1, 38⟩⟩, ⟨.C, 14, 10, .D⟩) = true := by
  decide +kernel

end AlbertsonCert
