/- Kernel checks of library leaves 420..429 for BK constant 203/9.
Certificate data: A. Sadhu, verification archive for "A Proof of Albertson's Conjecture"
(Zenodo record 23304827, concept DOI 10.5281/zenodo.22719759). -/
import AlbertsonCert.NoKS

namespace AlbertsonCert

theorem lk203_420 :
    leafCheck 203 9 (⟨⟨75, 7, 32⟩, ⟨0, 1, 8⟩, ⟨0, 1, 19⟩⟩, ⟨.F, 40, 0, .Q3⟩) = true := by
  decide +kernel

theorem lk203_421 :
    leafCheck 203 9 (⟨⟨75, 7, 32⟩, ⟨1, 1, 8⟩, ⟨0, 1, 19⟩⟩, ⟨.F, 37, 0, .Q2⟩) = true := by
  decide +kernel

theorem lk203_422 :
    leafCheck 203 9 (⟨⟨75, 7, 32⟩, ⟨1, 1, 4⟩, ⟨0, 1, 19⟩⟩, ⟨.F, 37, 0, .Q2⟩) = true := by
  decide +kernel

theorem lk203_423 :
    leafCheck 203 9 (⟨⟨75, 7, 32⟩, ⟨8, 1, 16⟩, ⟨0, 1, 38⟩⟩, ⟨.F, 34, 0, .Q2⟩) = true := by
  decide +kernel

theorem lk203_424 :
    leafCheck 203 9 (⟨⟨150, 7, 64⟩, ⟨9, 1, 16⟩, ⟨0, 1, 38⟩⟩, ⟨.F, 32, 0, .Q2⟩) = true := by
  decide +kernel

theorem lk203_425 :
    leafCheck 203 9 (⟨⟨157, 7, 64⟩, ⟨9, 1, 16⟩, ⟨0, 1, 38⟩⟩, ⟨.F, 34, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_426 :
    leafCheck 203 9 (⟨⟨75, 7, 32⟩, ⟨8, 1, 16⟩, ⟨1, 1, 38⟩⟩, ⟨.F, 36, 0, .Q2⟩) = true := by
  decide +kernel

theorem lk203_427 :
    leafCheck 203 9 (⟨⟨150, 7, 64⟩, ⟨9, 1, 16⟩, ⟨1, 1, 38⟩⟩, ⟨.F, 34, 0, .Q2⟩) = true := by
  decide +kernel

theorem lk203_428 :
    leafCheck 203 9 (⟨⟨157, 7, 64⟩, ⟨9, 1, 16⟩, ⟨1, 1, 38⟩⟩, ⟨.F, 37, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_429 :
    leafCheck 203 9 (⟨⟨150, 7, 64⟩, ⟨20, 1, 32⟩, ⟨0, 1, 76⟩⟩, ⟨.F, 31, 0, .Q2⟩) = true := by
  decide +kernel

end AlbertsonCert
