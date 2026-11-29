/- Kernel checks of library leaves 430..439 for BK constant 203/9.
Certificate data: A. Sadhu, verification archive for "A Proof of Albertson's Conjecture"
(Zenodo record 23304827, concept DOI 10.5281/zenodo.22719759). -/
import AlbertsonCert.NoKS

namespace AlbertsonCert

theorem lk203_430 :
    leafCheck 203 9 (⟨⟨150, 7, 64⟩, ⟨21, 1, 32⟩, ⟨0, 1, 76⟩⟩, ⟨.F, 31, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_431 :
    leafCheck 203 9 (⟨⟨150, 7, 64⟩, ⟨20, 1, 32⟩, ⟨1, 1, 76⟩⟩, ⟨.F, 32, 0, .Q2⟩) = true := by
  decide +kernel

theorem lk203_432 :
    leafCheck 203 9 (⟨⟨150, 7, 64⟩, ⟨21, 1, 32⟩, ⟨1, 1, 76⟩⟩, ⟨.F, 32, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_433 :
    leafCheck 203 9 (⟨⟨157, 7, 64⟩, ⟨10, 1, 16⟩, ⟨0, 1, 38⟩⟩, ⟨.F, 34, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_434 :
    leafCheck 203 9 (⟨⟨75, 7, 32⟩, ⟨11, 1, 16⟩, ⟨0, 1, 38⟩⟩, ⟨.F, 32, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_435 :
    leafCheck 203 9 (⟨⟨150, 7, 64⟩, ⟨20, 1, 32⟩, ⟨2, 1, 76⟩⟩, ⟨.F, 32, 0, .Q2⟩) = true := by
  decide +kernel

theorem lk203_436 :
    leafCheck 203 9 (⟨⟨150, 7, 64⟩, ⟨21, 1, 32⟩, ⟨2, 1, 76⟩⟩, ⟨.F, 34, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_437 :
    leafCheck 203 9 (⟨⟨150, 7, 64⟩, ⟨10, 1, 16⟩, ⟨3, 1, 76⟩⟩, ⟨.F, 35, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_438 :
    leafCheck 203 9 (⟨⟨157, 7, 64⟩, ⟨10, 1, 16⟩, ⟨1, 1, 38⟩⟩, ⟨.F, 36, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_439 :
    leafCheck 203 9 (⟨⟨75, 7, 32⟩, ⟨11, 1, 16⟩, ⟨1, 1, 38⟩⟩, ⟨.F, 35, 0, .R⟩) = true := by
  decide +kernel

end AlbertsonCert
