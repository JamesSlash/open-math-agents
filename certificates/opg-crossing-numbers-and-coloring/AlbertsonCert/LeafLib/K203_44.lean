/- Kernel checks of library leaves 440..449 for BK constant 203/9.
Certificate data: A. Sadhu, verification archive for "A Proof of Albertson's Conjecture"
(Zenodo record 23304827, concept DOI 10.5281/zenodo.22719759). -/
import AlbertsonCert.NoKS

namespace AlbertsonCert

theorem lk203_440 :
    leafCheck 203 9 (⟨⟨75, 7, 32⟩, ⟨12, 1, 16⟩, ⟨0, 1, 38⟩⟩, ⟨.F, 30, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_441 :
    leafCheck 203 9 (⟨⟨75, 7, 32⟩, ⟨13, 1, 16⟩, ⟨0, 1, 38⟩⟩, ⟨.C, 21, 9, .R⟩) = true := by
  decide +kernel

theorem lk203_442 :
    leafCheck 203 9 (⟨⟨75, 7, 32⟩, ⟨12, 1, 16⟩, ⟨1, 1, 38⟩⟩, ⟨.F, 33, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_443 :
    leafCheck 203 9 (⟨⟨75, 7, 32⟩, ⟨13, 1, 16⟩, ⟨1, 1, 38⟩⟩, ⟨.C, 23, 10, .R⟩) = true := by
  decide +kernel

theorem lk203_444 :
    leafCheck 203 9 (⟨⟨75, 7, 32⟩, ⟨7, 1, 8⟩, ⟨0, 1, 19⟩⟩, ⟨.C, 23, 10, .R⟩) = true := by
  decide +kernel

theorem lk203_445 :
    leafCheck 203 9 (⟨⟨82, 7, 32⟩, ⟨0, 1, 4⟩, ⟨0, 1, 19⟩⟩, ⟨.F, 40, 0, .Q2⟩) = true := by
  decide +kernel

theorem lk203_446 :
    leafCheck 203 9 (⟨⟨82, 7, 32⟩, ⟨2, 1, 8⟩, ⟨0, 1, 19⟩⟩, ⟨.F, 39, 0, .Q2⟩) = true := by
  decide +kernel

theorem lk203_447 :
    leafCheck 203 9 (⟨⟨164, 7, 64⟩, ⟨6, 1, 16⟩, ⟨0, 1, 38⟩⟩, ⟨.F, 36, 0, .Q2⟩) = true := by
  decide +kernel

theorem lk203_448 :
    leafCheck 203 9 (⟨⟨171, 7, 64⟩, ⟨6, 1, 16⟩, ⟨0, 1, 38⟩⟩, ⟨.F, 39, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_449 :
    leafCheck 203 9 (⟨⟨82, 7, 32⟩, ⟨7, 1, 16⟩, ⟨0, 1, 38⟩⟩, ⟨.F, 37, 0, .R⟩) = true := by
  decide +kernel

end AlbertsonCert
