/- Kernel checks of library leaves 450..459 for BK constant 203/9.
Certificate data: A. Sadhu, verification archive for "A Proof of Albertson's Conjecture"
(Zenodo record 23304827, concept DOI 10.5281/zenodo.22719759). -/
import AlbertsonCert.NoKS

namespace AlbertsonCert

theorem lk203_450 :
    leafCheck 203 9 (⟨⟨82, 7, 32⟩, ⟨3, 1, 8⟩, ⟨1, 1, 38⟩⟩, ⟨.F, 36, 0, .D⟩) = true := by
  decide +kernel

theorem lk203_451 :
    leafCheck 203 9 (⟨⟨82, 7, 32⟩, ⟨2, 1, 4⟩, ⟨0, 1, 19⟩⟩, ⟨.F, 36, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_452 :
    leafCheck 203 9 (⟨⟨82, 7, 32⟩, ⟨6, 1, 8⟩, ⟨0, 1, 19⟩⟩, ⟨.C, 26, 9, .R⟩) = true := by
  decide +kernel

theorem lk203_453 :
    leafCheck 203 9 (⟨⟨82, 7, 32⟩, ⟨7, 1, 8⟩, ⟨0, 1, 19⟩⟩, ⟨.C, 28, 10, .R⟩) = true := by
  decide +kernel

theorem lk203_454 :
    leafCheck 203 9 (⟨⟨89, 7, 32⟩, ⟨0, 1, 8⟩, ⟨0, 1, 19⟩⟩, ⟨.F, 41, 0, .Q2⟩) = true := by
  decide +kernel

theorem lk203_455 :
    leafCheck 203 9 (⟨⟨178, 7, 64⟩, ⟨2, 1, 16⟩, ⟨0, 1, 38⟩⟩, ⟨.F, 40, 0, .Q2⟩) = true := by
  decide +kernel

theorem lk203_456 :
    leafCheck 203 9 (⟨⟨185, 7, 64⟩, ⟨2, 1, 16⟩, ⟨0, 1, 38⟩⟩, ⟨.F, 43, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_457 :
    leafCheck 203 9 (⟨⟨178, 7, 64⟩, ⟨3, 1, 16⟩, ⟨0, 1, 38⟩⟩, ⟨.F, 40, 0, .Q2⟩) = true := by
  decide +kernel

theorem lk203_458 :
    leafCheck 203 9 (⟨⟨185, 7, 64⟩, ⟨3, 1, 16⟩, ⟨0, 1, 38⟩⟩, ⟨.F, 42, 0, .R⟩) = true := by
  decide +kernel

theorem lk203_459 :
    leafCheck 203 9 (⟨⟨89, 7, 32⟩, ⟨1, 1, 8⟩, ⟨1, 1, 38⟩⟩, ⟨.F, 44, 0, .D⟩) = true := by
  decide +kernel

end AlbertsonCert
