/- Kernel checks of library leaves 0..9 for BK constant 203/9.
Certificate data: A. Sadhu, verification archive for "A Proof of Albertson's Conjecture"
(Zenodo record 23304827, concept DOI 10.5281/zenodo.22719759). -/
import AlbertsonCert.NoKS

namespace AlbertsonCert

theorem lk203_0 :
    leafCheck 203 9 (⟨⟨40, 7, 32⟩, ⟨0, 1, 1⟩, ⟨0, 1, 19⟩⟩, ⟨.F, 13, 0, .G⟩) = true := by
  decide +kernel

theorem lk203_1 :
    leafCheck 203 9 (⟨⟨47, 7, 32⟩, ⟨0, 1, 1⟩, ⟨0, 1, 19⟩⟩, ⟨.F, 18, 0, .G⟩) = true := by
  decide +kernel

theorem lk203_2 :
    leafCheck 203 9 (⟨⟨54, 7, 32⟩, ⟨0, 1, 2⟩, ⟨0, 1, 19⟩⟩, ⟨.F, 25, 0, .Q3⟩) = true := by
  decide +kernel

theorem lk203_3 :
    leafCheck 203 9 (⟨⟨54, 7, 32⟩, ⟨2, 1, 4⟩, ⟨0, 1, 19⟩⟩, ⟨.F, 24, 0, .Q2⟩) = true := by
  decide +kernel

theorem lk203_4 :
    leafCheck 203 9 (⟨⟨54, 7, 32⟩, ⟨6, 1, 8⟩, ⟨0, 1, 19⟩⟩, ⟨.F, 23, 0, .Q2⟩) = true := by
  decide +kernel

theorem lk203_5 :
    leafCheck 203 9 (⟨⟨108, 7, 64⟩, ⟨14, 1, 16⟩, ⟨0, 1, 38⟩⟩, ⟨.F, 21, 0, .Q2⟩) = true := by
  decide +kernel

theorem lk203_6 :
    leafCheck 203 9 (⟨⟨115, 7, 64⟩, ⟨14, 1, 16⟩, ⟨0, 1, 38⟩⟩, ⟨.C, 14, 11, .Q2⟩) = true := by
  decide +kernel

theorem lk203_7 :
    leafCheck 203 9 (⟨⟨108, 7, 64⟩, ⟨15, 1, 16⟩, ⟨0, 1, 38⟩⟩, ⟨.C, 12, 11, .G⟩) = true := by
  decide +kernel

theorem lk203_8 :
    leafCheck 203 9 (⟨⟨115, 7, 64⟩, ⟨15, 1, 16⟩, ⟨0, 1, 38⟩⟩, ⟨.C, 14, 11, .Q2⟩) = true := by
  decide +kernel

theorem lk203_9 :
    leafCheck 203 9 (⟨⟨108, 7, 64⟩, ⟨14, 1, 16⟩, ⟨1, 1, 38⟩⟩, ⟨.F, 22, 0, .G⟩) = true := by
  decide +kernel

end AlbertsonCert
