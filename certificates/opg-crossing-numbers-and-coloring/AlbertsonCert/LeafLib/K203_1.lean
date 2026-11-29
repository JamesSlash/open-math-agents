/- Kernel checks of library leaves 10..19 for BK constant 203/9.
Certificate data: A. Sadhu, verification archive for "A Proof of Albertson's Conjecture"
(Zenodo record 23304827, concept DOI 10.5281/zenodo.22719759). -/
import AlbertsonCert.NoKS

namespace AlbertsonCert

theorem lk203_10 :
    leafCheck 203 9 (⟨⟨115, 7, 64⟩, ⟨14, 1, 16⟩, ⟨1, 1, 38⟩⟩, ⟨.C, 13, 10, .G⟩) = true := by
  decide +kernel

theorem lk203_11 :
    leafCheck 203 9 (⟨⟨108, 7, 64⟩, ⟨15, 1, 16⟩, ⟨1, 1, 38⟩⟩, ⟨.F, 22, 0, .G⟩) = true := by
  decide +kernel

theorem lk203_12 :
    leafCheck 203 9 (⟨⟨115, 7, 64⟩, ⟨15, 1, 16⟩, ⟨1, 1, 38⟩⟩, ⟨.C, 14, 11, .G⟩) = true := by
  decide +kernel

theorem lk203_13 :
    leafCheck 203 9 (⟨⟨61, 7, 32⟩, ⟨0, 1, 4⟩, ⟨0, 1, 19⟩⟩, ⟨.F, 36, 0, .Q3⟩) = true := by
  decide +kernel

theorem lk203_14 :
    leafCheck 203 9 (⟨⟨61, 7, 32⟩, ⟨2, 1, 8⟩, ⟨0, 1, 19⟩⟩, ⟨.F, 30, 0, .Q3⟩) = true := by
  decide +kernel

theorem lk203_15 :
    leafCheck 203 9 (⟨⟨61, 7, 32⟩, ⟨3, 1, 8⟩, ⟨0, 1, 19⟩⟩, ⟨.F, 28, 0, .Q2⟩) = true := by
  decide +kernel

theorem lk203_16 :
    leafCheck 203 9 (⟨⟨61, 7, 32⟩, ⟨2, 1, 4⟩, ⟨0, 1, 19⟩⟩, ⟨.F, 28, 0, .Q2⟩) = true := by
  decide +kernel

theorem lk203_17 :
    leafCheck 203 9 (⟨⟨61, 7, 32⟩, ⟨12, 1, 16⟩, ⟨0, 1, 38⟩⟩, ⟨.F, 25, 0, .Q2⟩) = true := by
  decide +kernel

theorem lk203_18 :
    leafCheck 203 9 (⟨⟨122, 7, 64⟩, ⟨13, 1, 16⟩, ⟨0, 1, 38⟩⟩, ⟨.F, 24, 0, .Q2⟩) = true := by
  decide +kernel

theorem lk203_19 :
    leafCheck 203 9 (⟨⟨129, 7, 64⟩, ⟨13, 1, 16⟩, ⟨0, 1, 76⟩⟩, ⟨.C, 16, 9, .Q2⟩) = true := by
  decide +kernel

end AlbertsonCert
