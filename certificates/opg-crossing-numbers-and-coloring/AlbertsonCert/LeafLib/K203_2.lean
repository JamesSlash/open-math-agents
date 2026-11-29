/- Kernel checks of library leaves 20..29 for BK constant 203/9.
Certificate data: A. Sadhu, verification archive for "A Proof of Albertson's Conjecture"
(Zenodo record 23304827, concept DOI 10.5281/zenodo.22719759). -/
import AlbertsonCert.NoKS

namespace AlbertsonCert

theorem lk203_20 :
    leafCheck 203 9 (⟨⟨129, 7, 64⟩, ⟨13, 1, 16⟩, ⟨1, 1, 76⟩⟩, ⟨.C, 17, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_21 :
    leafCheck 203 9 (⟨⟨61, 7, 32⟩, ⟨12, 1, 16⟩, ⟨1, 1, 38⟩⟩, ⟨.F, 27, 0, .Q2⟩) = true := by
  decide +kernel

theorem lk203_22 :
    leafCheck 203 9 (⟨⟨122, 7, 64⟩, ⟨26, 1, 32⟩, ⟨2, 1, 76⟩⟩, ⟨.F, 25, 0, .Q2⟩) = true := by
  decide +kernel

theorem lk203_23 :
    leafCheck 203 9 (⟨⟨122, 7, 64⟩, ⟨27, 1, 32⟩, ⟨2, 1, 76⟩⟩, ⟨.C, 15, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_24 :
    leafCheck 203 9 (⟨⟨122, 7, 64⟩, ⟨26, 1, 32⟩, ⟨3, 1, 76⟩⟩, ⟨.F, 25, 0, .Q2⟩) = true := by
  decide +kernel

theorem lk203_25 :
    leafCheck 203 9 (⟨⟨244, 7, 128⟩, ⟨27, 1, 32⟩, ⟨3, 1, 76⟩⟩, ⟨.C, 14, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_26 :
    leafCheck 203 9 (⟨⟨251, 7, 128⟩, ⟨27, 1, 32⟩, ⟨3, 1, 76⟩⟩, ⟨.C, 15, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_27 :
    leafCheck 203 9 (⟨⟨129, 7, 64⟩, ⟨26, 1, 32⟩, ⟨2, 1, 76⟩⟩, ⟨.C, 17, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_28 :
    leafCheck 203 9 (⟨⟨258, 7, 128⟩, ⟨27, 1, 32⟩, ⟨2, 1, 76⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_29 :
    leafCheck 203 9 (⟨⟨265, 7, 128⟩, ⟨54, 1, 64⟩, ⟨4, 1, 152⟩⟩, ⟨.C, 17, 10, .Q2⟩) = true := by
  decide +kernel

end AlbertsonCert
