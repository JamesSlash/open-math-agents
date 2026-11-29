/- Kernel checks of library leaves 190..199 for BK constant 203/9.
Certificate data: A. Sadhu, verification archive for "A Proof of Albertson's Conjecture"
(Zenodo record 23304827, concept DOI 10.5281/zenodo.22719759). -/
import AlbertsonCert.NoKS

namespace AlbertsonCert

theorem lk203_190 :
    leafCheck 203 9 (⟨⟨258, 7, 128⟩, ⟨29, 1, 32⟩, ⟨1, 1, 76⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_191 :
    leafCheck 203 9 (⟨⟨265, 7, 128⟩, ⟨29, 1, 32⟩, ⟨2, 1, 152⟩⟩, ⟨.C, 17, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_192 :
    leafCheck 203 9 (⟨⟨265, 7, 128⟩, ⟨29, 1, 32⟩, ⟨3, 1, 152⟩⟩, ⟨.C, 16, 10, .D⟩) = true := by
  decide +kernel

theorem lk203_193 :
    leafCheck 203 9 (⟨⟨122, 7, 64⟩, ⟨15, 1, 16⟩, ⟨0, 1, 38⟩⟩, ⟨.C, 15, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_194 :
    leafCheck 203 9 (⟨⟨129, 7, 64⟩, ⟨15, 1, 16⟩, ⟨0, 1, 38⟩⟩, ⟨.C, 17, 9, .Q2⟩) = true := by
  decide +kernel

theorem lk203_195 :
    leafCheck 203 9 (⟨⟨122, 7, 64⟩, ⟨28, 1, 32⟩, ⟨2, 1, 76⟩⟩, ⟨.C, 15, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_196 :
    leafCheck 203 9 (⟨⟨122, 7, 64⟩, ⟨29, 1, 32⟩, ⟨2, 1, 76⟩⟩, ⟨.C, 15, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_197 :
    leafCheck 203 9 (⟨⟨244, 7, 128⟩, ⟨28, 1, 32⟩, ⟨3, 1, 76⟩⟩, ⟨.C, 15, 11, .G⟩) = true := by
  decide +kernel

theorem lk203_198 :
    leafCheck 203 9 (⟨⟨251, 7, 128⟩, ⟨56, 1, 64⟩, ⟨6, 1, 152⟩⟩, ⟨.C, 15, 11, .Q2⟩) = true := by
  decide +kernel

theorem lk203_199 :
    leafCheck 203 9 (⟨⟨502, 7, 256⟩, ⟨57, 1, 64⟩, ⟨6, 1, 152⟩⟩, ⟨.C, 15, 11, .Q2⟩) = true := by
  decide +kernel

end AlbertsonCert
