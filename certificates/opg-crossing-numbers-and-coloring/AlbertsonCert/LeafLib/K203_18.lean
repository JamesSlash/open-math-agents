/- Kernel checks of library leaves 180..189 for BK constant 203/9.
Certificate data: A. Sadhu, verification archive for "A Proof of Albertson's Conjecture"
(Zenodo record 23304827, concept DOI 10.5281/zenodo.22719759). -/
import AlbertsonCert.NoKS

namespace AlbertsonCert

theorem lk203_180 :
    leafCheck 203 9 (⟨⟨122, 7, 64⟩, ⟨14, 1, 16⟩, ⟨0, 1, 38⟩⟩, ⟨.C, 15, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_181 :
    leafCheck 203 9 (⟨⟨129, 7, 64⟩, ⟨14, 1, 16⟩, ⟨0, 1, 76⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_182 :
    leafCheck 203 9 (⟨⟨258, 7, 128⟩, ⟨28, 1, 32⟩, ⟨1, 1, 76⟩⟩, ⟨.C, 15, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_183 :
    leafCheck 203 9 (⟨⟨265, 7, 128⟩, ⟨28, 1, 32⟩, ⟨2, 1, 152⟩⟩, ⟨.C, 17, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_184 :
    leafCheck 203 9 (⟨⟨530, 7, 256⟩, ⟨56, 1, 64⟩, ⟨3, 1, 152⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_185 :
    leafCheck 203 9 (⟨⟨537, 7, 256⟩, ⟨56, 1, 64⟩, ⟨6, 1, 304⟩⟩, ⟨.C, 17, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_186 :
    leafCheck 203 9 (⟨⟨537, 7, 256⟩, ⟨112, 1, 128⟩, ⟨7, 1, 304⟩⟩, ⟨.C, 17, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_187 :
    leafCheck 203 9 (⟨⟨537, 7, 256⟩, ⟨113, 1, 128⟩, ⟨7, 1, 304⟩⟩, ⟨.C, 16, 10, .R⟩) = true := by
  decide +kernel

theorem lk203_188 :
    leafCheck 203 9 (⟨⟨530, 7, 256⟩, ⟨57, 1, 64⟩, ⟨3, 1, 152⟩⟩, ⟨.C, 16, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_189 :
    leafCheck 203 9 (⟨⟨537, 7, 256⟩, ⟨57, 1, 64⟩, ⟨3, 1, 152⟩⟩, ⟨.C, 17, 11, .R⟩) = true := by
  decide +kernel

end AlbertsonCert
