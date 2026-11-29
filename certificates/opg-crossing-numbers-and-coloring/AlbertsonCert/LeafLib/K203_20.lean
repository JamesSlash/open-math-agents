/- Kernel checks of library leaves 200..209 for BK constant 203/9.
Certificate data: A. Sadhu, verification archive for "A Proof of Albertson's Conjecture"
(Zenodo record 23304827, concept DOI 10.5281/zenodo.22719759). -/
import AlbertsonCert.NoKS

namespace AlbertsonCert

theorem lk203_200 :
    leafCheck 203 9 (⟨⟨509, 7, 256⟩, ⟨57, 1, 64⟩, ⟨12, 1, 304⟩⟩, ⟨.C, 15, 11, .Q2⟩) = true := by
  decide +kernel

theorem lk203_201 :
    leafCheck 203 9 (⟨⟨509, 7, 256⟩, ⟨114, 1, 128⟩, ⟨13, 1, 304⟩⟩, ⟨.C, 15, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_202 :
    leafCheck 203 9 (⟨⟨509, 7, 256⟩, ⟨115, 1, 128⟩, ⟨13, 1, 304⟩⟩, ⟨.C, 15, 11, .D⟩) = true := by
  decide +kernel

theorem lk203_203 :
    leafCheck 203 9 (⟨⟨502, 7, 256⟩, ⟨56, 1, 64⟩, ⟨14, 1, 304⟩⟩, ⟨.C, 15, 11, .Q2⟩) = true := by
  decide +kernel

theorem lk203_204 :
    leafCheck 203 9 (⟨⟨502, 7, 256⟩, ⟨56, 1, 64⟩, ⟨15, 1, 304⟩⟩, ⟨.C, 14, 10, .G⟩) = true := by
  decide +kernel

theorem lk203_205 :
    leafCheck 203 9 (⟨⟨509, 7, 256⟩, ⟨112, 1, 128⟩, ⟨14, 1, 304⟩⟩, ⟨.C, 15, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_206 :
    leafCheck 203 9 (⟨⟨1018, 7, 512⟩, ⟨113, 1, 128⟩, ⟨14, 1, 304⟩⟩, ⟨.C, 15, 11, .Q2⟩) = true := by
  decide +kernel

theorem lk203_207 :
    leafCheck 203 9 (⟨⟨1025, 7, 512⟩, ⟨113, 1, 128⟩, ⟨28, 1, 608⟩⟩, ⟨.C, 15, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_208 :
    leafCheck 203 9 (⟨⟨1025, 7, 512⟩, ⟨226, 1, 256⟩, ⟨29, 1, 608⟩⟩, ⟨.C, 15, 10, .Q2⟩) = true := by
  decide +kernel

theorem lk203_209 :
    leafCheck 203 9 (⟨⟨1025, 7, 512⟩, ⟨227, 1, 256⟩, ⟨29, 1, 608⟩⟩, ⟨.C, 15, 11, .D⟩) = true := by
  decide +kernel

end AlbertsonCert
