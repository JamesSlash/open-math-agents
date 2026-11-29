/-
# Kernel-checked numerical certificates for Albertson's conjecture (modules 7 and 8)

Certificates and formulas: A. Sadhu, "A Proof of Albertson's Conjecture",
arXiv:2609.01682v3, and its verification archive, Zenodo record 23304827
(concept DOI 10.5281/zenodo.22719759). All credit for the certificate belongs to Sadhu;
this development re-checks it in the Lean kernel (no `native_decide`).

Coordinates: `ρ = n/r`, `β = w/r`, `x = 1/r`.
-/
import AlbertsonCert.Soundness
import AlbertsonCert.BoundedAll
import AlbertsonCert.NoKSAll
import AlbertsonCert.Ranges

namespace AlbertsonCert

/-- **Bounded range (Sadhu's certificate, 463 boxes, BK constant 203/9).**
Every point of `[5/4, 3] × [0, 1] × [0, 1/19]` lies in a certificate box whose guards hold
and whose sampling-test polynomial is positive at that point. -/
theorem bounded_range_certificate (ρ β x : ℝ) (h1 : 5 / 4 ≤ ρ) (h2 : ρ ≤ 3) (h3 : 0 ≤ β)
    (h4 : β ≤ 1) (h5 : 0 ≤ x) (h6 : x ≤ 1 / 19) :
    ∃ L ∈ boundedLeaves, PointCert 203 9 L ρ β x :=
  cert_cover 203 9 boundedTree bounded_all ρ β x
    ((rootBox_mem ρ β x).mpr ⟨h1, h2, h3, h4, h5, h6⟩)

/-- Box form: every one of the 463 leaves satisfies its guards, and its test polynomials are
positive on the whole (closed) box. -/
theorem bounded_leaves_valid : boundedLeaves.length = 463 ∧ ∀ L ∈ boundedLeaves,
    primAvail L.1 L.2.tag ∧ legal L.1 L.2 ∧
      ∀ ρ β x : ℝ, L.1.Mem ρ β x → leafPos 203 9 L.1 L.2 ρ β x :=
  ⟨bounded_length, fun L hL => leafCheck_sound 203 9 L (List.all_eq_true.mp bounded_all L hL)⟩

/-- **Bounded range without Kostochka–Stiebitz (audit item G3).** The certificate with the
three boxes `aAABBBXBa`, `aAABBBXbaXBa`, `aAABBBXbaXba` re-certified (489 boxes): in addition,
no box using `μ_G` contains a graph point with `n = 2r - 1`. -/
theorem bounded_range_certificate_noKS (ρ β x : ℝ) (h1 : 5 / 4 ≤ ρ) (h2 : ρ ≤ 3) (h3 : 0 ≤ β)
    (h4 : β ≤ 1) (h5 : 0 ≤ x) (h6 : x ≤ 1 / 19) :
    ∃ L ∈ noKSLeaves, GallaiOK L.1 L.2.tag ∧ PointCert 203 9 L ρ β x :=
  cert_cover_NK 203 9 noKSTree noKS_all ρ β x
    ((rootBox_mem ρ β x).mpr ⟨h1, h2, h3, h4, h5, h6⟩)

/-- **Near range**: the residual polynomial `J` is positive on `[6/5, 5/4] × [1/45, 1/25]`. -/
theorem near_range_certificate (ρ x : ℝ) (h1 : 6 / 5 ≤ ρ) (h2 : ρ ≤ 5 / 4) (h3 : 1 / 45 ≤ x)
    (h4 : x ≤ 1 / 25) : 0 < nearPoly ρ x :=
  nearPoly_pos ρ x h1 h2 h3 h4

/-- **Large range**: `H(y, x, θ) > 0` on `[0, 1/3] × [0, 1/19] × [0, 1]`. -/
theorem large_range_certificate (y x θ : ℝ) (h1 : 0 ≤ y) (h2 : y ≤ 1 / 3) (h3 : 0 ≤ x)
    (h4 : x ≤ 1 / 19) (h5 : 0 ≤ θ) (h6 : θ ≤ 1) : 0 < largePoly 203 9 y x θ :=
  largePoly_pos y x θ h1 h2 h3 h4 h5 h6

end AlbertsonCert

#print axioms AlbertsonCert.bounded_range_certificate
#print axioms AlbertsonCert.bounded_leaves_valid
#print axioms AlbertsonCert.bounded_range_certificate_noKS
#print axioms AlbertsonCert.near_range_certificate
#print axioms AlbertsonCert.large_range_certificate
