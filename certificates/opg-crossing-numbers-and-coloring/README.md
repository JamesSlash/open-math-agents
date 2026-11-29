# Albertson's conjecture: kernel-checked numerical certificates (modules 7 + 8)

Lean 4 / Mathlib `v4.33.1` re-check of the exact rational certificates of
**A. Sadhu, "A Proof of Albertson's Conjecture"** (arXiv:2609.01682v3) and its verification
archive (**Zenodo record 23304827**, concept DOI 10.5281/zenodo.22719759). The certificate
(`data/bounded.cert`, sha256 `9f1f0280…73cd`) and all test polynomials are Sadhu's; this
directory only re-checks them in the Lean kernel. Not an upstream submission.

## Method
* `Poly.lean` – sparse integer polynomials; `eval` of `add`/`mul`/… proved correct.
* `Bernstein.lean` – `bernCheck_sound`: if every (scaled) tensor Bernstein coefficient of an
  integer polynomial on a rational box is positive, the polynomial is positive at every real
  point of the closed box (proved from the binomial theorem).
* `Formulas.lean` – the paper's real-valued test polynomials (`ordinaryPoly`, `cliquePoly`,
  `largePoly`, primitives `mu`) and integer builders with proved `eval = 128 · formula`.
* `Boxes.lean` – bisection tree, coverage (`leavesOf_cover`), the guards of App. A
  (`primAvail`, `legal`, `modes`), leaf checker soundness, pointwise index rule (`exists_mode`).
* `NoKS.lean` – guard avoiding Kostochka–Stiebitz (audit G3).
* `LeafLib/*` – one `decide +kernel` theorem per leaf (kernel reduction, GMP `Nat`; no
  `native_decide`, no `ofReduceBool`, no axioms). `*All.lean` assemble them.
* `Main.lean` – final theorems and `#print axioms`.

Cross-check: the integer polynomials equal exactly 128× the polynomials of Sadhu's
`sampling.py` (`python/xcheck.py`).

## Build
`lake build` (Mathlib v4.33.1 cache). Kernel checking is memory-hungry (~1.2 GB per leaf file
on top of ~1.8 GB imports); `tools/run.py` + `tools/build_lib.sh` build with bounded parallelism.
