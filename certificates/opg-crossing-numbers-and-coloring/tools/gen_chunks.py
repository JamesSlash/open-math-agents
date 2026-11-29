"""Generate per-chunk kernel-check files (one theorem per leaf) and the assembly lemma.
usage: gen_chunks.py PREFIX LEAVES_DEF DEFS_MODULE KN KD NLEAVES"""
import sys, math
prefix, leaves, defs, kn, kd, n = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4], sys.argv[5], int(sys.argv[6])
S = 10
N = math.ceil(n / S)
lp = prefix.lower()
for k in range(N):
    thms = "\n\n".join(
        f"theorem {lp}_leaf_{i} : leafCheck {kn} {kd} ({leaves}.getD {i} dfltLeaf) = true := by\n  decide +kernel"
        for i in range(k*S, min(n, (k+1)*S)))
    open(f"AlbertsonCert/{prefix}Chunk{k}.lean", "w").write(f"""/- Kernel checks of leaves {k*S}..{min(n,(k+1)*S)-1}.
Certificate: A. Sadhu, verification archive for "A Proof of Albertson's Conjecture"
(Zenodo record 23304827). -/
import AlbertsonCert.{defs}

namespace AlbertsonCert

{thms}

end AlbertsonCert
""")
imports = "\n".join(f"import AlbertsonCert.{prefix}Chunk{k}" for k in range(N))
cases = "\n".join(f"  | {i}, _ => {lp}_leaf_{i}" for i in range(n))
open(f"AlbertsonCert/{prefix}All.lean", "w").write(f"""/- Assembly of the {n} leaf checks. -/
{imports}

namespace AlbertsonCert

theorem {lp}_all_index : ∀ i < {n}, leafCheck {kn} {kd} ({leaves}.getD i dfltLeaf) = true
{cases}
  | k + {n}, h => absurd h (by omega)

theorem {lp}_all : {leaves}.all (leafCheck {kn} {kd}) = true :=
  all_of_index _ _ {n} (by decide +kernel) {lp}_all_index

end AlbertsonCert
""")
print(N)
