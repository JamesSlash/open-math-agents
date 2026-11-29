#!/bin/bash
# clean rebuild of the Kleitman chain against freshly built foundations (/workspace/fclean/olean)
cd /workspace/albertson-kleit
rm -rf olean-clean; mkdir -p olean-clean/AlbertsonK
MATH=$(cut -d: -f4- .leanpath)
LP=/workspace/albertson-kleit/olean-clean:/workspace/fclean/olean:$MATH
for m in $(python3 scratch/topo.py ${ROOTS:-KUncond} 2>/dev/null); do
  s=$(date +%s)
  out=$(LEAN_PATH=$LP ~/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean -o olean-clean/AlbertsonK/$m.olean AlbertsonK/$m.lean 2>&1)
  rc=$?
  echo "$m rc=$rc $(( $(date +%s)-s ))s errors=$(echo "$out" | grep -c ': error') sorry=$(echo "$out" | grep -ci 'sorry')"
  echo "$out" | grep -E 'depends on axioms' | grep -E 'sorryAx|ofReduceBool|trustCompiler|Lean.Elab'
  [ $m = KUncond ] && echo "$out" | grep 'depends on axioms'
  [ $rc -ne 0 ] && { echo "$out" | head -30; exit 1; }
done
echo DONE
