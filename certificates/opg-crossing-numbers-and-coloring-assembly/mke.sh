#!/bin/bash
cd /workspace/albertson-asm; LP=$(cat .leanpath)
for m in "$@"; do f=AlbertsonA/$m.lean; mkdir -p olean-out/AlbertsonA
s=$(date +%s); LEAN_PATH=$LP ~/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean -o olean-out/AlbertsonA/$m.olean $f 2>&1 | awk '/: error/{e=1} /: warning/{e=0} /depends on axioms/{print; next} e{print}' | cut -c1-300 | head -${N:-60}; echo "$m: $(( $(date +%s)-s ))s"; done
