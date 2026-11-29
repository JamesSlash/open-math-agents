#!/bin/bash
# like mk.sh but shows only error blocks and axioms lines
cd /workspace/albertson-kleit; LP=$(cat .leanpath)
for m in "$@"; do f=AlbertsonK/$m.lean; mkdir -p olean-out/AlbertsonK
s=$(date +%s); LEAN_PATH=$LP ~/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean -o olean-out/AlbertsonK/$m.olean $f 2>&1 | awk '/: error/{e=1} /: warning/{e=0} /depends on axioms/{print; next} e{print}' | cut -c1-300 | head -${N:-60}; echo "$m: $(( $(date +%s)-s ))s"; done
