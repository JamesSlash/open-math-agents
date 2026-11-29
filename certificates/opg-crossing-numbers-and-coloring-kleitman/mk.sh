#!/bin/bash
cd /workspace/albertson-kleit; LP=$(cat .leanpath)
for m in "$@"; do f=AlbertsonK/$m.lean; mkdir -p olean-out/AlbertsonK
s=$(date +%s); LEAN_PATH=$LP ~/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean -o olean-out/AlbertsonK/$m.olean $f 2>&1 | grep -v -E '^\s*$' | cut -c1-300 | head -${N:-50}; echo "$m: $(( $(date +%s)-s ))s"; done
