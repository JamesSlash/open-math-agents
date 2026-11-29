#!/bin/bash
cd /workspace/albertson-comb; LP=$(cat .leanpath)
for m in "$@"; do f=AlbertsonComb/$m.lean; mkdir -p olean-out/AlbertsonComb
s=$(date +%s); LEAN_PATH=$PWD/olean-out:$LP ~/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean -o olean-out/AlbertsonComb/$m.olean $f 2>&1 | grep -v -E '^\s*$' | cut -c1-300 | head -${N:-50}; echo "$m: $(( $(date +%s)-s ))s"; done
