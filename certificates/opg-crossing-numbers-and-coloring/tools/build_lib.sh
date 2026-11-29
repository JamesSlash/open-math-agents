#!/bin/bash
# usage: build_lib.sh PREFIX NFILES PAR LOG
cd /workspace/albertson-cert
s=$(date +%s)
seq 0 $(( $2 - 1 )) | xargs -P $3 -I{} python3 tools/run.py AlbertsonCert.LeafLib.$1_{} >> $4 2>&1
echo "WALL $(( $(date +%s)-s )) s" >> $4
