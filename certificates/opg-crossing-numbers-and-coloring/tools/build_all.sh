#!/bin/bash
# Full build with bounded parallelism; usage: build_all.sh PAR LOG
cd /workspace/albertson-cert
s=$(date +%s)
python3 tools/run.py AlbertsonCert.Poly AlbertsonCert.Bernstein AlbertsonCert.Formulas AlbertsonCert.Boxes AlbertsonCert.BoundedDefs AlbertsonCert.NoKS AlbertsonCert.Soundness AlbertsonCert.BoundedData AlbertsonCert.NoKSData AlbertsonCert.Ranges >> $2 2>&1
ls AlbertsonCert/LeafLib/K203_*.lean | sed 's#/#.#g; s#\.lean$##' | xargs -P $1 -I{} python3 tools/run.py {} >> $2 2>&1
python3 tools/run.py AlbertsonCert.BoundedAll AlbertsonCert.NoKSAll AlbertsonCert.Main AlbertsonCert >> $2 2>&1
echo "TOTAL WALL $(( $(date +%s)-s )) s" >> $2
