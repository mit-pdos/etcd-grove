#!/bin/bash
# per lean-run group: the axioms reaching errReflOk
T=Perennial.go_etcd_io.etcd.cache.v3.errReflOk
while read -r mods; do
  lake env lean --run .lake/zp3/Pol.lean $T $mods 2>&1 | grep -E "^POL|^  [-+?F] |error" 
done < .lake/zp3/runs.txt
echo DONE_REACH
