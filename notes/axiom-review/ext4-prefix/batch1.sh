#!/bin/bash
cd /home/ubuntu/.claude-C/jobs/e54b0dba/tmp/prefixm
for s in rename rmdir oracle create samedir; do ./run.sh ${s}1 $s 4 1800 12 3000 50 1000:100 > runs/${s}1.log 2>&1; done
./run.sh unlinknohog1 unlink 4 1800 12 3000 50 none > runs/unlinknohog1.log 2>&1
echo BATCHDONE
