#!/bin/bash
cd /home/ubuntu/.claude-C/jobs/e54b0dba/tmp/prefixm
until grep -q BATCHDONE /tmp/claude-1000/-home-ubuntu/e54b0dba-c965-45a5-9363-e5717a0a5a24/tasks/brxgylzw8.output; do sleep 5; done
for s in oracle create samedir rmdir; do ./run.sh ${s}2 $s 4 1200 12 3000 50 1000:100 > runs/${s}2.log 2>&1; done
echo BATCH2DONE
