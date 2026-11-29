#!/bin/bash
cd /home/ubuntu/.claude-C/jobs/e54b0dba/tmp/prefixm
until grep -q BATCH2DONE /tmp/claude-1000/-home-ubuntu/e54b0dba-c965-45a5-9363-e5717a0a5a24/tasks/b2thpuh9r.output; do sleep 5; done
for t in 3 4; do ./run.sh oracle$t oracle 6 800 12 3000 50 500:50 > runs/oracle$t.log 2>&1; done
echo BATCH3DONE
