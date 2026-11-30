#!/bin/bash
# milestone 1's rewrite, from origin/lean's tree (run at the worktree's top)
set -e
S=$(dirname $0)
python3 $S/drop_st0.py Proof Spec > /tmp/drop_st0.report 2>&1
python3 $S/m1_defs.py
python3 $S/rename_on.py Proof Spec > /dev/null
python3 $S/m1_fix.py
grep -rlE --include=*.lean 'srvAuthSt0' Proof Spec | xargs sed -i -E \
 -e 's/`authHistTie E ρ srvAuthSt0`/`authHistTie E ρ`/g' \
 -e 's/`kvLeases … srvAuthSt0`/`kvLeases`/g' \
 -e 's/\(`kvModel γk srvAuthSt0 L`\)/(`kvModelOn γk srvAuthSt0 L`)/g' \
 -e 's/`kvInvOn _ _ srvAuthSt0`/`kvInvOn _ _`/g' \
 -e 's/`kvModel … srvAuthSt0` on/`kvModelOn … srvAuthSt0` on/g' \
 -e 's/`kvLeases γr.kv srvAuthSt0 A`/`kvLeases γr.kv A`/g' \
 -e "s/\`kvModel\` is \`kvModel γk srvAuthSt0\`/\`kvModel\` is the fold from \`srvAuthSt0\`/g" \
 -e 's/`kvInvOn γR Γ.kv srvAuthSt0`/`kvInvOn γR Γ.kv`/g'
