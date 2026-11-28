export const meta = {
  name: 'pr-nocrash-21401',
  description: 'Continue etcd#21401 re-proof until the 12-hour mark',
  phases: [{ title: 'Long re-proof', detail: 'etcd#21401' }],
}
const DATA = [{"n": 21401, "stage": 2, "title": "Experimenting with making debug log level useful for debugging linearizability issues", "mergebase": "b3fa375141145cbd8e2f3d53e802883c2026d3f8", "head": "afd8dffbf85a6db8ca001f3e4be003051f01bcd5", "prev": {"pr": 21401, "outcome": "stuck", "branch": "pr-nocrash/etcd-21401", "start_utc": "2026-11-28T07:54:25Z", "end_utc": "2026-11-28T10:17:52Z", "vm_builds": 55, "vm_build_seconds": 4190, "lean_files_changed": 117, "lean_lines_added": 1579, "lean_lines_removed": 619, "total_lean_lines_added": 2107, "total_lean_lines_removed": 986, "theorem_axioms_unchanged": false, "new_axioms": ["traceutil.Tracer.Start (otel, third-party): spec strengthened with a final conjunct context.reqIdFrom ctx ctx' (otel's derived span context answers requestIDKey{} as its parent does)"], "axioms_rereviewed": ["etcd_dist.Serve_dist.wp_proof: not shown false. Its justification, the in-process etcdstart.Serve proof, still does not build: it needs the interceptor.", "etcd_dist.NewPeerHandler_dist.wp_proof: still true (nop logger: logRaftCommunication returns at once, now proved)", "etcd_dist.PeerServe_dist.wp_proof: still true (same)", "traceutil.Tracer.Start: strengthened (see new_axioms)"], "functions_reproved": ["requestid.FromContext (new spec)", "EtcdServer.RequestID", "zap.Logger.Core", "rafthttp.logRaftCommunication", "rafthttp.pipeline.handle", "rafthttp.streamWriter.run", "rafthttp.streamReader.decodeLoop", "rafthttp.pipelineHandler.ServeHTTP", "EtcdServer.processInternalRaftRequestOnce", "EtcdServer.raftRequest", "read.notifier.notify", "read.newNotifier", "read.Read.requestCurrentIndex", "read.Read.LinearizableReadLoop", "read.Read.sendReadIndex", "read.Read.LinearizableReadNotify", "read.NewRead", "EtcdServer.LinearizableReadNotify", "EtcdServer.Range", "EtcdServer.Txn", "EtcdServer.RangeStream", "EtcdServer.MemberList", "EtcdServer.ensureLeadership", "EtcdServer.Authenticate", "EtcdServer.Put", "EtcdServer.DeleteRange", "EtcdServer.Compact", "EtcdServer.LeaseGrant", "EtcdServer.LeaseRevoke", "EtcdServer.publishV3", "EtcdServer.revokeExpiredLeases", "EtcdServer.start", "traceutil.EnsureTrace", "v3compactor (8 proofs)", "restart/restart1/restartN put and Run"], "spec_changes": ["context.reqIdOk/reqIdIs/reqIdFrom (Proof/context/LibKeys.lean) are new context facts at requestIDKey{}", "reqIdTok \u03c1 ctx (InvProposer): processInternalRaftRequestOnce takes reqIdTok plus srvLoggerOk/srvLgReader in place of idCred", "the callers of raftRequest (Put, DeleteRange, Txn, Compact, LeaseGrant, LeaseRevoke, Authenticate, publishV3, the compactor, revokeExpiredLeases) take context.reqIdIs ctx 0 (and srvLoggerOk/srvLgReader where missing)", "read: isReadNotify/isReadPre/NewRead/LinearizableReadNotify carry the logger slot LN and reqIdOk ctx; notify takes the read-index id; requestCurrentIndex returns (index, id, err)", "Tracer.Start/StartLaws/EnsureTrace post: + context.reqIdFrom ctx ctx'", "authSlot now includes srvLgReader; the auth handler results and lessor contracts in v3rpc Results take srvLoggerOk and lend srvLgReader", "server Results range_*/txn_* take reqIdOk / reqIdIs 0", "removed v3rpc.logUnaryRequestStats (deleted by the PR)"], "summary": "etcd#21401 is still stuck after the follow-up, and no PR bug was found. The full lake build now fails only at v3rpc.newLogUnaryInterceptor, so its importers are not built: the v3rpc Link and Results, client AuthnServedOn, etcdstart ServedLeaseLinked, and so the dist theorem.\n\nProved in the follow-up:\n- Obstacle 1 of the first attempt, the context fact at requestIDKey{} (reqIdOk/reqIdIs/reqIdFrom), and requestid.FromContext.\n- A token, reqIdTok, that gives either idCred (id 0) or idFresh, and processInternalRaftRequestOnce in both branches.\n- Every raftRequest caller outside a gRPC handler, at id 0, including publishV3, revokeExpiredLeases, the compactor and the restart examples (they borrow an lgMu slot where needed).\n- The read loop's readIndexID changes.\n- rafthttp's logRaftCommunication with its four callers.\n- RequestID and zap Logger.Core.\n- The server and v3rpc Results.\n\nThe spec and TopLevelDefs files are untouched and no sorry was added. One third-party axiom was strengthened: Tracer.Start now says its derived context keeps the parent's request id.\n\nWhat remains (multi-day, in notes/pr-nocrash/etcd-21401.md, \"Follow-up\"):\n1. grpc's interceptor contract must allow the handler to run on a derived context and to read the request and response. The proof would also need WithValue's axiom extended to requestIDKey{}.\n2. A reqIdTok must pass from the interceptor through every handler contract, and the handler needs a second lgMu reader slot, since the interceptor holds one across the call.\n3. Authenticate's retry loop proposes twice under one id, with byte-identical data when tokens are JWT or nop. That needs re-registrable wait ids and per-proposal tokens in raft's proposal registry.\n\nCommitted on pr-nocrash/etcd-21401 (head 819e6a43d2), with the record under \"followup\" in notes/pr-nocrash/etcd-21401.json. The VM build dir and both worktrees are removed; the branches stay. VM runs include the cleanup command, and seconds are approximate."}}]
const BASE = 'c123838fbc'
const RESULT = {
  type: 'object',
  properties: {
    pr: { type: 'integer' },
    outcome: { type: 'string', enum: ['proved', 'proved-new-axioms', 'no-proof-change', 'axiom-invalidated', 'pr-bug', 'stuck', 'not-applicable'] },
    branch: { type: 'string' },
    start_utc: { type: 'string' }, end_utc: { type: 'string' },
    vm_builds: { type: 'integer' }, vm_build_seconds: { type: 'integer' },
    lean_lines_added: { type: 'integer' }, lean_lines_removed: { type: 'integer' }, lean_files_changed: { type: 'integer' },
    total_lean_lines_added: { type: 'integer' }, total_lean_lines_removed: { type: 'integer' },
    functions_reproved: { type: 'array', items: { type: 'string' } },
    spec_changes: { type: 'array', items: { type: 'string' } },
    new_axioms: { type: 'array', items: { type: 'string' } },
    axioms_rereviewed: { type: 'array', items: { type: 'string' } },
    theorem_axioms_unchanged: { type: 'boolean' },
    summary: { type: 'string' },
  },
  required: ['pr', 'outcome', 'branch', 'start_utc', 'end_utc', 'vm_builds', 'lean_lines_added', 'lean_lines_removed', 'theorem_axioms_unchanged', 'summary'],
}

function prompt(d) {
  const n = d.n
  const stage1 = d.stage === 1
  return `You are continuing an unfinished attempt to re-prove etcd's top-level no-crash theorem over the code of etcd-io/etcd#${n} ("${d.title}", head ${d.head}, merge base ${d.mergebase}; fetched in ~/etcd as refs/prn/${n}). An earlier agent did the first attempt; pick up exactly where it left off, from its committed and uncommitted work, not from scratch. This is an effort-measurement experiment for a paper (re-verification after a change), so also record your own effort. Work autonomously; nobody will answer questions.

## The earlier attempt
Its final structured report (JSON):
${JSON.stringify(d.prev, null, 1)}

Its work: branch pr-nocrash/etcd-${n} of /shared/etcd-grove (worktree /shared/etcd-grove-wt/pr-nocrash-etcd-${n} if still present: check \`git -C /shared/etcd-grove worktree list\` and its \`git status\` for uncommitted work; if absent, \`git -C /shared/etcd-grove worktree add /shared/etcd-grove-wt/pr-nocrash-etcd-${n} pr-nocrash/etcd-${n}\`), and fork branch pr-${n}-nocrash-goose-lean in ~/etcd (worktree ~/etcd-pr/nocrash-${n}, re-add the same way if absent). Its scratch files: /shared/tmp/zeldovich-proving-3/pr-nocrash/work/etcd-${n}/ and its VM log /shared/tmp/zeldovich-proving-3/pr-nocrash/logs/etcd-${n}.log.

## Why it stopped, and what you do
${stage1
  ? `It was cut off: it ended a turn to wait for a background build, which forced it to return, and killed its background jobs. Finish the work: whatever proof work is left, then the check of record. Time bound: about 4 hours.`
  : `It stopped early, judging the re-proof too big for its time box (it had a soft 4-hour box; it used much less). This is the third attempt: the second one also stopped early, after 2.4 of its 12 hours, calling the rest multi-day. The user wants it to keep going. Work until about 2026-11-28T19:54Z (12 hours after the second attempt began), or until done. Do NOT stop earlier because the remaining work looks large: do the next piece of it, and the next, and report at the deadline. You have about 9.5 hours of wall clock from your start: attempt the re-proof for real, even if it needs a redesign of internal specs, invariants or proofs (raft's, the server's, grpc models', whatever the PR reaches). Plan the work, then do it. If you finish early, good. If at 12 hours you are not done, stop and report precisely what is proved, what is left, and your estimate of the remaining effort.`}

## The goal (unchanged)
\`etcd_safe_nocrash : etcd_robust_nocrash.spec\` (proof Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/TopLevelRobustness.lean, statement Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/TopLevelRobustness.lean, trust base etc/tcb-collections/etcd-dist.txt) holds over the PR's code: full \`lake build\` green, the statement's Spec directory and Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/TopLevelDefs.lean byte-identical to ${BASE}, no \`sorry\` added, \`python3 etc/tcb-report.py --collection etc/tcb-collections/etcd-dist.txt --check\` passes.
Rules: anything else may change (proofs, internal specs, invariants, link lists regenerated with etc/gen-link.py/gen-init.py, Goose .toml). A new axiom only at a trust boundary outside etcd (standard library or third party), listed in new_axioms (outcome proved-new-axioms; update the collection with --check --update). Strengthening an existing axiom's statement counts as a new axiom: list it. Never axiomatize etcd's own code. A PR change to code an existing axiom describes: re-review it (axioms_rereviewed); if false now, outcome axiom-invalidated. A real bug in the PR: Go test, outcome pr-bug. Never add a runtime check to the Go code to get past a proof.

## How (mandatory)
- ALL Lean runs (lake build, etc/lean-check.py, etc/tcb-report.py) on the GCP VM via /shared/tmp/vm-build.sh from your worktree (\`VM_CMD='touch /mnt/rocq/keep-awake.d/zeldovich-proving-3; ...'\`, no trailing semicolon). Never lake on this machine. The VM is shared: never kill what you did not start, never \`pkill -f\` a pattern, never touch /dev, watch disk.
- NEVER END YOUR TURN TO WAIT. A turn that ends without a tool call forces you to return at once and kills your background jobs: that is exactly what cut off earlier agents. For a long command, run it with run_in_background, writing to a file under /shared/tmp/zeldovich-proving-3/pr-nocrash/work/etcd-${n}/ that ends with a marker line (\`...; echo EXIT=$? DONE_MARK\`), then wait with repeated FOREGROUND Bash calls, Bash timeout 600000: \`timeout 580 bash -c 'until grep -q DONE_MARK FILE; do sleep 30; done'; tail -30 FILE\`, as many times as needed. Do not use Monitor or sleep-and-end-turn. Logs on the VM only as /tmp/zp3-pr${n}-*.log; capture exit codes directly, never through a pipe.
- Do not read the October runs (branches pr-verify/*, notes/pr-verify/, ~/etcd-pr/etcd-*).
- Commits end with "Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>". Do not push, land, comment on GitHub, or touch \`lean\` or /shared/etcd-grove's own checkout.

## Record
Record this follow-up's effort separately: start (\`date -u +%FT%TZ\` now) and end, its VM runs and seconds (append to the VM log), its own Lean line changes (git diff --numstat from the branch head you started at, .lean files outside Code/ and GeneratedProof/), and the totals from ${BASE}. Put them under a "followup" key in notes/pr-nocrash/etcd-${n}.json (create the file if the earlier attempt did not; keep the first attempt's numbers under "first"), and a "Follow-up" section in notes/pr-nocrash/etcd-${n}.md (create it if missing, with what the PR changes and the full outcome). Commit on pr-nocrash/etcd-${n}.
Clean up at the end: \`VM_CMD='cd / && rm -rf /shared/etcd-grove-wt/pr-nocrash-etcd-${n}/.lake/build'\` as your last VM command, then remove both worktrees (\`git worktree remove --force\`); the branches stay.
Return the structured result: outcome for the PR as a whole; start_utc/end_utc/vm_builds/vm_build_seconds/lean_lines_* for THIS follow-up only; total_lean_lines_* from ${BASE}.`
}

const stage1 = DATA.filter(d => d.stage === 1)
const stage2 = DATA.filter(d => d.stage === 2)
phase('Finish cut-off')
const r1 = await parallel(stage1.map(d => () => agent(prompt(d), { label: `finish etcd#${d.n}`, phase: 'Finish cut-off', schema: RESULT })))
log('stage 1 done: ' + r1.map((r, i) => `${stage1[i].n}:${r ? r.outcome : 'failed'}`).join(' '))
phase('Long re-proof')
const r2 = await parallel(stage2.map(d => () => agent(prompt(d), { label: `long etcd#${d.n}`, phase: 'Long re-proof', schema: RESULT })))
return { stage1: r1, stage2: r2 }
