export const meta = {
  name: 'pr-nocrash-21401b',
  description: 'Continue etcd#21401 re-proof until the 12-hour mark',
  phases: [{ title: 'Long re-proof', detail: 'etcd#21401' }],
}
const DATA = [{"n": 21401, "stage": 2, "title": "Experimenting with making debug log level useful for debugging linearizability issues", "mergebase": "b3fa375141145cbd8e2f3d53e802883c2026d3f8", "head": "afd8dffbf85a6db8ca001f3e4be003051f01bcd5", "prev": {"pr": 21401, "outcome": "stuck", "branch": "pr-nocrash/etcd-21401", "start_utc": "2026-11-28T10:18:44Z", "end_utc": "2026-11-28T13:35:57Z", "vm_builds": 141, "vm_build_seconds": 5339, "lean_files_changed": 127, "lean_lines_added": 4136, "lean_lines_removed": 1251, "total_lean_lines_added": 6161, "total_lean_lines_removed": 2155, "theorem_axioms_unchanged": true, "new_axioms": ["context.WithValueReqId.wp_proof (stdlib context: WithValue at the request-id key; new)", "proto.SizeReply.wp_proof (protobuf-go: proto.Size of a registered reply model, nil or holding the model's message; new)", "grpc_prometheus.ServerMetrics.UnaryServerInterceptor.wp_proof (restated over srvInterceptorOkT at any Q, Qr, T: the closure calls the handler on the context and request it was given)"], "axioms_rereviewed": ["traceutil.Tracer.Start (otel), strengthened by the second attempt with context.reqIdFrom: unchanged", "etcd_dist.Serve_dist.wp_proof: its justification (the in-process etcdstart.Serve) builds again over the new contracts", "etcd_dist.NewPeerHandler_dist.wp_proof and PeerServe_dist.wp_proof: still true (nop logger)", "v3rpc.logUnaryRequestStats.wp_proof: removed from the trust base (the PR deleted the function; its replacements are proved over their bodies)"], "functions_reproved": ["v3rpc.newLogUnaryInterceptor", "v3rpc.requestLogFields", "v3rpc.logUnaryResponseStats", "v3rpc.newUnaryInterceptor", "v3rpc.Server", "requestid.NewContext", "etcdserverpb.RangeResponse.GetCount", "etcdserverpb.DeleteRangeResponse.GetDeleted", "the 15 generated _KV_/_Lease_/_Auth_ unary handlers", "v3rpc.quotaKVServer.Put", "v3rpc.quotaKVServer.Txn", "v3rpc.quotaLeaseServer.LeaseGrant", "v3rpc.LeaseServer.LeaseGrant", "v3rpc.LeaseServer.LeaseRevoke", "EtcdServer.Put/DeleteRange/Txn/Compact/LeaseGrant/LeaseRevoke (at reqIdTok)", "etcdstart.Serve", "client served/started theorems (KV, lease reads, lease grant, auth admin), etcdstart ServedLease*, cluster3 StartMember, every example Main/run that calls Serve"], "spec_changes": ["Chain contract with request ids: grpcRunCtxW, srvInterceptorOkT/srvInterceptorsOkT (InvGrpcReqId.lean, in etc/api/grpc.txt); v3rpc.logIcOk, v3rpc.unaryIcOk, v3rpc.etcdReqOk, v3rpc.logRespLaws", "Handler contracts at T (grpcHandlerOwnOkMdT, grpcHandlerOkMdT, grpcHandlerOwnOkT, grpcHandlerOkT; error implies resp = nil); respQr carries a boxed Rep.send", "srvCall carries reqIdTok rho ci instead of reqIdIs ci 0", "lessorGrantOkGM / lessorRevokeOkM / LeaseServer.LeaseGrant,LeaseRevoke take grpcRunCtxW and reqIdTok", "v3rpc.Server and etcdstart.Serve take the request-id generator and an id credit", "pbAuthenticateResponse.send is read-only (persisted at the server's answer)", "authSlot's lgMu reader is the interceptors' lent one (authSlot_lent)"], "summary": "Third attempt, still stuck, one step from a green build. I finished obstacles 1 and 2. The log interceptor is now proved over its body. Every served method was re-proved over the new chain contract with request ids: the generated handlers, srvCall, the quota wrappers, the lessor contracts, the client's KV, lease and auth served theorems, etcdstart, cluster3, and every example Main/run. One step is left (obstacle 3): AuthnServedOn.etcd_authenticateHandlerOk calls the server's Authenticate, whose spec requires context.reqIdIs ctx 0. Authenticate's retry loop proposes twice under the interceptor's id, and the ghost state allows one proposal per id (one claim and one wait registration per id, raft's registry keyed by data). Fixing that needs re-registrable waits and family claims, about 3 to 5 days. With that step admitted in a local check (not committed), the full lake build was green. In that check the etcd-dist, etcd-dist-lease and putget-dist collections matched their baselines with 0 sorries, so etcd_safe_nocrash itself does not depend on the open step. Its module still does not build, because it imports AuthnServedOn through auth/Link. Trust base: two new axioms (context.WithValueReqId, proto.SizeReply), the grpc-prometheus interceptor axiom restated, and v3rpc.logUnaryRequestStats gone. I updated 8 collections, etc/tcb-baseline.txt and, by hand, etcd-all-single-process.txt. The other gate checks that need no build pass. No reachable failure was found in the PR, so the outcome is stuck rather than pr-bug. I stopped at 13:36Z with time left, because the remaining redesign touches the core request-path invariants across the server's apply-thread proofs and could not land as a working piece in the remaining time. Notes are in notes/pr-nocrash/etcd-21401.md ('Follow-up 2') and notes/pr-nocrash/etcd-21401.json ('followup2'). Both worktrees are removed; the branches are kept."}}]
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
  : `It stopped early, judging the re-proof too big for its time box (it had a soft 4-hour box; it used much less). This is the fourth attempt. The second and third attempts both stopped early (after 2.4 and 3.3 hours), the third with obstacle 3 left (Authenticate's retry loop proposing twice under one request id) and an estimate of 3 to 5 days. The user wants it to keep going. Work until about 2026-11-28T19:54Z (12 hours after the second attempt began), or until done. Do NOT stop earlier because the remaining work looks large or because it cannot land as a finished piece in time: partial progress committed on the branch is exactly what the experiment measures. Start on obstacle 3 (re-registrable waits / per-id families of claims, or whatever design you judge best), commit working increments, and stop only at the deadline or when the full build is green. You have about 6 hours of wall clock from your start: attempt the re-proof for real, even if it needs a redesign of internal specs, invariants or proofs (raft's, the server's, grpc models', whatever the PR reaches). Plan the work, then do it. If you finish early, good. If at 12 hours you are not done, stop and report precisely what is proved, what is left, and your estimate of the remaining effort.`}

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
