# Review: the stop request's scope at the retention field (`srvStop.scope`, the `cmp` removal's Stage A)

Non-author review, 2026-12-06, read-only. Branch `nocmp-a/2026-12-06`, uncommitted working tree, compared with
`origin/lean`. Method: the `axiom` skill's polarity check (a changed definition inside an unchanged axiom text).
Go code read at the etcd project's pin in `etc/goose.py`: fork `upamanyus/etcd` `a86c6b486` ("v3rpc: check a
nested txn's puts against later siblings' deletes"). Line numbers below are at that revision.

## Verdict: SOUND

`etcd_dist.Serve_dist.wp_proof` is the only axiom whose statement reaches the changed definitions. It claims
the same of Go before and after the change. The code it covers is `etcdstart.Serve` and the gRPC server it
starts, with every handler registered on that server. None of that code sends on `s.stop`, receives from it,
or closes it, and none of it reaches `EtcdServer.HardStop` or `EtcdServer.Stop`. So the stop channel's message
predicate, the only place the change shows up in the precondition, is never used by the program the axiom is
about. The author's polarity argument holds.

## The change

`Proof/go_etcd_io/etcd/server/v3/etcdserver/InvRestart.lean`:

- `srvStop.scope`:
  - before: `def srvStop.scope (E : apply.AEnv GF) : Prop := E.authOn = false ∧ E.cmp = false`;
  - after: `def srvStop.scope (s : Loc) (E : apply.AEnv GF) : IProp GF :=
    iprop(⌜E.authOn = false⌝ ∗ srvCfgFieldAddr s go!"AutoCompactionRetention" ↦□ W64 0)`, persistent.
- `srvStopReq s E ρ dd`:
  - before: `srvBootApplied ρ ∗ ⌜srvStop.scope E⌝ ∗ srvDataDir s dd ∗ srvStopReaders E`;
  - after: `srvBootApplied ρ ∗ srvStop.scope s E ∗ srvDataDir s dd ∗ srvStopReaders E`.
- `srvStopReq_intro` now takes `E.authOn = false` and the retention field at 0 in place of `srvStop.scope E`.

Related sealed changes, in `StopApi.lean`:

- `srvStop.censusPart s E cfg` gains the persistent field `AutoCompactionRetention ↦□ cfg.AutoCompactionRetention'`.
  Its "compactor present" arm says `cfg.AutoCompactionRetention' ≠ 0` where it said `E.cmp = true`.
- `srvStop.keep` threads `cfg` into `srvStop.censusPart`.
- `srvStop.retention` is new: the field, out of the slot.

**Old predicate against new.** Neither implies the other:

- The old scope is a pure fact about the ghost apply environment (`E.cmp = false`).
- The new scope is a persistent points-to on the server's configuration field, and says nothing about `E.cmp`.

Each version derives "no compactor" through its own matching `censusPart` arm. The Go fact the new form rests
on is true: `NewServer` makes a compactor only when `num := cfg.AutoCompactionRetention; num != 0`
(`server/etcdserver/server.go:380-381`). And `Cleanup` closes `kv` and `be` before it stops the compactor
(`server.go:955`, `:962`, `:965-966`), which is why the stop wants no compactor. Because the two predicates are
incomparable, the axiom's precondition is neither weaker nor stronger after the change. The argument therefore
has to rest on the predicate not being used, not on a direction of implication.

## The reach

- **`etcd_dist.Serve_dist.wp_proof`.** The axiom is at
  `Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/ServeDist.lean:112`. Its statement is `Serve_dist.spec`
  in `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/ServeDist.lean`. Its auth-off arm takes
  `etcdstart.memberUpL s ρ E₀ lg γn mid Γ.kv.lm (Γ.ls mid)`:
  - `memberUpL` (`MemberLessor.lean:98-111`) holds `∃ dd, srvStopRight s E ρ.rd.raft.raft ρ id dd`;
  - `srvStopRight` (`InvRestart.lean:613-618`, sealed) holds `srvStopAddr s ↦□ stc ∗
    isChanBag γst stc (fun _ => srvStopReq s E ρ dd)`.
  
  The post is `True`. The auth-on arm, `memberUpOnL` (`MemberLessor.lean:250-264`), holds no stop right, so
  only the auth-off arm is affected. `Serve_dist.specOff`/`specOn` are targets, not axioms. `memberUpLK`, used by
  `Serve_dist.specCanon`, which is derived, reaches the same `srvStopReq` through `srvStopReqK`.
- **No other axiom.** I searched every `def`/`abbrev`/`axiom` under `Proof/` and `Spec/`, transitively from
  `srvStopRight(G)`, `srvStopReq(K)`, `srvStop.scope`, `srvStop.keep` and `srvStop.censusPart`, with comments
  stripped and name-collision false positives checked by hand. The only axiom reached is
  `Serve_dist.wp_proof`. The search was a script over the source text, not Lean, so treat it as a strong
  approximation; the hand checks covered the false positives and `bootOk`. Details:
  - The definitions reached are `memberUp`/`memberUpOn` (`etcdstart/Defs.lean`), `memberUpL`/`memberUpLK`,
    `memberStop.law`, the restart examples' `stopCand`, and the specs of `Start`/`start`/`run`/`HardStop` and of
    the restart examples' `stop`.
  - No `bootstrap.*` axiom reaches them: `bootOk` holds no stop right.
  - `NewServer_dist.wp_proof` is a theorem now (`NewServerDist.lean:36`), so the post change to `srvStop.keep`
    reaches no axiom.
  - `GracefulStop_dist` is not an axiom in `etc/tcb-baseline.txt`.
  - No part (`RaftNoAx/`, `KvRaft/`, ...) mentions these names.

## Go evidence

**What `Serve` runs.** `examples/lib/etcdstart/common.go:217-227`:

```go
func Serve(s *etcdserver.EtcdServer, addr string) error {
	gs := v3rpc.Server(s, nil, nil, grpc.KeepaliveEnforcementPolicy(...))
	l, err := net.Listen("tcp", addr)
	...
	go gs.Serve(l)
	return nil
}
```

`v3rpc.Server` (`server/etcdserver/api/v3rpc/grpc.go:44-89`) registers these services: KV (`NewQuotaKVServer`),
Watch, Lease (`NewQuotaLeaseServer`), Cluster, Auth, Health and Maintenance (`:80-89`). The axiom covers all of
them: every handler a client can reach on that server.

**Who touches `s.stop`.** In the whole fork, the field `stop` of `EtcdServer` appears at exactly three places:

- `server.go:571`, `s.stop = make(chan struct{})`, in `start`;
- `server.go:854`, `case <-s.stop: return`, in `run`'s loop;
- `server.go:1354`, `case s.stop <- struct{}{}:`, in `HardStop` (`:1352-1358`).

Nothing closes it.

**Who reaches `HardStop`.** The callers in the fork are:

- `EtcdServer.Stop` (`server.go:1372`);
- `tests/framework/integration/cluster.go:1205`, test code.

The callers of `EtcdServer.Stop` are `server/embed/etcd.go:470` and `embed/doc.go:39`, a comment. `Serve` never
reaches `embed`. Neither `Stop` nor `HardStop` is in an interface that `EtcdServer` is passed through: the only
interfaces with a `Stop()` method in `server/` are the lessor (`lease/lessor.go:140`), the rafthttp transport
(`api/rafthttp/transport.go:89`) and the compactor (`api/v3compactor/compactor.go:39`). So no dynamic dispatch
reaches it either.

**The handlers.** A grep for `stop` in `api/v3rpc` (non-test) finds only:

- the error mapping `ErrStopped` (`util.go:55`);
- the health notifier's `stopServe` (`health.go:71-78`), which sets the gRPC health status to NOT_SERVING;
- comments and identifiers that merely contain the word.

Specific handlers:

- `MoveLeader` calls `EtcdServer.MoveLeader`, not `Stop`.
- Defragment calls the notifier's `defragStarted`/`defragFinished`, which change the health status only.
- `Downgrade`, Alarm, Status, Hash/HashKV and Snapshot propose, read or stream. None sends on `s.stop`.
- `TryTransferLeadershipOnShutdown` (`server.go:1319`) is called only from `Stop` (`:1369`).

**A server stop that does not use `s.stop`.** Removing the local member (`Cluster.MemberRemove`, once applied)
ends `run` through `s.errorc`: `applyAll` calls `go s.stopWithDelay(...)` (`server.go:1245`), which sends on
`s.errorc` (`:1379-1387`), and `run` returns at `:850-852`. A rafthttp critical error (`snapshot_sender.go:113`)
does the same. Neither path sends a stop request, so neither touches `srvStopReq`, and this change cannot affect
them. Whether `run`'s `errorc` exit is covered is a question for `run`'s own proof, not for this axiom.

**The in-process proof agrees.** The proved `etcdstart.Serve.spec`
(`Spec/github_com/mit_pdos/etcd_grove/examples/lib/etcdstart/Serve.lean:52-72`) does not take the stop right at
all. And `Serve.lean`, `ServeAt.lean` and `Served.lean` under `Proof/.../etcdstart/` never mention `srvStop`. The
stop right in `memberUpL` is a resource that `Serve_dist`'s precondition consumes and the code never uses. An
in-principle proof of the axiom drops it, by affinity, before proving the body. The triple without the stop
right is the same before and after the change, so the axiom claims the same of Go.

## Caveats

- **C1 (the argument is a code-reachability argument).** It holds only while `Serve` and every handler it
  registers stay unable to reach `HardStop`/`Stop`. That covers a later etcd pin, a changed `etcdstart.Serve`,
  or a new service on the server, for example an admin RPC that stops the member. A change of that kind
  reopens this review. `Serve_dist`'s docstring (the paragraph that, since #85 S3, explains that `memberUpL`
  holds the run pool) could gain one sentence: the stop right in `memberUpL` is never used by `Serve`, so changes
  to `srvStopReq` do not change the claim.
- **C2 (the reach list is from source text).** The transitive search was a script over the Lean source, not a
  `#print axioms`/TCB run on a build. A definition reached only through notation or an instance would be
  missed. I saw none among the definitions involved, which are plain `def`s with named references.
- **C3 (land-request bookkeeping).** The text of `Serve_dist.wp_proof` is unchanged, but its meaning moves
  through the sealed `srvStopRight`'s message predicate. By coordinator-E's rule (#8 7391183478), list it in the
  land request's self-check as a change to the axiom's precondition, citing this review.
