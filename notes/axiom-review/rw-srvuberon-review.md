# `EtcdServer.rangeStream`, `EtcdServer.leaseTimeToLive`, `etcd_dist.Serve_dist` under route R-W's strengthened definitions (#81, grpc lead 9, reviewer s9r, 2026-12-05)

Non-author review in the `axiom` skill's way (option (c') of coordinator-E, #81 7433611824). Read-only: no Go
program, translation or Lean was built (no VM job); every attempt below is by reading the Lean text at the branch
and the Go code at the pin. The question: **through the definitions route R-W strengthens (D1, D5', D7, D8/D9), can
any of the three axioms yield a fact about Go that the code does not have?**

## The axioms (unchanged text; their meaning moves)

| axiom | file | pre conjuncts the change reaches | post |
|---|---|---|---|
| `EtcdServer.rangeStream.wp_proof` | `Proof/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__rangeStream.lean:28`, spec `Spec/.../EtcdServer__rangeStream.lean` | `isServerReqM`, `isServerReadM` | readers back, trace, `rangeRequestBack`, `applyErrIs`/`rangeReadErr`/`Ξ`; each sent chunk a `rangeChunkIs` |
| `EtcdServer.leaseTimeToLive.wp_proof` | `Proof/.../EtcdServer__leaseTimeToLive.lean:29`, spec `Spec/.../EtcdServer__leaseTimeToLive.lean` | `isServerReqM`, `isServerReadM` | `levelTok`, `r ↦{dq} v`, a fresh owned `LeaseTimeToLiveResponse` or an error, lease-history facts under `leaseTTLRow` |
| `etcd_dist.Serve_dist.wp_proof` | `Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/ServeDist.lean` (axiom at the end of the file), spec `Spec/.../dist/ServeDist.lean:76` | `memberUpOnL` (→ `isServerReqM`/`isServerReadM` at `true`) or `memberUpL` (→ `isServerReq`/`isServerRead`) | `True` |

Revision reviewed: branch `grpc-s8r3/2026-12-05` at `9aff356cdb` (pushed head), against `origin/lean`'s merge base
`dfeb0e0c60`. The branch does not touch any of the three statement files (`git diff origin/lean...9aff356cdb --stat`).
Go: etcd fork pin `d60ae0595` (`.lake/go-src/etcd`), `examples/lib/etcdstart/common.go` at the branch.
Build evidence (not mine): full `lake build` of the branch, "Build completed successfully (73839 jobs)"
(`s8r5/b5.log`, `s8r7/b0.log`).

## The change and where it lands in the three statements

From `s8r6/reach-final.txt` (namespace-aware scan) and the ledger's 2026-12-05 entries, re-read here in the Lean
text. Three distinct routes:

**R1. `srvUberOn` (auth on only).** `isServerReadM true` → `srvReadFieldsAtM` (`ReadOn.lean:70`) →
`srvKVInvsM true s E γr = srvKVInvsOn E γr ∗ srvUberOn s` (`ServerOnDefs.lean:278`) → `srvUberOn s`
(`ServerOnDefs.lean:254`) = `□ ∀ E γa ua, ⌜E.authMode = .on γa⌝ → srvUberBase s ua E -∗ (∀ γc, ∃ stl, … ∗ uberKVC …) ∗
(∀ stl bel T Pk Wb, … -∗ isAuthStepsX … -∗ uberAdmC …)`. Reached inside it: `applierTriples` (via `srvUberBase` and
`uberOwn` in `uberKVC`/`uberAdmC`'s pres), `auth.respOk` (via `isAuthStepsX`), `dispatchAnswer` and everything under it
(`cmpRespOk`, `putAnswerIs`/`putRespRt`, `deleteAnswerIs`/`delRangeRespRt`, `rangeOutcomeIs`/`rangeRespFz`,
`adminRespRo`). Polarity, checked: `applierTriples` and `respOk` sit in triples' posts on the left of a wand inside
`srvUberOn`, so stronger posts make `srvUberOn` weaker, the axioms' pres weaker, the axioms formally stronger (the
ledger's "claim more" is right); `dispatchAnswer` in `uberKVC`/`uberAdmC`'s posts goes the other way.

**R2. the wait registry (both modes).** `isServerReqM` → `srvReqFieldsAtM` (`ReqOn.lean:486`) → `waitInvM`
(`ReqOn.lean:448`) → `isWait w … (reqWaitRM on ρ E)` → `reqWaitRM`'s `⌜Ψ = resultΨM on E ρ rq F⌝` → `resultΨ`/`resultΨOn`
→ `applyResultIs`/`dispatchResult`/`dispatchAnswer`, `grantArM`/`grantAnswer`/`grantRespIs`, `revokeArM`/`revokeRespIs`.
The registration condition is a parameter of the registry's invariant: both polarities (the registrant receives
`Ψ`, the triggerer owes it).

**R3. `mvcc.kvPtrIs` (D1).** `isServerReadM`/`isServerRead` → `apply.isApplyLessor` (`apply/Contracts.lean:403`) →
`revokeClause` (`:347`) → `mvccDeleter rd γ` (`Spec/.../storage/mvcc/Api.lean:468`, in `Revoke`'s pre and post) → its
post `mvccTxn t γ trace (.write σ [])` → `mvccTxnI` (`Api/TxnHandle.lean:77`) → `isTxnWriteT` (`Api/TxnSteps.lean:215`) →
`storeTxnWriteIs … pend` (`InvStore.lean:5867`) → `"%Hps" ⌜ps.length = pend.length⌝ ∗ "Hkvs" changesAre ps ilog pend`
(`InvStore.lean:5881-5882`) → `kvPtrIs` (`InvStore.lean:5601`).

None of the three posts names a changed definition: `rangeChunkIs` (`RangeStreamDefs.lean:87`) states the chunk's
key-values with `txn.kvsIs`/`kvIs` (`txn/Requests.lean:431,444`: program fields `↦□` only, no hidden cell, no
`kvPtrIs`) and its header with `respHdrOwn` (unchanged); `leaseTimeToLive`'s post holds the fresh reply as one owned
struct points-to, `applyErrIs`, `errIsTrue`, and `leaseTTLRow` (`LeaseRead.lean:95`: raft and lessor ghost facts
only), `leaseTTLAt`, `leaseAbsentFrom`; `Serve_dist`'s is `True`. So nothing changed flows **out** of any of the three
to its caller; the only question is whether the weaker or different pre admits a state in which the Go call panics or
its (unchanged) post is false.

## Attempts

### A1 (R1, all three with auth on): use the weaker `srvUberOn` to meet the pre where the old one could not be met. **Fails: `srvUberOn` is a consequence of the pre's own `isPkgInit`.**

`srvUberOn_of_kit (hk : uberKitM true) (s) : isPkgInit apply ⊢ srvUberOn s` (`UberKit.lean:65`; `uberKitM`, `:38`, is a
conjunction of Props: the uber-applier's and base applier's linked specs). A closed term of `uberKitM true` exists on
the branch: the anonymous tuple `⟨apply_uber_apply_kv_latest, …, applierV3backend.wp_Apply⟩` that
`wp_NewServerGAtA_authOn` (`Results.lean:2325`) passes, which the branch's full build type-checks against the new
definitions. `apply` is an import of `etcdserver`, so `isPkgInit pkg_id…etcdserver` (in `rangeStream`'s and
`leaseTimeToLive`'s pre; `Serve_dist` has `isPkgInit etcdstart`, whose dependency closure contains both) gives
`isPkgInit apply` (`isPkgInit_unfold_deps`, Perennial `Golang/Theory/Pkg.lean`; the instance is
`define_is_pkg_init srvInit`, `BaseApply.lean:465`). `srvUberOn s` is a separate persistent conjunct of the pre, not
under the `∃ v` (it does not mention `v`). Hence, over the trust base the kit rests on, each axiom with the new
`srvUberOn` is equivalent to the same axiom with `srvUberOn` dropped, and so was the old one on `lean` with the old
kit. The R1 strengthening adds **no** claim: whatever `srvUberOn` says, any client that can call these axioms at all
already has it. (The derivation also needs `apply.Assumptions`/`raft.Assumptions` instances in scope: Props about the
semantics that every closed result instantiates together with `etcdserver.Assumptions`.)

Caveat, stated plainly: the kit's proofs (`uberApplier.dispatch`'s three) still call the refuted Warn axioms
(`notes/axiom-review/warn-request-size-frame.md`, F1) on `lean` and at `9aff356cdb`; the redundancy is "relative to
the TCB", as on `lean`. It becomes relative to true axioms once s8r7's last commit (the true Warn spec) lands **and the
kit tuple still closes**: that is exactly what R-W is for. Check it then (full build; `etc/tcb-report.py --roots
'wp_NewServerGAtA_authOn'` should no longer list the old Warn statements).

Independently of the redundancy, none of the three Go bodies runs the uber-applier: `rangeStream`
(`v3_server.go:198-273`) calls `txn.Range`/`txn.Count` over `s.KV()`, `s.Logger()`, `rs.Send`, `proto.Size(resp)` and
`s.Cfg.MaxRequestBytes`; `leaseTimeToLive` (`:637-696`) calls `isLeader`, `waitAppliedIndex` (`s.applyWait`, `:459`),
`s.lessor.Lookup/Remaining/TTL/Keys/Demoted`, `waitLeader`, `leasehttp.TimeToLiveHTTP`; `etcdstart.Serve`
(`examples/lib/etcdstart/common.go:217-227`) builds the gRPC server, listens and starts `gs.Serve(l)`; the apply loop
is started by `s.Start()`, not by `Serve`.

### A2 (R1, `respOk`): extract `respOk`'s owned hidden cells for a reply the axiom's code creates or touches. **Fails.**

`respOk` occurs only inside `isAuthStepsX`, on the left of a wand in `srvUberOn`: a client gets nothing from it, it
must supply it to instantiate `srvUberOn`'s admin arm (and A1 makes even that moot). None of the three bodies
creates or touches an `Auth*Response`: the admin replies are created by `authStore.*` on the apply thread
(`auth/store.go`), headed by `applierV3backend` (`apply/backend.go`), and returned unchanged by the v3rpc handlers
(`api/v3rpc/auth.go:35-170`: `resp, err := as.authenticator.X(ctx, r); … return resp, nil`, no `hdr.fill`), which also
backs D8/D9's freezing of the header's five fields (`header.fill`'s call sites, `api/v3rpc/{lease,key,maintenance}.go`,
none in `auth.go`).

### A3 (R2, `rangeStream`, `leaseTimeToLive`): a client-built server whose wait registry carries the new `Ψ`, to make the call panic or its post false. **Fails: neither body reads `s.w`.**

The pre must hold for any `s` that meets it, client-built or not, and did on `lean` too. The two bodies never
`Register`/`Trigger` on `s.w` (grep of both bodies; `waitAppliedIndex` waits on `s.applyWait`, an `isWaitTime`, unchanged,
`ReadOn.lean:82`), so the content of the registry's registration condition cannot affect their behaviour or the
truth of their posts: the axiom with `waitInvM` dropped from the pre implies the one with it, whatever `resultΨ` says.

### A4 (R2, `Serve_dist`): the handlers `Serve_dist` starts now receive more from the registry (`grantRespIs`/`revokeRespIs` with `pbMsg … r []`, `putRespRt`, `adminRespRo`'s frozen reply, …); is any of it false of the reply Go hands them? **Fails.**

Each received object is made on the apply thread by proved code that now proves the new conjuncts
(`applierV3backend.{LeaseGrant,LeaseRevoke,Compaction}` run `pbMsg_alloc` on the literals; `txn.put`/`deleteRange`/
`asembleRangeResponse` likewise; the admin backends `adminResp_pbMsg`, `newHdr_freeze`), and is triggered after
`Apply` returns (so after `dispatch`'s deferred `Warn*`). After the trigger, Go writes only what the answers leave
owned: `ls.hdr.fill`/`s.hdr.fill` (`api/v3rpc/lease.go:49,58`, `key.go:58,100,…`) write `ClusterId`, `MemberId`,
`RaftTerm`, `LeaderId` (`respHdrOwn`: owned in `grantHdr`, `appliedHdr`) and `Revision` only when `0`
(`header.go:40-45`; `grantHdr` has `Revision ↦□ rv` with `rv = |log| - 1 ≥ 1`), and `EtcdServer.Compact` writes
`Header.Revision` (`v3_server.go:425-430`; `cmpRespOk` keeps it owned). The apply-thread range reply whose header ids
`rangeRespFz` makes read-only is delivered to no handler: the server never proposes an `InternalRaftRequest{Range: …}`
(only `DeleteRange`, `Put`, `Txn`, … in `v3_server.go`; a linearizable `Range` reads locally), and a foreign id finds no
waiter. Above all, `Serve_dist`'s docstring argument is "the in-process `etcdstart.Serve.wp_proof` proves the same
body", and that proof (`etcdstart/Serve.lean:40`, linked in `etcdstart/Link.lean:220`) takes the same
`isServerReqM`/`isServerReadM` (`Spec/.../etcdstart/Serve.lean:62`) and builds on the branch: the handlers' use of the
new answers is mechanically checked in process. What `Serve_dist` trusts beyond it (the cross-machine wiring,
`grpcCliPI`/`grpcSrvPI`, the no-refusal conjunct) does not mention any changed definition.

### A5 (R3, all three): `kvPtrIs`'s `unknownFields' := slice.nil`, through the lessor's contract. **Fails: the occurrence is vacuous.**

`mvccDeleter`'s only `mvccTxn` is at `.write σ []`; there `storeTxnWriteIs`'s `⌜ps.length = pend.length⌝` makes `ps = []`
and `changesAre [] ilog [] = [∗list] over [] = emp`. So `mvccDeleter`, `revokeClause` and `isApplyLessor` denote the same
propositions under the old and the new `kvPtrIs` (provable `⊣⊢` by unfolding; not built). No change of claim at all.

### A6 (D1 elsewhere: `□ isMvcc` in `isServerReadM`, as the D1 ledger entry says): `rangeStream` reads through mvcc; does a weaker store contract admit a store whose reads make it panic? **Fails.**

I did not find a `kvPtrIs` occurrence inside `isMvcc`'s body (`Api.lean:171-200`: `isStore`, `isReadView`,
`isWriteView`, `locIs`, pools, certificates; the scan prints shortest paths only, so this was not exhaustive). Taking the
worst case anyway: a read's key-values described by `kvPtrIs` sit in a read contract's post (stronger: the pre
demands more, the axiom claims less); write-transaction handles carry it both ways, but `rangeStream` opens no write
transaction. And nothing in `rangeStream`'s Go depends on a key-value's unknown fields: it copies `resp.Kvs` into a
fresh `RangeResponse`, clones the last key, and calls `proto.Size(resp)`, which counts unknown fields of any length
without panicking. Its post gives the caller `kvIs` (program fields), never `kvPtrIs`. The new fact itself (unknown
fields nil) is proved at every producer on the branch except the decoder, which is `proto.Unmarshal.wp_proof` at
`KeyValue` (T1-nil, `notes/axiom-review/t1-nil-unmarshal-kv.md`, survives): a client can get it from those, not from
these three axioms.

### A7 (crossWorld check): does any new conjunct put a pure equation about an opaque function of a pointer under bare persistent cells? **No.**

The new conjuncts are points-tos, `pbMsg` (`raft/v3/InvPbCore.lean`: an `inv pbN` over the hidden cells with a
ghost flag, the unknown fields frozen beside it, and `ufWire (pbSchemaOf …) uf`, a pure fact of the type's schema and a
byte list, location-free), and `↦□` of fields. No opaque function of a location appears.

## Verdicts

- **`EtcdServer.rangeStream.wp_proof`: survives.** R1 is redundant (A1), R2 is about a field the body never reads
  (A3), R3 is vacuous (A5), D1 through `isMvcc` cannot matter to its Go (A6); its post names no changed definition.
- **`EtcdServer.leaseTimeToLive.wp_proof`: survives.** Same as `rangeStream` (A1, A3, A5); its body touches no mvcc
  transaction, no applier, no wait registry; its post's lease facts and `leaseTTLRow` name no changed definition.
- **`etcd_dist.Serve_dist.wp_proof`: survives.** R1 redundant with auth on (A1; with auth off `srvKVInvs` has no
  `srvUberOn`); R2's new answers are true of the replies Go hands the handlers, and their use is the in-process
  `etcdstart.Serve.wp_proof`, built on the branch (A4); R3 vacuous (A5); post `True`.

The formal "claims more" the ledger correction records is real in the text but empty in content: through R1 it is a
weakening by a conjunct the pre already implies; through R2/R3 it changes nothing the three bodies depend on.

## Not tried

- No Lean check of the two equivalences argued (A1's "pre ⊣⊢ pre without `srvUberOn`", A5's `mvccDeleter` unchanged).
  If wanted, both are short lemmas in a linking module (A1 needs the kit tuple, so it is linking-tier); a VM
  `lean-check` of them is the one VM job I would ask for.
- No `etc/tcb-report.py --roots` (needs a build): which axioms the kit tuple rests on at `9aff356cdb` and after the Warn
  commit.
- Not exhaustive over every occurrence of `kvPtrIs` under `isMvcc` and `isServerReq*`'s other conjuncts (the scan's
  shortest paths); A6's argument covers them by polarity and by what `rangeStream`'s Go reads.
- Reviewed at `9aff356cdb` only. s8r7's continuation (D6' `txnRespRt` into `txnAnswerIs`/`dispatchAnswer`, D10
  `authnAnsM`, the Warn text) reaches the same three axioms by the same routes (R1 through `dispatchAnswer`/
  `applierTriples`, R2 through `resultΨ`); A1, A3 and A4 apply unchanged **provided** the kit tuple and
  `etcdstart.Serve.wp_proof` still build, and no D6'/D10 conjunct lands in one of the three posts.
- Not reviewed: the other four axioms the correction lists (`monitorClusterVersions`, `monitorStorageVersion`,
  `NewPeerHandler_dist`, `etcd_noRefusal`), nor the soundness of `proto.Size`/the Warn axioms the kit uses.

## Suggestion (not applied)

Make the R1 redundancy mechanical, so future reach scans stop flagging `srvUberOn`: a linking-tier lemma
`srvUberOn_free : isPkgInit pkg_id…etcdserver ⊢ srvUberOn s` from the kit tuple, cited in the three docstrings (or in
the reach gate's allow-list). Dropping `srvUberOn` from the pres would be a statement change (coordinator's call), and
by A1 an equivalent one.
