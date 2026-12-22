/-
`s.leaseTimeToLive(ctx, r)` (`v3_server.go`), names only: a trust-boundary contract. Lean-first (no Rocq counterpart); the lease-read plan
(`notes/lease-read-plan.md`, 2026-10-31), vocabulary `LeaseRead.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseRead
public import Proof.net.http.NetCtx
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SrvCtxWeak

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`leaseTimeToLive.spec` without its deployment premise** (narrow R1, 2026-12-21): the same triple, without the
leading `leasePeersOk →` (`leaseTimeToLive.spec` is `leasePeersOk → specPeer`, by `rfl`). A contract at this statement
is a trust-boundary axiom of its own, resting on the cluster's peer URLs that `isServerReqM` already carries; the chain
from the gRPC lease reads up to `Serve_dist`'s auth-off half takes it as a hypothesis (`…P`). -/
abbrev EtcdServer.leaseTimeToLive.specPeer : Prop :=
  ∀ (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (γl : GName)
    (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (r : Loc) (dq : DFrac)
    (v : etcdserverpb.LeaseTimeToLiveRequest) (m : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvLessorRd s γl ∗ srvPeerRt s ∗
      context.isContext ctx cd ∗ http.netCtxOkC ctx ∗ v3rpc.ctxCauseOk ctx ∗ lease.lessorRdPool γl ∗ levelTok lease.lessorLvl ∗ ⌜threadBound GF ≤ 2 ^ 30 - 1⌝ ∗
      lease.lessorLb γl m ∗ levelTok v3rpc.ctxErrLvl ∗ srvReadReader s γr ∗ r ↦{dq} v }}
    (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"leaseTimeToLive"))
      (Val #(GoInterface.ok ctx))) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok lease.lessorLvl ∗
      levelTok v3rpc.ctxErrLvl ∗ srvReadReader s γr ∗ r ↦{dq} v ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ w : etcdserverpb.LeaseTimeToLiveResponse, resp ↦ w ∗
          ⌜w.Header' ≠ null⌝ ∗ ⌜w.ID' = v.ID'⌝ ∗
          (∃ hv : etcdserverpb.ResponseHeader, w.Header' ↦ hv ∗
            ∃ uh : List w8, hv.unknownFields' ↦* uh ∗ ⌜ufWire EtcdPb.respHeaderSchema uh⌝) ∗
          (∃ u : List w8, w.unknownFields' ↦* u ∗ ⌜ufWire EtcdPb.leaseTTLRespSchema u⌝) ∗
          (∃ kbs : List GoSlice, w.Keys' ↦* kbs ∗
            [∗list] kb ∈ kbs, ∃ k : List w8, kb ↦* k ∗ ⌜sint.Z kb.len < 2 ^ 63 - 1⌝) ∗
          □ (leaseTTLRow s γl -∗
              (∃ i : Nat, ⌜m ≤ i⌝ ∗ lease.leaseTTLAt γl i v.ID' w.GrantedTTL') ∨
              lease.leaseAbsentFrom γl m v.ID')) ∨
       (⌜resp = null ∧ err ≠ GoInterface.nil⌝ ∗ applyErrIs err ∗
          □ (∀ e : GoInterfaceOk,
              globalAddr go_etcd_io.etcd.server.v3.lease.ErrLeaseNotFound ↦□ GoInterface.ok e -∗
              errIsTrue err (GoInterface.ok e) -∗ leaseTTLRow s γl -∗
              lease.leaseAbsentFrom γl m v.ID'))) }}

/-- **`s.leaseTimeToLive(ctx, r)`** over its body: what holds of the leader's answer and of a forwarded one alike.
The context's `http.netCtxOkC` and the level token `v3rpc.ctxErrLvl` (returned) are the forwarding's: its
`context.WithTimeout` child, given to net/http's client, carries the chain form (`http.netCtxOkC_from`), and its causes
come from `v3rpc.wp_WithTimeout_parent`, which borrows the token; as `LeaseRenew.spec`'s. -/
abbrev EtcdServer.leaseTimeToLive.specBody : Prop :=
  ∀ (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (γl : GName)
    (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (r : Loc) (dq : DFrac)
    (v : etcdserverpb.LeaseTimeToLiveRequest),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvLessorRd s γl ∗ srvPeerRt s ∗
      context.isContext ctx cd ∗ http.netCtxOkC ctx ∗ v3rpc.ctxCauseOk ctx ∗ lease.lessorRdPool γl ∗ levelTok lease.lessorLvl ∗ ⌜threadBound GF ≤ 2 ^ 30 - 1⌝ ∗
      levelTok v3rpc.ctxErrLvl ∗ srvReadReader s γr ∗ r ↦{dq} v }}
    (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"leaseTimeToLive"))
      (Val #(GoInterface.ok ctx))) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok lease.lessorLvl ∗
      levelTok v3rpc.ctxErrLvl ∗ srvReadReader s γr ∗ r ↦{dq} v ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ w : etcdserverpb.LeaseTimeToLiveResponse, resp ↦ w ∗
          ⌜w.Header' ≠ null⌝ ∗ ⌜w.ID' = v.ID'⌝ ∗
          (∃ hv : etcdserverpb.ResponseHeader, w.Header' ↦ hv ∗
            ∃ uh : List w8, hv.unknownFields' ↦* uh ∗ ⌜ufWire EtcdPb.respHeaderSchema uh⌝) ∗
          (∃ u : List w8, w.unknownFields' ↦* u ∗ ⌜ufWire EtcdPb.leaseTTLRespSchema u⌝) ∗
          (∃ kbs : List GoSlice, w.Keys' ↦* kbs ∗
            [∗list] kb ∈ kbs, ∃ k : List w8, kb ↦* k ∗ ⌜sint.Z kb.len < 2 ^ 63 - 1⌝)) ∨
       (⌜resp = null ∧ err ≠ GoInterface.nil⌝ ∗ applyErrIs err)) }}

/-- **`s.leaseTimeToLive(ctx, r)`** (names-only, a contract; the lease-read plan's S1, the user's
choice), any goroutine, at a context, with the request side's and the read side's server facts, its
lessor (`srvLessorRd`), the lessor's reader pool (`lessorRdPool`; a reader slot of the lessor's
lock until the lease-src plan, 2026-11-02: on the leader the slot is borrowed for `Lookup` and given
back before `Remaining()`, `Keys()` and `Demoted()`, which take the token one after another, each
releasing its lock on return, `v3_server.go:636-675`; a follower takes no lessor lock) and the
level-0 token of the lessor's and the leases' leveled pools (`levelTok lease.lessorLvl`), which it
returns (stage B3, 2026-11-12: on the leader each lock it read-locks is a level-0 pool's; a follower
read-locks none that a pool lends: `waitLeader` takes the cluster's `sync.Mutex`, `cluster.go:134-138`,
and reads the leader atomically, `server.go:1734,1760`; `leasehttp.TimeToLiveHTTP`, `http.go:224-278`,
marshals, posts through `s.peerRt` and unmarshals under no etcd lock, and Go's HTTP client takes no
read lock; neither path calls `lessor.Renew` or a checkpointer), reading `r`: on
`nil`, a fresh response (owned) with a fresh header (owned, not nil: the leader's
`&pb.ResponseHeader{}`, under `// TODO: fill out ResponseHeader`; a follower's decoded by
`proto.Unmarshal` from the leader's reply, whose header etcd's lease handler sets, empty too;
stated 2026-11-01 for the gRPC handler's `fill`, `notes/lease-grpc-plan.md`; a reply whose
response has no header panics that `fill`, `issues/etcd-leasehttp-timetolive-nil-header-panic.md`); on an error, no response and one of the
server's or the lessor's package errors (`applyErrIs`: `ErrStopped`, `ErrTimeoutWaitAppliedIndex`,
`ErrLeaseNotFound`, `ErrLeaderChanged`, `ErrNoLeader`, `ErrTimeout`, `ErrCanceled`). The response
is about the asked lease (`ID`; stated 2026-11-02 for the closed lease example,
`notes/lease-ex-plan.md`): the leader's literal has `ID: r.ID`, and a follower's
`leasehttp.TimeToLiveHTTP` returns only a reply whose `LeaseTimeToLiveResponse.ID` is the asked ID
(`lease: TTL id mismatch` otherwise, `http.go:274`). (F7 fork, 2026-11-26, SPECULATIVE: the ledger's entry of that
date, `notes/axiom-review/f7fork-leasettl-keys-contract.md`) The response's keys are owned (`w.Keys' ↦* kbs` and
each key's bytes, of a length below `2 ^ 63 - 1`): on the leader `kbs := make([][]byte, len(ks))` and `kbs[i] =
[]byte(ks[i])`, fresh copies of the lessor's key strings, or, without `Keys`, `nil` (`v3_server.go:652-659`); on a
follower they are decoded by `proto.Unmarshal` into a fresh `LeaseInternalResponse` (`http.go:269-271`), whose
repeated `bytes` field protobuf-go copies out of the body (`consumeBytesSlice`, `internal/impl/codec_gen.go:5577`:
`append(emptyBuf[:], v...)`, whatever the `AliasBuffer` flag, which `proto.Unmarshal` never sets; an empty key is
`emptyBuf[:]`, of capacity 0, owning nothing; `notes/etcd-dist-f7-fork/unmarshal_alias_test.go`), and nothing else keeps the decoded
message; a key is at most a request's size. Nothing is stated of its TTL or which keys: on the leader it looks the lease up again (`Lookup`,
`Remaining`, `TTL`, `Keys`, `Demoted`, after `waitAppliedIndex`), on a follower it asks the leader
(`waitLeader`, `leasehttp.TimeToLiveHTTP` to each of its peer URLs, until the request's timeout),
so the keys are another lessor's or another lookup's (`issues/etcd-lease-timetolive-keys-toctou.md`).
**Its assumption on the cluster**, the premise `leasePeersOk` (`LeaseRead.lean`; until the axiom
review of 2026-11-02, `notes/axiom-review/lease-ttl-id.md`, it was only this docstring's, and a
program serving a peer address with an empty `200` got a proof of a panicking call): whatever
serves `/leases/internal` at the leader's peer URLs answers 200 only with a `LeaseTimeToLiveResponse`
and its header set, as etcd's lease handler (`leasehttp.NewHandler`) does; a 200 reply without the
former panics (`issues/etcd-leasehttp-timetolive-nil-response-panic.md`). A peer listener that does
not serve that path (the examples' members serve only the raft handler, `examples/lib/etcdstart`'s
`NewMember`) answers 404, which `TimeToLiveHTTP` reads as `ErrLeaseNotFound`: an error the triple
allows, though the lease may exist (seen 2026-11-02, `examples/etcd/lease/leasekv_cluster_test.go`).

**What the answer says of the lessor `γl`** (the lease-expiry plan's E2, revision 5, the user's,
2026-11-05), at the caller's lower bound `m` of its history (`lessorLb γl m`), under the lease-TTL
row (`leaseTTLRow s γl`: `s` is its cluster's only member, no membership change is admitted, in its
first start): a found lease's `GrantedTTL` is its TTL at an index `≥ m`, or the lease is absent from
`m` on; `ErrLeaseNotFound` (`errIsTrue` against it) means it is absent from `m` on. Why it is true of
Go (`v3_server.go:636-696`): *the leader path* (`isLeader()` true at the check), without the row:
`Lookup` runs after the check, at an index `≥ m` (the caller's `lessorLb γl m` and the history's
monotonicity); found, `GrantedTTL` is `le.TTL()`, the lease's `ttl` field, written only by `Grant`
before the lease enters the map (`lessor.go:301-302`; `ttlTie`); not found, `Lookup` returned `nil`.
*The forwarded path* (`isLeader()` false), under the row: `s`'s first start (its node made by
`StartNode`, `nodeStartedFresh`, so its log began as the bootstrap's configuration changes, and its
lessor's history begins empty) applies no lease before raft stores its leadership (`r.lead` is
stored from the `Ready` before its committed entries are sent to the apply loop,
`raft.go:190-202,237`), and a sole voter (every committed configuration `{mid}`, `confAt`) keeps
it once it has it: CheckQuorum counts the leader itself active (raft `raft.go:967-969,1299-1310`),
the shutdown's leadership transfer is skipped for a single voter (`server.go:1258,1316`),
`MoveLeader` rejects a transferee that is not a member (`server.go:1268-1271`) and raft ignores a
transfer to itself (`raft.go:1667-1669`), no other member exists to send a higher term or a
snapshot, and the trusted transport contract (decisions.md D21b (A)) delivers only the cluster's
members' messages; so at the check's index (`≥ m`) the lessor had no lease at all, whatever the
forwarded reply (`404`, which the examples' raft-only peer listeners answer,
`etcdstart/common.go:172`, or another answer). Hence the found arm's disjunction and the not-found
arm (Go's returned errors are leaves: `errIsTrue` with `ErrLeaseNotFound` means `err` is it).
Without the row both are false (a follower forwards to another member's lessor; a restarted member
applies replayed grants before its election and forwards: review round 3, R7). A change admitting
configuration changes or restarts with leases must revisit this spec.
(k8s 7f-4, Addendum T-h6, the fix of a refutation found by etcd-grove-81's context-key sweep:
`notes/leasetimetolive-value-refuted.md`) The context holds nothing at the keys net/http's client reads
(`http.netCtxOk ctx`): on a follower it runs `cctx := context.WithTimeout(ctx, ...)` and
`leasehttp.TimeToLiveHTTP(cctx, ...)` over a `*http.Transport`, whose `roundTrip` calls
`httptrace.ContextClientTrace(cctx)` (go1.27.3 `net/http/transport.go:614`), a `Value` call the
`*timerCtx` answers as `ctx` (its `value()` walk); the dial and lookup paths read the two `nettrace`
keys. Without it a context whose `Value` panics at the first key met the premise and the call panicked
(`TestLeaseTimeToLiveFollowerValuePanics`, `examples/etcd/lease/ctxsweep_test.go`). (k8s 7f-4, Addendum
T-k, the fix of a refutation: `notes/renewhttp-cause-refuted.md`) The context's causes are context errors
or etcd's no-leader error (`v3rpc.ctxCauseOk ctx`, which grpc's run context gives): on a follower,
`leasehttp.TimeToLiveHTTP(cctx, ...)` returns, once `cctx` is done, net/http's `context.Cause` of its
child of `cctx` in a `*url.Error` (go1.27.3 `net/http/transport.go:675, 698`), and `leaseTimeToLive`
calls `errors.Is(err, lease.ErrLeaseNotFound)` on it (fork `673da07c8f`
`server/etcdserver/v3_server.go:686`); `cctx` is a `*timerCtx` over `ctx`, whose causes are its own
(`Canceled`, `DeadlineExceeded`) or `ctx`'s. Without it, a context made by `WithDeadlineCause` with a
cause whose `Is` method panics met the premise, and the call panicked
(`TestLeaseTimeToLiveFollowerCausePanics`).
(errors-is-deadline, 2026-11-23) Since then the post's `applyErrIs` also says that the error tree's
errors of type `context.deadlineExceededError` hold `deadlineExceededError{}` (`deTyped`). Go's
typing makes this true of every Go error: `deadlineExceededError` is a field-less struct type, whose
only value is `deadlineExceededError{}`. The model does not type interface values, and `togRPCError`
compares the error with `context.DeadlineExceeded`, so the fact is stated. It was accepted by the
coordinator under the user's approval of the same typing class (2026-11-23), and review was
requested on #31.
(R-W T2, 2026-12-04, #81, `notes/axiom-review/leasettl-uf.md`) The response's and its header's unknown fields are owned,
as protobuf-go's decoder leaves them at their schemas (`w.unknownFields' ↦* u`, `ufWire EtcdPb.leaseTTLRespSchema
u`; the header's at `EtcdPb.respHeaderSchema`), so that the gRPC handler can freeze the reply
(`leaseTTLRespMsgU_of_lit`). On the leader both are `nil` (the literal, `v3_server.go:651`). On a follower they are
what `proto.Unmarshal` into the fresh `LeaseInternalResponse` (`http.go:269-270`) appended
(protobuf-go v1.36.12 `internal/impl/decode.go:226-229`): for each record whose number the level does not declare,
or whose wire type the field's decoder refuses (`errUnknown`: `consumeInt64`, `consumeBytesSlice`,
`consumeMessageInfo`), it appends `AppendTag` (the minimal varint of the number and wire type) and then a copy of
the value bytes as `protowire.ConsumeFieldValue` accepted them (groups at most 10001 deep,
`encoding/protowire/wire.go:112-156`). The copy goes into the level's own slice, `nil` in a message that
`Reset` or `consumeMessageInfo` (`codec_field.go:183-186`) allocated. They are not claimed `nil`, because a
leader's reply may carry any unknown fields. Nothing else keeps them: `lresp` is local to `TimeToLiveHTTP`, and
the body buffer is copied, never aliased.
Forwarding uses the cluster’s plain peer URLs. Appending `/leases/internal` therefore
keeps the request outside `/members/promote/`. -/
abbrev EtcdServer.leaseTimeToLive.spec : Prop :=
  leasePeersOk →
  EtcdServer.leaseTimeToLive.specPeer (GF := GF) (hG := hG)

end spec

end EtcdGrove
end Perennial
