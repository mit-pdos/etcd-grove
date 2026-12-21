/-
**etcdserver's names-only functions and methods over `opaque` bodies** (etcd-grove#94 N3, 2026-12-15;
coordinator-E's batch plan 7742304004 and option (a) 7742572960). Each function the proofs call but goose
does not translate, whose axiom named the table entry (`X.wp_proof`), is goose `trusted`
(`Code/go_etcd_io/etcd/server/v3/etcdserver.toml`): its body is an `opaque X.impl`
(`TrustedCode/go_etcd_io/etcd/server/v3/etcdserver.lean`), the same in every semantics instance, to which
the package's `Assumptions` pin the entry (`FuncUnfold`, `MethodUnfold (ptr EtcdServer)`). `X.implSpec impl`
is `X.spec` with the body `impl` in place of the entry, the axiom `X.implOk` is `X.implSpec X.impl`, and
`X.wp_proof : X.spec` (the files `<X>.lean`) is a theorem from it. Witnesses: `ImplOkWitness.lean`
(`monitorClusterVersions`, `monitorStorageVersion`, `rangeStream`); the others need a shared model
(`notes/axiom-review/pinN3-etcdserver.md`).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__monitorClusterVersions
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__monitorStorageVersion
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__rangeStream
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__leaseTimeToLive

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3 go_etcd_io.raft.v3

section stmts
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- `EtcdServer.monitorClusterVersions.spec` of the body `impl` in place of the table entry (etcd-grove#94 N3). -/
abbrev EtcdServer.monitorClusterVersions.implSpec (impl : val) : Prop :=
  ∀ (on : Bool) (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      srvMonitorPermitM on s E ρ ∗ srvPlainPeerUrls s ∗ raftPool (srvLgReader s) ∗ levelTok 1 }}
    (App (App (Val impl) (Val #s)) (Val #()))
  {{ RET #(); levelTok 1 }}

/-- `EtcdServer.monitorStorageVersion.spec` of the body `impl` in place of the table entry (etcd-grove#94 N3). -/
abbrev EtcdServer.monitorStorageVersion.implSpec (impl : val) : Prop :=
  ∀ (on : Bool) (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γp : WTNames) (r : GName),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerReqM on s E ρ ∗ srvLoggerOk s ∗ srvSVRes s E ∗ srvWTPool E γp ∗
      dghostVar γp.reg DFrac.discard (some r) ∗ ownToks r 1 ∗ raftPool (srvLgReader s) ∗ levelTok 1 }}
    (App (App (Val impl) (Val #s)) (Val #()))
  {{ RET #(); ownToks r 1 ∗ levelTok 1 }}

/-- `EtcdServer.rangeStream.spec` of the body `impl` in place of the table entry (etcd-grove#94 N3). -/
abbrev EtcdServer.rangeStream.implSpec (impl : val) : Prop :=
  ∀ (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (ctx : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (t : Loc) (te : Bool) (r : Loc) (o : OpFull)
    (rs : GoInterface) (Ψ : Loc → IProp GF) (Ξ : Loc → GoInterface → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗
      mvcc.api.mvccReaders E.γ 1 ∗ srvLgReader s ∗ mvcc.txnCtx ctx cd ∗
      traceutil.ctxTraceIs ctx (some t) ∗ traceutil.ownTrace t te ∗
      rangeRequestOwn r o ∗ ⌜txn.validSortTarget o⌝ ∗
      rangeSendOk rs Ψ Ξ ∗ □ (∀ resp : Loc, rangeChunkIs o resp -∗ Ψ resp) }}
    (App (App (App (App (Val impl) (Val #s))
      (Val #(GoInterface.ok ctx))) (Val #r)) (Val #rs))
  {{ (err : GoInterface), RET #err; mvcc.api.mvccReaders E.γ 1 ∗ srvLgReader s ∗
      (∃ te' : Bool, traceutil.ownTrace t te') ∗ rangeRequestBack r ∗
      (⌜err = GoInterface.nil⌝ ∨ (⌜err ≠ GoInterface.nil⌝ ∗ applyErrIs err ∗ rangeReadErr err) ∨
        ∃ resp : Loc, Ξ resp err) }}

/-- `EtcdServer.leaseTimeToLive.spec` of the body `impl` in place of the table entry (etcd-grove#94 N3). -/
abbrev EtcdServer.leaseTimeToLive.implSpec (impl : val) : Prop :=
  leasePeersOk →
  ∀ (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (γl : GName)
    (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (r : Loc) (dq : DFrac)
    (v : etcdserverpb.LeaseTimeToLiveRequest) (m : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerReqM ρ.kv.au s E ρ ∗ srvPlainPeerUrls s ∗ isServerReadM ρ.kv.au s E γr ∗ srvLessorRd s γl ∗
      context.isContext ctx cd ∗ http.netCtxOk ctx ∗ v3rpc.ctxCauseOk ctx ∗ lease.lessorRdPool γl ∗ levelTok lease.lessorLvl ∗ ⌜threadBound GF ≤ 2 ^ 30 - 1⌝ ∗
      lease.lessorLb γl m ∗ r ↦{dq} v }}
    (App (App (App (Val impl) (Val #s))
      (Val #(GoInterface.ok ctx))) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok lease.lessorLvl ∗
      r ↦{dq} v ∗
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

/-- `EtcdServer.leaseTimeToLive.implSpec impl` without its leading pure premise `leasePeersOk` (R1, 2026-12-21): the
same triple, whose precondition's `isServerReqM` already carries what the premise stood for (`srvPeersOk`'s
`srvPeerUrlsOk ρ.raft.raft cl`: the cluster's members' peer URLs are the directory of a network every listed host of
which is set to `raftProto`, `isServerReqM_peerUrlsOk`). -/
abbrev EtcdServer.leaseTimeToLive.implSpecPeer (impl : val) : Prop :=
  ∀ (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (γl : GName)
    (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (r : Loc) (dq : DFrac)
    (v : etcdserverpb.LeaseTimeToLiveRequest) (m : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerReqM ρ.kv.au s E ρ ∗ srvPlainPeerUrls s ∗ isServerReadM ρ.kv.au s E γr ∗ srvLessorRd s γl ∗
      context.isContext ctx cd ∗ http.netCtxOk ctx ∗ v3rpc.ctxCauseOk ctx ∗ lease.lessorRdPool γl ∗ levelTok lease.lessorLvl ∗ ⌜threadBound GF ≤ 2 ^ 30 - 1⌝ ∗
      lease.lessorLb γl m ∗ r ↦{dq} v }}
    (App (App (App (Val impl) (Val #s))
      (Val #(GoInterface.ok ctx))) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok lease.lessorLvl ∗
      r ↦{dq} v ∗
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

/-- The old contract follows (`implSpec` is `leasePeersOk → implSpecPeer`): `implOk` becomes a theorem if
`implOk_peerProto` replaces it. -/
theorem EtcdServer.leaseTimeToLive.implSpec_of_peer (impl : val)
    (h : EtcdServer.leaseTimeToLive.implSpecPeer (GF := GF) (hG := hG) impl) :
    EtcdServer.leaseTimeToLive.implSpec (GF := GF) (hG := hG) impl :=
  fun _ => h

end stmts

section axioms
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

include sem in
/-- The trust boundary of `EtcdServer.monitorClusterVersions` (until etcd-grove#94 N3 the axiom `EtcdServer.monitorClusterVersions.wp_proof`, over the table entry);
see its spec's docstring (`Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__monitorClusterVersions.lean`). -/
axiom EtcdServer.monitorClusterVersions.implOk [_root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.Assumptions] [_root_.Perennial.context.Assumptions] : EtcdServer.monitorClusterVersions.implSpec (GF := GF) (hG := hG) EtcdServer.monitorClusterVersions.impl

include sem in
/-- The trust boundary of `EtcdServer.monitorStorageVersion` (until etcd-grove#94 N3 the axiom `EtcdServer.monitorStorageVersion.wp_proof`, over the table entry);
see its spec's docstring (`Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__monitorStorageVersion.lean`). -/
axiom EtcdServer.monitorStorageVersion.implOk [_root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.Assumptions] [_root_.Perennial.context.Assumptions] [_root_.Perennial.errors.Assumptions] [_root_.Perennial.os.Assumptions] : EtcdServer.monitorStorageVersion.implSpec (GF := GF) (hG := hG) EtcdServer.monitorStorageVersion.impl

include sem in
/-- The trust boundary of `EtcdServer.rangeStream` (until etcd-grove#94 N3 the axiom `EtcdServer.rangeStream.wp_proof`, over the table entry);
see its spec's docstring (`Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__rangeStream.lean`). -/
axiom EtcdServer.rangeStream.implOk [_root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.Assumptions] [_root_.Perennial.context.Assumptions] [_root_.Perennial.errors.Assumptions] [_root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.Assumptions] [_root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Assumptions] [_root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm.Assumptions] [_root_.Perennial.go_etcd_io.etcd.server.v3.lease.Assumptions] [_root_.Perennial.go_etcd_io.etcd.server.v3.storage.backend.Assumptions] [_root_.Perennial.os.Assumptions] : EtcdServer.rangeStream.implSpec (GF := GF) (hG := hG) EtcdServer.rangeStream.impl

/-- The trust boundary of `EtcdServer.leaseTimeToLive` (until etcd-grove#94 N3 the axiom `EtcdServer.leaseTimeToLive.wp_proof`, over the table entry);
see its spec's docstring (`Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__leaseTimeToLive.lean`). -/
axiom EtcdServer.leaseTimeToLive.implOk [_root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.Assumptions] : EtcdServer.leaseTimeToLive.implSpec (GF := GF) (hG := hG) EtcdServer.leaseTimeToLive.impl

/-- **`EtcdServer.leaseTimeToLive`, with the peers' protocol in place of the opaque `leasePeersOk`** (R1, 2026-12-21;
the trust boundary of `leaseTimeToLive`, as `implOk`, see its spec's docstring). The triple is `implOk`'s; the leading
pure premise `leasePeersOk` is dropped, because the precondition already carries the fact it stood for, as a resource
the program must have built: `isServerReqM`'s `srvPeersOk` holds `srvPeerUrlsOk ρ.raft.raft cl` for the server's
`cluster` field `cl` (`isServerReqM_peerUrlsOk`): `srvClusterDir cl γn.dir` (every member's peer URLs in the cluster's
lock invariant are the directory's entry for it) and `peerAddrsOk γn` (every host `h` of a directory URL
`"http://" ++ h` is `http.httpProtoAt h (raftProto (netRh γn))`: set to raft's peer protocol, dialed directly).
`raftProto` answers a `POST /leases/internal` with `200` only at a `leaseTTLBodyOk` body (`raftProto_ttlProtoOk`: the
encoding of a `LeaseInternalResponse` whose `LeaseTimeToLiveResponse` and its `Header` are set) and admits every other
status of the lease handler (`raftProto_leaseProtoOk`); these are exactly `leasehttp.TimeToLiveHTTP.spec`'s premises
on the host's protocol (`TimeToLiveHTTP.wp_proof`, proved over the body).

**Go** (fork `upamanyus/etcd` at the pin `a6650bcb13a`, `etc/goose.py` project `etcd`):
- the follower's forward, `server/etcdserver/v3_server.go:637-667`: not the leader (`:638`), `cctx :=
  context.WithTimeout(ctx, s.Cfg.ReqTimeout())` (`:642`); `for cctx.Err() == nil` (`:646`): `leader, err :=
  s.waitLeader(cctx)` (`:647`), `for _, url := range leader.PeerURLs` (`:651`), `TimeToLiveHTTP(cctx, ..., url +
  leasehttp.LeaseInternalPrefix, s.peerRt)` (`:652-653`); `err == nil` returns `resp.LeaseTimeToLiveResponse`
  (`:654-655`), `errors.Is(err, lease.ErrLeaseNotFound)` returns the error (`:657-658`), any other error tries the next
  URL, then the next round; after the loop `ErrTimeout` or `ErrCanceled` (`:663-666`).
- the leader's URLs come from the cluster's lock-protected map: `waitLeader`, `v3_server.go:788-806`
  (`s.cluster.Member(s.Leader())`, `ErrNoLeader` on no URL), and `RaftCluster.Member`,
  `server/etcdserver/api/membership/cluster.go:134-138` (`c.members[id].Clone()` under the lock): the URLs
  `srvClusterDir` ties to the directory (`waitLeader.spec`'s `srvLeaderUrls`, proved).
- `TimeToLiveHTTP`, `server/lease/leasehttp/http.go:211-265`: `cc.Do(req)`'s error returned (`:239-242`), `readResponse`
  (`:243-246`), `408` gives `ErrLeaseHTTPTimeout` (`:247-248`), `404` gives `lease.ErrLeaseNotFound` (`:250-251`), any
  other non-`200` an "unknown error" (`:253-254`); only a `200` reaches `proto.Unmarshal` (`:257-260`) and the
  dereference `lresp.LeaseTimeToLiveResponse.ID` (`:261`), which a body without that field makes a nil-pointer panic
  (`issues/etcd-leasehttp-timetolive-nil-response-panic.md`); its header's absence panics the gRPC handler's `fill`
  (`issues/etcd-leasehttp-timetolive-nil-header-panic.md`). `leaseTTLBodyOk` excludes both.
- what answers at a peer URL: the examples' members serve `s.RaftHandler()` (`server/etcdserver/server.go:664`:
  `s.r.transport.Handler()`), whose `http.ServeMux` has only `/raft`, `/raft/stream/`, `/raft/snapshot`,
  `/raft/probing` (`server/etcdserver/api/rafthttp/transport.go:158-168`, prefixes `rafthttp/http.go:59-62`), so
  `/leases/internal` is the mux's `404` (no `200` at all); etcd's own peer handler mounts the lease handler at
  `/leases` and `/leases/internal` (`server/etcdserver/api/etcdhttp/peer.go:69-70`, `newPeerHandler`, with `/` as
  `http.NotFound`, `:63`), whose `200` is the encoded answer with both fields set (`leaseHandler.ServeHTTP`, proved at
  `leaseProtoOk`); a one-member program (`etcdstart.StartServer`, `examples/lib/etcdstart/common.go:129-138`) serves
  nothing at its peer URL (a dial is refused). Each is a `raftProto` server or none.

**Polarity and truth.** Against `implOk` this claims more on the same programs: the same triple without the pure
premise. `implOk` is vacuous on a program whose environment falsifies `leasePeersOk` (a peer address answering
`/leases/internal` with an empty `200`: `examples/axiomcx/leasettl`, branch `axiom/lease-ttl-id`); this axiom is not,
and is true there because such a program cannot build its precondition: `peerAddrsOk γn` needs the host registered at
`raftProto` (`http.reserveAddr_at`, which consumes the address's `netAddrFree`, the only right to listen there), so the
only server at that host is an `http.Serve` whose handler is proved at `raftProto`, which no handler answering `200`
with a body that is not `leaseTTLBodyOk` at `POST /leases/internal` is (`raftProto_ttlProtoOk`). So the axiom is true
of every program that holds `isServerReqM` at `s` (every built server: `NewServer`'s arms make `srvPeerUrlsOk` with
`srvPeerUrlsOk_intro` from `bootOk`'s `#Hrcd` and the start's `peerAddrsOk`), resting on the net/http extension's
protocol registration as `RenewHTTP`'s and `PromoteMember`'s (proved) forwards already do. It is still a
trust boundary for what it does not derive: the round tripper `s.peerRt` (a `*http.Transport`, `transport.peerRtOk`;
not in the precondition, `srvPeerRt` being dropped from `Serve_dist`'s member, `srvLeaseRdN`), the leader path
(`leaseTimeToLiveAsPrimary`, `waitAppliedIndex`), and the `leaseTTLRow` clauses (the single-voter fresh member's,
unchanged from `implOk`). -/
axiom EtcdServer.leaseTimeToLive.implOk_peerProto [_root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.Assumptions] :
    EtcdServer.leaseTimeToLive.implSpecPeer (GF := GF) (hG := hG) EtcdServer.leaseTimeToLive.impl

end axioms

end EtcdGrove
end Perennial
