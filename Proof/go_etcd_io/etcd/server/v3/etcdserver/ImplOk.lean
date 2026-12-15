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

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.NewRaftLoggerZap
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

/-- `NewRaftLoggerZap.spec` of the body `impl` in place of the table entry (etcd-grove#94 N3). -/
abbrev NewRaftLoggerZap.implSpec (impl : val) : Prop :=
  ∀ (lg : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerN lg }}
    (App (Val impl) (Val #lg))
  {{ (l : GoInterface), RET #l; ∃ lok : GoInterfaceOk, ⌜l = interface.ok lok⌝ ∗ isLogger lok }}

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

end stmts

section axioms
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- The trust boundary of `NewRaftLoggerZap` (until etcd-grove#94 N3 the axiom `NewRaftLoggerZap.wp_proof`, over the table entry);
see its spec's docstring (`Spec/go_etcd_io/etcd/server/v3/etcdserver/NewRaftLoggerZap.lean`). -/
axiom NewRaftLoggerZap.implOk [_root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.Assumptions] : NewRaftLoggerZap.implSpec (GF := GF) (hG := hG) NewRaftLoggerZap.impl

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

end axioms

end EtcdGrove
end Perennial
