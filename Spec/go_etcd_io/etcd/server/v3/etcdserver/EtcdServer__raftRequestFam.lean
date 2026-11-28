/-
(etcd#21401, pr-nocrash follow-up 4) `s.raftRequest(ctx, r)`'s second spec, for a round of
`Authenticate`'s retry loop under the interceptor's request id `x` (`FamDefs.lean`): its answer an
`*AuthenticateResponse` whose token was issued to the user, and the next round's token.
-/
module

public import Proof.go_opentelemetry_io.otel.trace.Defs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvProposer
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReqOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.FamDefs
public import Proof.context.ReqKeys
public import Proof.context.LibKeys

@[expose] public section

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

/-- **A round of a family** (auth on at `γa`; `processInternalRaftRequestOnce.specFam`'s): success,
the next round's token and an `*AuthenticateResponse` whose token was issued to `name`; failure, no
response and an error the gRPC layer can take. -/
abbrev EtcdServer.raftRequest.specFam : Prop :=
  ∀ (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γa : auth.AuthNames) (ctx : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (p : Loc)
    (name pre : GoString) (x : w64) (o : Option (List w8 × GName × GoString)) (F : mvcc.Log),
  E.authMode = .on γa → x ≠ W64 0 → auth.tokPrefixOk pre → famOk name x o →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerReqM true s E ρ ∗ srvLeadTimeReader s ∗ srvLoggerOk s ∗ srvLgReader s ∗ E.RD ∗
      context.reqIdIs ctx x ∗ famTok ρ x o ∗
      context.isContext ctx cd ∗ context.libCtxOk ctx ∗ trace.spanCtxOk ctx ∗ context.startTimeOk ctx ∗
      irrNoHdrIs p (irrAuthenticate ⟨name, [], pre⟩) ∗
      (∃ h0 : Loc, structFieldRef etcdserverpb.InternalRaftRequest go!"Header" p ↦ h0) ∗
      srvApi.kvLogLb E.γs F }}
    (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"raftRequest"))
      (Val #(GoInterface.ok ctx))) (Val #p))
  {{ (resp err : GoInterface), RET (PairV #resp #err); srvLeadTimeReader s ∗ srvLgReader s ∗ E.RD ∗
      applyErrIs err ∗
      ((⌜err = GoInterface.nil⌝ ∗
          (∃ (d0 : List w8) (γf : GName) (pre0 : GoString),
            famTok ρ x (some (d0, γf, pre0)) ∗ ⌜famOk name x (some (d0, γf, pre0))⌝) ∗
          ∃ (rp : Loc) (v : etcdserverpb.AuthenticateResponse),
            ⌜resp = interface.mkOk (go.GoType.PointerType etcdserverpb.AuthenticateResponse.ty) #rp⌝ ∗
            rp ↦ v ∗ ⌜v.unknownFields' = slice.nil⌝ ∗ auth.tokIssued γa v.Token' name) ∨
       ⌜resp = GoInterface.nil ∧ err ≠ GoInterface.nil⌝) }}

end spec

end EtcdGrove
end Perennial
