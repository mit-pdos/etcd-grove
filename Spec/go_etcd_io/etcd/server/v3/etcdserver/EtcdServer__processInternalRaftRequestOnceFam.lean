/-
(etcd#21401, pr-nocrash follow-up 4) `s.processInternalRaftRequestOnce(ctx, r)`'s second spec, for a
round of `Authenticate`'s retry loop under the interceptor's request id `x` (`ctx`'s, not `0`):
the round's request proposed as one of the family's (`FamDefs.lean`), its result the family's.
-/
module

public import Proof.go_opentelemetry_io.otel.trace.Defs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvProposer
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReqOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.FamDefs
public import Proof.context.LibKeys
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplier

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

/-- **A round of a family** (auth on): the context's request id `x` (not `0`), the round's token
(`famTok ρ x o`: before the first round, or after a round of the first data `d0`), the request an
`Authenticate` of `name` with a password cleared and a simple token `pre` (`tokPrefixOk`). Success:
the next round's token (`some` the family's first data's), and the result of applying a request of
the family (`resultIsWOn`: an `Authenticate`'s answer, `authnArM`); failure: no result and an
error. -/
abbrev EtcdServer.processInternalRaftRequestOnce.specFam : Prop :=
  ∀ (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (ctx : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (tok : Option GoString) (p : Loc)
    (name pre : GoString) (x : w64) (o : Option (List w8 × GName × GoString)) (F : mvcc.Log),
  E.authOn = true → x ≠ W64 0 → auth.tokPrefixOk pre → famOk name x o →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerReqM true s E ρ ∗ srvLeadTimeReader s ∗ srvLoggerOk s ∗ srvLgReader s ∗ E.RD ∗
      context.reqIdIs ctx x ∗ famTok ρ x o ∗
      context.isContext ctx cd ∗ context.libCtxOk ctx ∗
      □ auth.ctxToken (GoInterface.ok ctx) tok ∗ trace.spanCtxOk ctx ∗
      irrNoHdrIs p (irrAuthenticate ⟨name, [], pre⟩) ∗
      (∃ h0 : Loc, structFieldRef etcdserverpb.InternalRaftRequest go!"Header" p ↦ h0) ∗
      srvApi.kvLogLb E.γs F }}
    (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"processInternalRaftRequestOnce"))
      (Val #(GoInterface.ok ctx))) (Val #p))
  {{ (res : Loc) (err : GoInterface), RET (PairV #res #err); srvLeadTimeReader s ∗ srvLgReader s ∗ E.RD ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ (d0 : List w8) (γf : GName) (pre0 : GoString),
          famTok ρ x (some (d0, γf, pre0)) ∗ ⌜famOk name x (some (d0, γf, pre0))⌝ ∗
          apply.resTrace res ∗
          ∃ (d : List w8) (rq : apply.IRRModel) (F' : mvcc.Log) (lb : mvcc.Log)
            (st : auth.AuthState) (lt : LeaseTable),
            ⌜famSib d0 d ∧ apply.irrDecode d = some rq⌝ ∗ resultIsWOn E ρ.rd rq F' res lb st lt) ∨
       (⌜res = null ∧ err ≠ GoInterface.nil⌝ ∗ applyErrIs err)) }}

end spec

end EtcdGrove
end Perennial
