/-
`txn.WarnOfFailedRequest` (`server/etcdserver/txn/util.go`), proved over the translated body since 2026-12-23 (as-warnof,
#102; until then the trust boundary). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.Base
public import Spec.go_uber_org.zap.Defs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.InvWarn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.InvRequest

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI 

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.txn.Assumptions]

/-- `WarnOfFailedRequest(lg, now, req, resp, err)` logs the failure: it returns. The logger, the
stringer with its decoded request and its unknown fields and nesting depth (audit B4b, 2026-10-18; F5, F7, #81
2026-12-05) and the
reply lent with
its `Size` triple (F1, #81 2026-12-05) as `WarnOfExpensiveRequest`'s: it calls `isNil(resp)` and, if
not nil, `proto.Size(resp)` the same way. -/
abbrev txn.WarnOfFailedRequest.spec : Prop :=
  ∀ (lg : Loc) (now : time.Time) (req resp err : GoInterface) (P : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.txn ∗ zapLoggerOk lg ∗
      (∃ (sp p : Loc), ⌜req = interface.mkOk (go.GoType.PointerType
          go_etcd_io.etcd.api.v3.etcdserverpb.InternalRaftStringer.ty) #sp ∧ p ≠ null⌝ ∗
        sp ↦ (go_etcd_io.etcd.api.v3.etcdserverpb.InternalRaftStringer.mk p) ∗
        ∃ rq : apply.IRRModel, apply.internalRaftRequestFullIs p rq ∗ apply.irrUfIs p rq) ∗
      P ∗
      (⌜resp = GoInterface.nil⌝ ∨ ∃ (T : go.GoType) (l : Loc),
        ⌜resp = interface.mkOk (go.GoType.PointerType T) #l⌝ ∗ (⌜l = null⌝ ∨ txn.sizeOk resp P)) }}
    (App (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.txn.WarnOfFailedRequest)) (Val #lg)) (Val #now))
      (Val #req)) (Val #resp)) (Val #err))
  {{ RET #(); P }}

end spec

end EtcdGrove
end Perennial
