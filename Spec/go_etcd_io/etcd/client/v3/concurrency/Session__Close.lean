/-
`concurrency.Session.Close()` (`client/v3/concurrency/session.go`). Lean-first (no Rocq counterpart); see
`InvSession.lean`.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.concurrency.InvSession

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace concurrency

open Iris Iris.BI go_etcd_io.etcd.client.v3.concurrency

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [EM : EtcdModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.concurrency.Assumptions]

/-- The only lease operation needed at close. The caller supplies the
authorization for this particular lease when it establishes the triple. -/
def sessionRevokeClient (cl : Loc) (id : w64) : IProp GF :=
  iprop(∃ l : GoInterfaceOk,
    structFieldRef go_etcd_io.etcd.client.v3.Client go!"Lease" cl ↦□ GoInterface.ok l ∗
    □ ∀ (ctx : GoInterfaceOk) (cs : context.ContextDesc (IProp GF)),
      {{ levelTok 0 ∗ context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx }}
        (App (App (Val #(methods l.ty go!"Revoke" l.v)) (Val #(GoInterface.ok ctx))) (Val #id))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 }})

instance sessionRevokeClient_persistent (cl : Loc) (id : w64) :
    Persistent (sessionRevokeClient (GF := GF) cl id) := by
  unfold sessionRevokeClient; infer_instance

/-- Close with an independently justified Revoke. No revision of the
response is observed by Close. -/
abbrev Session.Close.specRevoke : Prop :=
  ∀ (s : Loc) (γ : SessionNames) (client : Loc) (id : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.concurrency ∗ levelTok 0 ∗
      isSession s γ client id ∗ sessionRevokeClient client id }}
    (App (Val (s @!! go.GoType.PointerType Session.ty @!! go!"Close")) (Val #()))
  {{ (err : GoInterface), RET #err; levelTok 0 ∗ sessionDone s γ }}

/-- `s.Close()`: orphans the session, then revokes its lease (`Revoke`, under a timeout of the
session's TTL), with the caller's permit to revoke it (`etcdRevokeOk id`, #90, ledger 2026-12-08, decision 1: the
revocation deletes the keys attached to the lease, so the caller authorizes it): some error, and the session has
ended. -/
abbrev Session.Close.spec : Prop :=
  ∀ (s : Loc) (γ : SessionNames) (client : Loc) (id : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.concurrency ∗ levelTok 0 ∗ (isSession s γ client id) ∗
      □ etcdRevokeOk id }}
    (App (Val (s @!! go.GoType.PointerType Session.ty @!! go!"Close")) (Val #()))
  {{ (err : GoInterface), RET #err; levelTok 0 ∗ (sessionDone s γ) }}

end spec

end concurrency
end EtcdGrove
end Perennial
