/-
The trust boundary: net/http's errors are not rafthttp's `errMemberRemoved` (rafthttp stage 7d,
2026-10-24, the user's choice; `netErrNotRemoved_spec`, `Snapshot.lean`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Snapshot
public import Proof.net.http.Preds

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open scoped http

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `netErrNotRemoved_spec` over the predicates `Q` (`http.HttpPreds`, etcd-grove#94 pinH H0). -/
def netErrNotRemoved_specP (Q : http.HttpPreds GF) : Prop :=
  ∀ (e : GoInterface) (xR : Loc),
    ⊢ {{ isPkgInit (PROP := IProp GF) pkg_id.errors ∗ http.netErrP Q e ∗
          globalAddr go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.errMemberRemoved ↦□
            interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #xR }}
        (App (App (Val (@! _root_.Perennial.errors.Is)) (Val #e))
          (Val #(interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #xR)))
      {{ RET #false; True }}

/-- **Trust boundary** (see `netErrNotRemoved_spec`): `errors.Is` of an error net/http made
against rafthttp's `errMemberRemoved` (the `*errorString` its initializer stores: etcd-grove#94 pinH H1v,
2026-12-16, premise strengthened, see `netErrNotRemoved_spec`) is `false`. The snapshot sender's `send` asks it of every
error its `post` returns; the server's error channel receives none (its predicate is `False`: a
static cluster's member is never removed).
(etcd-grove#94 pinH H0, 2026-12-16) Stated over the literal record of the sealed predicates (`http.httpPredsLit`), so that
the statement names each opaque it speaks of (pin gate G-6); the old statement is the theorem `rafthttp.netErrNotRemoved_ok`. -/
axiom rafthttp.netErrNotRemoved_okP [_root_.Perennial.errors.Assumptions] :
    netErrNotRemoved_specP (httpPredsLit : http.HttpPreds GF)

/-- `rafthttp.netErrNotRemoved_okP` at its old statement, `netErrNotRemoved_spec` (`rfl` of the predicates). -/
theorem rafthttp.netErrNotRemoved_ok [_root_.Perennial.errors.Assumptions] : netErrNotRemoved_spec (GF := GF) :=
  rafthttp.netErrNotRemoved_okP

end proof

end EtcdGrove
end Perennial
