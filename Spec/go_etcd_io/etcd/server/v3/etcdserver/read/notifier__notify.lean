/-
`read.notifier.notify(err)` (util.go): store the error, close the channel. Lean-first (no Rocq counterpart); the request path's unit 4a, see
`Proof/go_etcd_io/etcd/server/v3/etcdserver/read/Inv.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.read.Inv

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.read

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.read.Assumptions]

/-- `nc.notify(err, readIndexID)` (etcd#21401: the read-index id, logged by the waiters), with the right to notify `nc`, an error the gRPC layer can take, and if it is
`nil` the loop's answer (`frozenOk`): `nc.err` becomes `err` for good and the close tells the
waiters `notified`. -/
abbrev read.notifier.notify.spec : Prop :=
  ∀ (nc : Loc) (γn : NeedNames) (γr : ReadNames) (err : GoInterface) (rid : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.read ∗
      notifierOwn nc γn γr ∗ applyErrIs err ∗ readErrIs err ∗ (⌜err = GoInterface.nil⌝ -∗ frozenOk γn γr) }}
    (App (App (Val (nc @!! go.GoType.PointerType notifier.ty @!! go!"notify")) (Val #err)) (Val #rid))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
