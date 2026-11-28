/-
`requestid.FromContext(ctx)` (`requestid/requestid.go`; etcd#21401). Lean-first (no Rocq
counterpart); the vocabulary is `Proof/context/ReqKeys.lean` (`reqIdOf`).
-/
module

public import Proof.context.ReqKeys
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.requestid.PkgInit

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.requestid.Assumptions]

/-- **`FromContext(ctx)`**, at a context whose `Value(requestIDKey{})` answers values satisfying
`R`, each `nil` or a `uint64` (`reqIdRes`: else `val.(uint64)` panics): the id one of them holds
(`reqIdOf`: `0` for `nil`). -/
abbrev requestid.FromContext.spec : Prop :=
  ∀ (ctx : GoInterfaceOk) (R : GoInterface → Prop),
  (∀ v, R v → reqIdRes v) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.requestid ∗
      context.valueAt ctx requestIdKeyAny R }}
    (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.requestid.FromContext))
      (Val #(GoInterface.ok ctx)))
  {{ (x : w64), RET #x; ⌜∃ v, R v ∧ reqIdOf v x⌝ }}

end spec

end EtcdGrove
end Perennial
