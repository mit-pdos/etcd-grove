/-
`requestid.NewContext(ctx, requestID)` (`requestid/requestid.go`; etcd#21401, pr-nocrash follow-up 3):
`context.WithValue(ctx, requestIDKey{}, requestID)`. Lean-first (no Rocq counterpart); the vocabulary
is `Proof/context/ReqIdChild.lean`.
-/
module

public import Proof.context.ReqIdChild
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

/-- **`NewContext(ctx, x)`**: the child of `ctx` with the request id `x` (`context.reqIdChild`). -/
abbrev requestid.NewContext.spec : Prop :=
  ∀ (ctx : GoInterfaceOk) (x : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.requestid }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.requestid.NewContext))
      (Val #(GoInterface.ok ctx))) (Val #x))
  {{ (c : GoInterface), RET #c;
      ∃ (c' : GoInterfaceOk) (vs : GMap GoInterface GoInterface), ⌜c = GoInterface.ok c'⌝ ∗
        context.reqIdChild ctx c' x vs }}

end spec

end EtcdGrove
end Perennial
