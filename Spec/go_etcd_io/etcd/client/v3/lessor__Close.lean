/-
`(*clientv3.lessor).Close()` (`client/v3/lease.go`; #102 item 12, 2026-12-22). Lean-first (no Rocq
counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvLessor

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 go_etcd_io.etcd.cache.v3 client

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **`l.Close()`** of a `*lessor` `NewLeaseFromLeaseClient` made (`lessorCloseAt`, persistent: it may be
called any number of times, and beside the lessor's other calls): it cancels the lessor's context, closes
`donec` if no `KeepAlive` started the loops (else the receive loop closes it), waits for it, and returns
`nil`. -/
abbrev lessor.Close.spec : Prop :=
  ∀ (l : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ lessorCloseAt l }}
    (App (Val (l @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.lessor.ty @!! go!"Close")) (Val #()))
  {{ RET #GoInterface.nil; True }}

end spec

end EtcdGrove
end Perennial
