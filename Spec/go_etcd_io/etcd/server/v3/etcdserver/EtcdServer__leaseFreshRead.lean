/-
`s.leaseFreshRead()`: `time.Now()`, then a linearizable read (`s.read.LinearizableReadNotify`) at a
`context.WithTimeout(s.ctx, ReqTimeout)` child of the server's context.
(lease timing S5 stage B, #90, 2026-12-06; the fork's `lease_primary.go` at etcd `102a12b5d8`; the
first slice, safety: ledger 2026-12-06 "the fix's lease-primary functions"; since `lease-fix4` (etcd
`5735cd0eb`, ledger 2026-12-07) at the server's context, no longer the caller's). Lean-first; vocabulary
`InvLeasePrimary.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeasePrimaryCtx
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRead

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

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

/-- **`s.leaseFreshRead()`**, any goroutine, at the reader's view of the server (`isServerReadM`), the
configuration's tick fields (`ReqTimeout`) and a reader slot of the read loop's lock: a time and an
error, the slot given back; a non-nil error one the gRPC layer can take (the next slice: the time a
reading taken before the read's index). The read runs at a child of the server's context `s.ctx`
(`srvLeadCheckOk`'s, a context). -/
abbrev EtcdServer.leaseFreshRead.spec : Prop :=
  ∀ (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (et tm : w64) (au : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ isServerReadM au s E γr ∗ srvCfgFieldAddr s go!"ElectionTicks" ↦□ et ∗ srvCfgFieldAddr s go!"TickMs" ↦□ tm ∗ srvReadReader s γr }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"leaseFreshRead")) (Val #()))
  {{ (t : _root_.Perennial.time.Time) (err : GoInterface), RET (PairV #t #err);
      srvReadReader s γr ∗ (⌜err = GoInterface.nil⌝ ∨ applyErrIs err) }}

end spec

end EtcdGrove
end Perennial
