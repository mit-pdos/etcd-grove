/-
`(*snapshotReceives).begin(w)` (`transport.go`; etcd's fix of the in-process restart race, 2026-12-28). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.SnapReceives

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode sync go_etcd_io.etcd.server.v3.etcdserver.api

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The function `begin` returned** for a receive holding the share `q` (one call): called with the share, it returns
the receive's ticket. -/
def recvEndOk (γv : GName) (Sh : Qp → IProp GF) (q : Qp) (f : GoFunc) : IProp GF :=
  iprop(∀ Φ : val → IProp GF, Sh q -∗ ▷ (recvTick γv -∗ Φ #()) -∗ WP (App (Val #f) (Val #())) {{ Φ }})

/-- **`s.begin(w)`** of a server's response writer `w`, with a ticket: `false` once stopped, the ticket back; or `true`,
the receive registered, with a share `Sh q` of what the tracker shares out, which the returned function takes back. -/
abbrev rafthttp.snapshotReceives.begin.spec : Prop :=
  ∀ (s : Loc) (γv γf : GName) (Sh : Qp → IProp GF) (q0 : Qp) (w : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp ∗
      snapRecvOk s γv γf Sh q0 ∗ http.readDeadlineOk w ∗ recvTick γv }}
    (App (Val (s @!! go.GoType.PointerType rafthttp.snapshotReceives.ty @!! go!"begin")) (Val #w))
  {{ (f : GoFunc) (ok : Bool), RET (PairV #f #ok);
      if ok then iprop(∃ q : Qp, Sh q ∗ recvEndOk γv Sh q f) else recvTick γv }}

end spec

end EtcdGrove
end Perennial
