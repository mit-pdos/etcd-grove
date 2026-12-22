/-
`longestConnected(tp, membs)` (`util.go:90-113`): the member of `membs` active for the longest time, the
graceful stop's choice of a transferee. Lean-first (no Rocq counterpart); #102 item 6 (2026-12-22).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Defs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Defs

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- `longestConnected(tp, membs)`, the transport a `rafthttp.isTransporter` read with `Rd` (its reader's
resource, given back): some id and some boolean (`false` if no member of `membs` is active). Its one
caller, `TryTransferLeadershipOnShutdown`, asks for a transfer to the id when the boolean is `true`, and
`MoveLeader` checks the id itself, so neither is described: the transport's contract says nothing of
the times `ActiveSince` returns. -/
abbrev longestConnected.spec : Prop :=
  ∀ (tp : GoInterface) (Rd : IProp GF) (membs : GoSlice) (ids : List w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ rafthttp.isTransporter tp Rd ∗
      Rd ∗ membs ↦* ids }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.longestConnected)) (Val #tp)) (Val #membs))
  {{ (id : w64) (ok : Bool), RET (PairV #id #ok); Rd ∗ membs ↦* ids }}

end spec

end EtcdGrove
end Perennial
