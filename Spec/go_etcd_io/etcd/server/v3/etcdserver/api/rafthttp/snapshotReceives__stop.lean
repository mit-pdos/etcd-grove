/-
`(*snapshotReceives).stop(lg)` (`transport.go`; etcd's fix of the in-process restart race, 2026-12-28). Lean-first.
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

/-- **`s.stop(lg)`** with a zap logger and the one right to stop: when it returns every receive has ended, and all that the tracker shared
out is back. (That the running receives end, by the read deadline and `receiveBody`'s failing reads, is a liveness fact not
claimed.) -/
abbrev rafthttp.snapshotReceives.stop.spec : Prop :=
  ∀ (s : Loc) (γv γf : GName) (Sh : Qp → IProp GF) (q0 : Qp) (lg : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp ∗
      snapRecvOk s γv γf Sh q0 ∗ zapLoggerOk lg ∗ recvStop γf }}
    (App (Val (s @!! go.GoType.PointerType rafthttp.snapshotReceives.ty @!! go!"stop")) (Val #lg))
  {{ RET #(); Sh q0 }}

end spec

end EtcdGrove
end Perennial
