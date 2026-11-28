/-
`logRaftCommunication(lg, localID, m, remote, direction)` (`transport.go`; etcd#21401, pr-nocrash
follow-up). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.ReaderRun

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.api

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`logRaftCommunication(lg, localID, m, remote, direction)`** with a zap logger (`zapLoggerOk`:
`NewNop`'s, whose core is not enabled at `DebugLevel`): returns at once, reading nothing of `m`. (A
nil `lg` panics in `lg.Core()`: rafthttp's other uses of its logger allow nil, the PR's call does
not; the server's transports always have one, `notes/pr-nocrash/etcd-21401.md`.) -/
abbrev rafthttp.logRaftCommunication.spec : Prop :=
  ∀ (lg : Loc) (lid : w64) (m : Loc) (rid : w64) (dir : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp ∗
      zapLoggerOk lg }}
    (App (App (App (App (App (Val (@! rafthttp.logRaftCommunication)) (Val #lg)) (Val #lid))
      (Val #m)) (Val #rid)) (Val #dir))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
