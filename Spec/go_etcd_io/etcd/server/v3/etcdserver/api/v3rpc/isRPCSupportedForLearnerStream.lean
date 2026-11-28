/-
`v3rpc.isRPCSupportedForLearnerStream` (`v3rpc/interceptor.go`; pr-nocrash etcd#22675). Lean-first (no Rocq counterpart);
the vocabulary is `Proof/go_etcd_io/etcd/server/v3/etcdserver/api/v3rpc/InvQuota.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvQuota

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.api go_etcd_io.etcd.server.v3.etcdserver
  go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **`isRPCSupportedForLearnerStream(m)`** (`interceptor.go`; pr-nocrash etcd#22675): some boolean
(whether a learner may run the stream method `m`: the snapshot or the health watch). -/
abbrev v3rpc.isRPCSupportedForLearnerStream.spec : Prop :=
  ∀ (m : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc }}
    (App (Val (@! v3rpc.isRPCSupportedForLearnerStream)) (Val #m))
  {{ (b : Bool), RET #b; True }}

end spec

end EtcdGrove
end Perennial
