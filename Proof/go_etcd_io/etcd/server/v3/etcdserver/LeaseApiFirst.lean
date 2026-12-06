/- Lean-first (no Rocq counterpart).

**A first start's lease slot is the general one at the empty recovery**: `lease.srvInv on s E m` is
`lease.srvInvAt on s E m (∅, ∅, ∅)` (`lease.srvInv_srvInvAt`), the law `NewServer`'s one triple
(`NewServerOneProof`, `srvLeaseRun_fresh`) uses to state a first start's lease rows as a restart's at no
recovered lease. In a module of its own, beside `LeaseApi` (whose public part has some 1660 importers),
so that adding it rebuilds only its users; it opens the sealed `lease.srvInv` (`etc/import-all.txt`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseApi
import all Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseApi

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section slots
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **A first start's lease slot is `lease.srvInvAt` at the empty snapshot.** -/
theorem lease.srvInv_srvInvAt (on : Bool) (s : Loc) (E : apply.AEnv GF) (m : lease.Mode) :
    lease.srvInv on s E m ⊢ lease.srvInvAt on s E m (∅, ∅, ∅) := by
  unfold lease.srvInv; exact .rfl

end slots

end EtcdGrove
end Perennial
