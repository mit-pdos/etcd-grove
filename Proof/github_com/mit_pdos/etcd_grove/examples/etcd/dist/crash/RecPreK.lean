/-
**B4-R R4 task 4: the `.recover` bundle in crash mode** (2026-12-05, `notes/etcd-crash-b4r-r4.md`, START HERE). What the
crash-mode restart arm's recovery wand gives `recoverSnapshot.specAtM` (and through it `RecoverSnapshotBackend.spec`):
`rsbRecPreM` at the mode family `srvRecMode` ((M1), coordinator-E #50 7447471832), the rows' share of the backend path's
claim (`srvRowShare`, `srvRowShare_fracRest`), its update and continuation from the slot's rows (`srvRecLent`). Lean-first.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.CrashImageK
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RenStep
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.recoverSnapshot
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapBackendRestartAt

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace crashK

open Iris Iris.BI Iris.ProofMode Fs backend bkImage storage go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section recPre
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- Code's half of the backend path's claim and the rows' half make it whole (`RecoverSnapshotBackend.spec`'s
`fracRest c2 s2` at the keep slot's shares). -/
theorem srvRowShare_fracRest : fracRest srvRowShare (some srvRowShare) := by
  show srvRowShare + srvRowShare = 1
  unfold srvRowShare
  exact Qp.half_add_half 1

end recPre

end crashK
end EtcdGrove
end Perennial
