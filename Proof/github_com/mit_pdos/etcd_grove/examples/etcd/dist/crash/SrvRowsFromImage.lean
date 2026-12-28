/- Lean-first (no Rocq counterpart).

# The restart slot's rows at `RowPh.init`, from the keep-form image (B4-R, B4R-W8, 2026-12-06)

`srvRowsInit_ofImage`: member `id`'s crash image `srvCrashImageAtK` (with the slot's two credits) gives the rows lent to
the restart at their first phase over outer binders `B` (`srvKeepRestart_alloc`'s inputs): the WAL row from the image's
`walImgRow` (`srvWalRow_files`'s converse), the backend row settled (`srvBkRow_init`), the closed payload's counters
`srvKBC` (the image's removal counter, at most one past the index, and a fresh durable-index floor `B.γf` at `0`; d6 (C):
the floors `B.γq` fresh at the index, its lower bound, and `B.γpf` fresh at `0`), its
images `bkPayload` (the image's own `bkImg`), and fresh `token B.γt`, `srvLive B.γr`/`B.γr1`, `srvSnapPending B.γs`,
`srvHdlPending B.γhw` (in the WAL row's `.files` phase).
The backend row is formed at a mask holding the shared mode (`srvBkRow_init`), from the image's directory side of the
backend path (`nameDirF (backendPathOf dd) B.J db`, B4R-W9 route (3)); it also gives code's half of `db`'s claim
(`nameAtFQJ`). The image's other pieces come back beside the rows.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.CrashImageK
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RenStep
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.BackendKeep

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace crashK

open Iris Iris.BI Iris.ProofMode Fs backend bkImage go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section rowsInit
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- `onFs` of the shared mode is persistent. -/
instance onFs_osSharedInv_persistent (R : Roots) : Persistent (onFs (GF := GF) (osSharedInv R)) := by
  rcases hc : theFs GF with _ | c
  · rw [onFs_none hc]; infer_instance
  · rw [onFs_some hc]; infer_instance

/-- `confRowW` is persistent (its second case's `confAt` is). -/
instance confRowW_persistent (cl : Cluster) (i : w64) (D : backend.Data) (m : Membership) :
    Persistent (confRowW (GF := GF) cl i D m) := by
  unfold confRowW; infer_instance

/-- `bkImg` is persistent. -/
instance bkImg_persistent (γ : SrvRaft) (ρ : ReqNames) (i : w64) (A : List EntryModel) (D : backend.Data)
    (m : Membership) : Persistent (bkImg (GF := GF) γ ρ i A D m) := by
  unfold bkImg; infer_instance

/-- `bkImgAny` is persistent. -/
instance bkImgAny_persistent (γ : SrvRaft) (ρ : ReqNames) (D : backend.Data) :
    Persistent (bkImgAny (GF := GF) γ ρ D) := by
  unfold bkImgAny; infer_instance

end rowsInit

end crashK
end EtcdGrove
end Perennial

end
