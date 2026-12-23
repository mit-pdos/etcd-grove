/- v3_snapshot.go:328 calls updateCIndex with two getters on the hard
state returned by saveWALAndSnap. The receiver pointers are already
values at this composition boundary. -/
module

public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.RestoreSaveLinked
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.v3Manager__updateCIndexLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.restore
open Iris Iris.BI Iris.ProgramLogic Iris.ProofMode Fs backend backend.SnapshotPipe
open go_etcd_io.etcd.etcdutl.v3.snapshot
open _root_.Perennial.go_etcd_io.raft.v3

set_option synthInstance.maxSize 4096
set_option maxRecDepth 32768

/-- The call expression with translated argument order, preserving the
method dispatch on both the hard state and the manager. -/
def updateFromHardState [GooseExts] [GoGlobalContext] (s h : Loc) : Expr :=
  Let "$a0" (App (App (Val (GoInstruction (MethodResolve
    (go.GoType.PointerType raftpb.HardState.ty) go!"GetCommit"))) (Val #h)) (Val #()))
    (Let "$a1" (App (App (Val (GoInstruction (MethodResolve
      (go.GoType.PointerType raftpb.HardState.ty) go!"GetTerm"))) (Val #h)) (Val #()))
      (App (App (App (Val (GoInstruction (MethodResolve
        (go.GoType.PointerType v3Manager.ty) go!"updateCIndex"))) (Val #s)) (Var "$a0")) (Var "$a1")))

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.etcdutl.v3.snapshot.Assumptions]
variable [go.BasicIntoValInj] [ExtSemantics Fs.fsExt] [FsSemOk] [HasExt Fs.fsExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
variable [go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]

/-- Force the commit index and term read from the restored hard state
into the reopened database and return the thread token after Close. -/
theorem wp_updateFromHardState (s lg : Loc) (sd : GoString) (D : Data) (size : w64)
    (h : Loc) (id : w64) (hc : filepath.CleanAbs sd) (hsnap : sd.length < 2 ^ 60)
    (hsize : sint.Z size ≤ 0xFFFFFFFFFFFF) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.etcdutl.v3.snapshot ∗
     s.[v3Manager, go!"lg"] ↦ lg ∗ s.[v3Manager, go!"snapDir"] ↦ sd ∗
     s.[v3Manager, go!"initialMmapSize"] ↦ size ∗ zapLoggerOk lg ∗
     ⌜EtcdVerifyOff (GF := GF)⌝ ∗ threadTok ∗ fileHolds (child sd go!"db") D ∗
     hsROC h (firstHardState id) }}
    (updateFromHardState s h)
  {{ RET #GoInterface.nil;
     s.[v3Manager, go!"lg"] ↦ lg ∗ s.[v3Manager, go!"snapDir"] ↦ sd ∗
     s.[v3Manager, go!"initialMmapSize"] ↦ size ∗ threadTok ∗
     fileHolds (child sd go!"db") (indexed D (W64 1) (W64 1)) }} := by
  iintro %Φ ⟨#Hpkg, Hlog, Hsnap, Hsize, #Hlg, %hoff, Htok, Hdb, #Hhs⟩ HΦ
  ihave #Hpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
  · iPkgInit
  ihave #Hro := hsROC_hsRO h (firstHardState id) $$ Hhs
  unfold updateFromHardState
  try wp_auto
  wp_apply RaftLink.hardGetCommit.1 h (firstHardState id) $$ [$Hpb $Hro]
  try wp_auto
  wp_apply RaftLink.hardGetTerm.1 h (firstHardState id) $$ [$Hpb $Hro]
  try wp_auto
  wp_apply (v3Manager.updateCIndex.wp_proof s lg sd D size (W64 1) (W64 1) hc hsnap hsize
    (by decide) (by decide)) $$ [Hlog Hsnap Hsize Htok Hdb] as Hresult
  · iframe; iframe #
    ipureintro; exact hoff
  iapply HΦ
  iexact Hresult

/-- The single new voter accounts for exactly one committed entry. After
the membership rewrite the two getters complete the restored image. -/
theorem wp_indexMembership (s lg : Loc) (sd : GoString) (D : Data) (size : w64)
    (old removed : List GoString) (mm : apply.MemberM) (h : Loc)
    (hc : filepath.CleanAbs sd) (hsnap : sd.length < 2 ^ 60)
    (hsize : sint.Z size ≤ 0xFFFFFFFFFFFF) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.etcdutl.v3.snapshot ∗
     s.[v3Manager, go!"lg"] ↦ lg ∗ s.[v3Manager, go!"snapDir"] ↦ sd ∗
     s.[v3Manager, go!"initialMmapSize"] ↦ size ∗ zapLoggerOk lg ∗
     ⌜EtcdVerifyOff (GF := GF)⌝ ∗ threadTok ∗
     fileHolds (child sd go!"db") (Restore.membership D old removed [mm]) ∗
     hsROC h (firstHardState mm.id) }}
    (updateFromHardState s h)
  {{ RET #GoInterface.nil;
     s.[v3Manager, go!"lg"] ↦ lg ∗ s.[v3Manager, go!"snapDir"] ↦ sd ∗
     s.[v3Manager, go!"initialMmapSize"] ↦ size ∗ threadTok ∗
     fileHolds (child sd go!"db") (Restore.rewritten D old removed [mm]) }} := by
  rw [← indexed_membership D old removed [mm] (by simp)]
  exact wp_updateFromHardState s lg sd (Restore.membership D old removed [mm]) size
    h mm.id hc hsnap hsize

end Perennial.EtcdGrove.restore
