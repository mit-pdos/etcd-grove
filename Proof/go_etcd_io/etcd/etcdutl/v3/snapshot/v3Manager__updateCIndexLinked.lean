/- Reopen the restored image, force the WAL's new index and term, and
close the backend before handing back the path. -/
module

public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.v3Manager__outDbPath
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.IndexStoreLinked
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.TrimCloseLinked
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.NewDefaultBackendLinked
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Link
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotRestoreLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.restore
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Fs backend backend.SnapshotPipe
open go_etcd_io.etcd.etcdutl.v3.snapshot
open _root_.Perennial.go_etcd_io.etcd.server.v3.storage

set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 32768

def indexed (D : Data) (index term : w64) : Data :=
  apply.bkPut (apply.bkPut D schema.metaName schema.ciKeyBytes (u64Be index))
    schema.metaName schema.termKeyBytes (u64Be term)

theorem indexed_membership [GooseExts] (D : Data) (old removed : List GoString) (peers : List apply.MemberM)
    (h : W64 (peers.length : Int) ≠ W64 0) :
    indexed (Restore.membership D old removed peers) (W64 (peers.length : Int)) (W64 1) =
      Restore.rewritten D old removed peers := by
  simp only [Restore.rewritten, ite_eq_right h, indexed]

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.etcdutl.v3.snapshot.Assumptions]
variable [go.BasicIntoValInj] [ExtSemantics Fs.fsExt] [FsSemOk] [HasExt Fs.fsExt]

variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
variable [go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]

theorem v3Manager.updateCIndex.wp_proof
    (s lg : Loc) (sd : GoString) (D : Data) (size index term : w64)
    (hc : filepath.CleanAbs sd) (hsnap : sd.length < 2 ^ 60)
    (hsize : sint.Z size ≤ 0xFFFFFFFFFFFF) (hindex : index ≠ W64 0) (hterm : term ≠ W64 0) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.etcdutl.v3.snapshot ∗
     s.[v3Manager, go!"lg"] ↦ lg ∗ s.[v3Manager, go!"snapDir"] ↦ sd ∗
     s.[v3Manager, go!"initialMmapSize"] ↦ size ∗ zapLoggerOk lg ∗
     ⌜EtcdVerifyOff (GF := GF)⌝ ∗ threadTok ∗ fileHolds (child sd go!"db") D }}
    (App (App (Val (s @!! go.GoType.PointerType v3Manager.ty @!! go!"updateCIndex"))
      (Val #index)) (Val #term))
  {{ RET #GoInterface.nil;
     s.[v3Manager, go!"lg"] ↦ lg ∗ s.[v3Manager, go!"snapDir"] ↦ sd ∗
     s.[v3Manager, go!"initialMmapSize"] ↦ size ∗ threadTok ∗
     fileHolds (child sd go!"db") (indexed D index term) }} := by
  unfold indexed
  wp_start as ⟨Hlog, Hsnap, Hsize, #Hlg, %hoff, Htok, Hdb⟩
  wp_auto
  wp_apply wp_with_defer as %defer defer
  wp_apply v3Manager.outDbPath.wp_proof walfs.filepath.wp_Join s sd hc hsnap
    $$ [$Hpkg $Hsnap] as Hsnap
  ihave #Hbackend : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave #Hci : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex $$ []
  · iPkgInit
  wp_apply backend.WithMmapSize.wp_proof size $$ Hbackend as %opt #Hopt
  try wp_auto
  wp_apply wp_slice_literal (V := GoFunc) [opt]
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  wp_auto
  wp_apply (backend.NewDefaultBackend.wp_proof backend.wp_newBackend lg (child sd go!"db")
    _ (.own 1) opt size trimP D trimUnit trimUnit bFresh) $$ [Hsl Hdb Htok] as %result ⟨-, Hnew⟩
  · iframe Hsl Hopt Hdb Htok
    isplitr
    · iunfold zapLoggerOrNil; iright; iexact Hlg
    isplitr
    · ipureintro; exact ⟨BParams.WfAt_of trimP_wf rfl, rfl, hsize⟩
    isplitr
    · ipureintro; exact hoff
    iapply trim_fresh
  icases Hnew with (⟨%be, %γ, %heq, Hnew, -, -, Hbp, Htok⟩ | %hbad)
  rotate_left
  · exact absurd (show dbOpenOk from trivial) hbad.1
  subst result
  icases trim_open γ be D $$ Hnew with ⟨#HB, #HBS, #Hstop, Ho, Hwb, -, Hrb, -⟩
  wp_auto
  wp_apply backend.backend.wp_BatchTx γ trimP iprop(True) iprop(True) (fun _ => iprop(True)) be
    $$ [$Hbackend $HB] as %t #Ht
  try wp_auto
  wp_apply (wp_indexStore γ be t D index term hindex hterm)
    $$ [$Hci $HB $Ht $Ho $Hwb $Hrb] as ⟨Ho, Hrb⟩
  wp_apply (wp_trimClose γ be (child sd go!"db")
    (apply.bkPut (apply.bkPut D schema.metaName schema.ciKeyBytes (u64Be index))
      schema.metaName schema.termKeyBytes (u64Be term)) trimP (fun _ => rfl)) $$ [$Hbackend $HBS $Hstop $Ho $Hrb $Hbp] as Hclosed
  iapply HΦ
  iframe Hclosed Htok Hlog Hsnap Hsize

end Perennial.EtcdGrove.restore
