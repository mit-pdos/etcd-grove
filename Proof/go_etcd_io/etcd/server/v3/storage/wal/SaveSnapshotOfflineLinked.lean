/- Save the restore snapshot after publication. The bounded writer
ensures the seek stays strictly below SegmentSizeBytes even with a
non-nil pipeline. Keep the owned snapshot for the caller. -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreateExistingPublishLinked
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.WAL__SaveSnapshotPreNE

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Fs WalFs WalEnc

variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

theorem go_etcd_io.etcd.server.v3.storage.wal.WAL.SaveSnapshot.wp_proofOffline
    (Mr : WalMarshal) (R : Roots) (jr J : Ino) (r nm : GoString) (qp a : Qp) (x : Nat)
    (w lg : Loc) (mds : GoSlice) (md : List w8) (e lt f : Loc) (snapi enti : w64)
    (W S : List w8 → IProp GF) (lim : Nat) (out : List w8) (c : w32)
    (pc sp : Loc) (sm : SnapshotMetadataM) (al cs : Bool) (hcs : sm.Index' = W64 0 ∨ cs = true)
    (hfit : (out ++ snapFrame Mr c sm al).length ≤ lim) (hlim : lim < 64000000)
    (hfs : FsNoErrIno) (hsync : walPreSyncOk f W S) (hseek : walPreSeekOk f W lim) :
    ⊢ io.writerStreamPNE (wal.fileWi f) (fun ys => ys.length ≤ lim) W (fun _ _ => iprop(⌜¬ FsNoErrIno⌝)) -∗
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗
       publishedOffline w R jr J r nm qp a x ∗ walPreIn w lg (child r nm) mds md e lt f snapi enti ∗
       structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"drop" w ↦ (null : Loc) ∗
       ownEncoder e (wal.fileWi f) c [] ∗ W out ∗ walSnapOwnAtP Mr pc sp sm al cs }}
      (App (Val (w @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.WAL.ty @!!
        go!"SaveSnapshot")) (Val #sp))
    {{ RET #interface.nil;
       publishedOffline w R jr J r nm qp a x ∗ walSnapOwnAtP Mr pc sp sm al cs ∗
       ∃ (snapi' enti' : w64), walPreIn w lg (child r nm) mds md e lt f snapi' enti' ∗
         structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"drop" w ↦ (null : Loc) ∗
         ⌜(snapi' = snapi ∨ snapi' = sm.Index') ∧ (enti' = enti ∨ enti' = sm.Index')⌝ ∗
         ownEncoder e (wal.fileWi f) (hash.crc32.crc32c c (Mr.encSnap sm al)) [] ∗
         S (out ++ snapFrame Mr c sm al) }} := by
  iintro #Hw %Φ !> ⟨#Hpkg, Hpub, Hpre, Hdrop, Henc, Hout, Hsnap⟩ HΦ
  iunfold publishedOffline at Hpub
  icases Hpub with ⟨%q, %b, %hB, %fp, %γ, %df, %dfd, %s, %hpub, Hnm, Hlog, Hfp, Hrest⟩
  ihave #Hdeps := isPkgInit_unfold_deps pkg_id.go_etcd_io.etcd.server.v3.storage.wal $$ Hpkg
  isimp only [isPkgInitDeps] at Hdeps
  icases Hdeps with ⟨#Hbin, -, -, -, -, #Hsync, #Hproto, -, -, -, -, -, -, #Htime, -, -, #Hzp, -, -, -, -, -, -, -⟩
  ihave #Hwi : (wal.walInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  ihave #Hseg := wal.walInit_segSize $$ Hwi
  ihave #Hmet := wal.walInit_metrics $$ Hwi
  ihave #Henv : (encEnv : IProp GF) $$ []
  · iunfold encEnv; iframe #
  ihave #Hpbu : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.pbutil $$ []
  · iPkgInit
  have hSv := walSnapArgOk_ownedAt (GF := GF) Mr pc
    walfs.go_etcd_io.etcd.server.v3.storage.wal.walpb.wp_ValidateSnapshotForWriteOwnedAt
    walfs.go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.wp_GetIndexOwnedAt
    (walfs.go_etcd_io.etcd.pkg.v3.pbutil.wp_MustMarshalMessageWalSnapOwnedAt Mr)
  iapply go_etcd_io.etcd.server.v3.storage.wal.WAL.SaveSnapshot.wp_proofNoCut Mr
    walfs.go_etcd_io.etcd.server.v3.storage.wal.WAL.wp_syncPreL
    walfs.go_etcd_io.etcd.server.v3.storage.wal.encoder.wp_encodeGNE (walSnapOwnAtP Mr pc) hSv
    sync.Mutex.wp_Lock sync.Mutex.wp_Unlock walfs.go_etcd_io.etcd.server.v3.storage.wal.WAL.wp_tail
    fp w lg (child r nm) mds md e lt f snapi enti W (fun _ _ => iprop(⌜¬ FsNoErrIno⌝)) S
    lim out [] c sp sm al cs (Or.inr hlim) hcs (by simpa using hfit) (by omega) hsync hseek
    $$ Hw [$Hseg $Hfp $Hdrop $Henv $Hzp $Hpbu $Hpre $Henc $Hout $Hsnap]
  iintro !> %err ⟨Hsnap, %snapi', %enti', Hpre, Hfp, Hdrop, %hse, Hr⟩
  icases Hr with (⟨%herr, Henc, HS⟩ | ⟨-, %c', %pend', -, (⟨%o, %p, %hbad⟩ | ⟨%hbad, -⟩)⟩)
  all_goals try exact absurd hfs hbad
  subst err
  rw [List.append_nil]
  iapply HΦ
  isplitl [Hnm Hlog Hfp Hrest]
  · iunfold publishedOffline
    iexists q, b, hB, fp, γ, df, dfd, s
    iframe
    ipureintro; exact hpub
  iframe Hsnap
  iexists snapi', enti'
  iframe
  ipureintro; exact hse

end Perennial.EtcdGrove
