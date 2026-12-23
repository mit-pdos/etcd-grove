/- Direct client rules for etcdutl's final snapshot and deferred WAL
close. Both start from the durable file left by the previous sync. -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.OfflineSyncLinked
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.SaveSnapshotOfflineLinked
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CloseOfflineLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Fs WalFs WalEnc

variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- The synced file holds the exact encoder stream, then zeros through
the end of the preallocated segment. -/
def WalFs.durableOffline (i : Ino) (out : List w8) : IProp GF :=
  iprop(∃ (m : OsMeta) (ys : List ByteG),
    ⌜m.size = 64000000 ∧ m.maps = ∅ ∧ m.cut = none ∧ m.lo ≤ m.size ∧ ys.length = 64000000 ∧
      out.length ≤ 64000000 ∧
      ys.map Prod.fst = out ++ List.replicate (64000000 - out.length) (0 : w8) ∧ ZeroPg m⌝ ∗
    osMeta i (DFrac.own 1) m.synced ∗ osBytes i 0 (DFrac.own 1) (ys.map (fun y => durB y.1)))

theorem wal.wp_SaveSnapshotOffline
    (Mr : WalMarshal) (R : Roots) (jr J : Ino) (r nm : GoString) (qp a : Qp) (x : Nat)
    (w lg : Loc) (mds : GoSlice) (md : List w8) (e lt f : Loc) (snapi enti : w64)
    (fd : w64) (name : GoString) (d : OsFd) (out : List w8) (c : w32)
    (pc sp : Loc) (sm : SnapshotMetadataM) (al cs : Bool) (hcs : sm.Index' = W64 0 ∨ cs = true)
    (hfit : (out ++ snapFrame Mr c sm al).length < 64000000)
    (hfd : 0 ≤ fd.toInt) (hwr : d.writable = true) (hfs : FsNoErrIno) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ osInv ∗
       publishedOffline w R jr J r nm qp a x ∗ walPreIn w lg (child r nm) mds md e lt f snapi enti ∗
       structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"drop" w ↦ (null : Loc) ∗
       ownEncoder e (wal.fileWi f) c [] ∗
       os.offlineFileS f fd name (DFrac.own 1) (DFrac.own 1) d 64000000 out ∗
       walSnapOwnAtP Mr pc sp sm al cs }}
      (App (Val (w @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.WAL.ty @!!
        go!"SaveSnapshot")) (Val #sp))
    {{ RET #interface.nil;
       publishedOffline w R jr J r nm qp a x ∗ walSnapOwnAtP Mr pc sp sm al cs ∗
       ∃ (snapi' enti' : w64), walPreIn w lg (child r nm) mds md e lt f snapi' enti' ∗
         structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"drop" w ↦ (null : Loc) ∗
         ⌜(snapi' = snapi ∨ snapi' = sm.Index') ∧ (enti' = enti ∨ enti' = sm.Index')⌝ ∗
         ownEncoder e (wal.fileWi f) (hash.crc32.crc32c c (Mr.encSnap sm al)) [] ∗
         os.offlineFileS f fd name (DFrac.own 1) (DFrac.own 1) d 64000000 (out ++ snapFrame Mr c sm al) }} := by
  iintro %Φ ⟨#Hpkg, #Hos, Hpub, Hpre, Hdrop, Henc, HS, Hsnap⟩ HΦ
  ihave Hout := os.offlineFileW_resume _ _ _ _ _ _ _ _ $$ HS
  ihave #Hwriter := os.File.writerStreamOffline f fd name (DFrac.own 1) (DFrac.own 1) d
    64000000 63999999 hfd hwr (by decide) (by decide) $$ Hos
  iapply go_etcd_io.etcd.server.v3.storage.wal.WAL.SaveSnapshot.wp_proofOffline Mr R jr J r nm qp a x
    w lg mds md e lt f snapi enti _ _ 63999999 out c pc sp sm al cs hcs (by omega) (by decide) hfs
    (os.offlineFileW_preSyncOk f fd name (DFrac.own 1) (DFrac.own 1) d 64000000)
    (os.offlineFileW_preSeekOk f fd name _ _ d _ _ (by decide))
    $$ Hwriter [$Hpkg $Hpub $Hpre $Hdrop $Henc $Hout $Hsnap] HΦ

theorem wal.wp_CloseOffline
    (R : Roots) (jr J : Ino) (r nm : GoString) (qp a : Qp) (x : Nat)
    (w lg : Loc) (mds : GoSlice) (md : List w8) (e lt f : Loc) (snapi enti : w64)
    (fd : w64) (name : GoString) (d : OsFd) (out : List w8) (c : w32)
    (hfd : 0 ≤ fd.toInt) (hwr : d.writable = true) (hfs : FsNoErr) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ osInv ∗
       publishedOffline w R jr J r nm qp a x ∗ walPreIn w lg (child r nm) mds md e lt f snapi enti ∗
       ownEncoder e (wal.fileWi f) c [] ∗
       os.offlineFileS f fd name (DFrac.own 1) (DFrac.own 1) d 64000000 out ∗ fdLocksW fd d }}
      (App (Val (w @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.WAL.ty @!!
        go!"Close")) (Val #()))
    {{ RET #interface.nil; closedOffline R jr J r nm qp a x ∗ durableOffline d.ino out }} := by
  have hclose : os.offlineFileS (GF := GF) f fd name (DFrac.own 1) (DFrac.own 1) d 64000000 out ⊢
      os.ownFile f fd name (DFrac.own 1) ∗ osFd fd (DFrac.own 1) d ∗ durableOffline d.ino out := by
    unfold os.offlineFileS durableOffline
    iintro ⟨%m, %ys, %hok, Hf, Hfd, -, Hm, Hb, -⟩
    iframe Hf Hfd
    iexists m, ys
    iframe; ipureintro; exact hok
  iintro %Φ ⟨#Hpkg, #Hos, Hpub, Hpre, Henc, HS, Hlks⟩ HΦ
  ihave Hout := os.offlineFileW_resume _ _ _ _ _ _ _ _ $$ HS
  iunfold os.offlineFileW at Hout
  icases Hout with ⟨%m, %ys, %hok, Hfile⟩
  ihave #Hwriter := os.File.writerStreamOffline f fd name (DFrac.own 1) (DFrac.own 1) d
    64000000 64000000 hfd hwr (by decide) (by decide) $$ Hos
  iapply go_etcd_io.etcd.server.v3.storage.wal.WAL.Close.wp_proofOffline R jr J r nm qp a x
    w lg mds md e lt f snapi enti fd name d out c _ _ _ 64000000 hok.2.2.2.2.2.1 hfs
    (os.offlineFileW_preSyncOk f fd name (DFrac.own 1) (DFrac.own 1) d 64000000) hclose
    $$ Hwriter [$Hpkg $Hpub $Hpre $Henc Hfile $Hlks $Hos] HΦ
  iunfold os.offlineFileW
  iexists m, ys
  iframe; ipureintro; exact hok

end Perennial.EtcdGrove
