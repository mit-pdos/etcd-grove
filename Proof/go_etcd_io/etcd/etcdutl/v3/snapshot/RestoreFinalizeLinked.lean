/- The final WAL snapshot in a one-voter restore, and the deferred
Close. Account for the wire size of the voter ID before using the
single-segment rules. -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.FinalizeOfflineLinked
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.RestoreSaveLinked
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.RaftModel.Marshal
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.StreamBound

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Fs WalFs WalEnc

variable [GooseExts]

def restore.finalSnapshot (id : w64) : SnapshotMetadataM :=
  ⟨⟨[id], [], [], [], false⟩, W64 1, W64 1⟩

/-- Two single-byte scalar fields with their tags, and a length-delimited
ConfState containing a single tagged voter ID of at most ten bytes. -/
theorem restore.finalSnapshot_size (id : w64) :
    (walRaftMr.encSnap (restore.finalSnapshot id) false).length ≤ 17 := by
  have hne : (restore.finalSnapshot id).ConfState' ≠ walCsZero := by
    simp [restore.finalSnapshot, walCsZero]
  have hv : (varintEnc (uint.nat id)).length ≤ 10 :=
    wal_varintSize_le_of_lt 9 _ (Nat.lt_of_lt_of_le id.isLt (by decide))
  have hcs : (csEnc (walCsCanon (restore.finalSnapshot id).ConfState' false)).length ≤ 11 := by
    simp [csEnc, walCsCanon, restore.finalSnapshot, walAlC, repVarintField, optVarintField,
      Wire.varintEnc_lt128 (show 8 < 128 by decide)]
    omega
  have ht : (varintEnc 26).length = 1 := by rw [Wire.varintEnc_lt128 (by decide)]; rfl
  have hc := Wire.varintEnc_lt128 (show (csEnc (walCsCanon (restore.finalSnapshot id).ConfState' false)).length < 128 by omega)
  have hi : (optVarintField 1 (some (uint.nat (W64 1)))).length = 2 := by simp [optVarintField, varintEnc, uint.nat]
  have hm : (optVarintField 2 (some (uint.nat (W64 1)))).length = 2 := by simp [optVarintField, varintEnc, uint.nat]
  simp only [walRaftMr, walSnapCanon, ite_eq_right hne, snapEnc, Option.map_some, optBytesField,
    List.length_append, hc, List.length_cons, List.length_nil]
  change (optVarintField 1 (some (uint.nat (W64 1)))).length +
    (optVarintField 2 (some (uint.nat (W64 1)))).length +
    ((varintEnc 26).length + (0 + 1) + (csEnc (walCsCanon (restore.finalSnapshot id).ConfState' false)).length)
    + 0 ≤ 17
  omega

theorem restore.finalSnapshot_room (id : w64) (out : List w8) (c : w32)
    (hlen : out.length ≤ 2 ^ 21) :
    (out ++ snapFrame walRaftMr c (restore.finalSnapshot id) false).length < 64000000 := by
  have hv := restore.finalSnapshot_size id
  have hf := frame_walRecEnc_tight snapshotType
    (hash.crc32.crc32c c (walRaftMr.encSnap (restore.finalSnapshot id) false))
    (walRaftMr.encSnap (restore.finalSnapshot id) false) (by decide) (by omega)
  rw [List.length_append, snapFrame]
  omega

namespace restore

def finalBytes (id cid : w64) (ctx : List w8) : List w8 :=
  firstBytes id cid ctx ++ snapFrame walRaftMr (firstCrc id cid ctx) (finalSnapshot id) false

def finalCrc (id cid : w64) (ctx : List w8) : w32 :=
  hash.crc32.crc32c (firstCrc id cid ctx) (walRaftMr.encSnap (finalSnapshot id) false)

variable [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- All resources needed by the deferred Close. -/
def finalSegment (w lg : Loc) (r nm : GoString) (mp : GoSlice) (id cid : w64)
    (ctx : List w8) : IProp GF :=
  iprop(∃ (e lt f : Loc) (fd : w64) (i : Ino) (lo lk : Option Bool) (snapi enti : w64),
    walPreIn w lg (child r nm) mp (walMetaEnc id cid) e lt f snapi enti ∗
    ownEncoder e (wal.fileWi f) (finalCrc id cid ctx) [] ∗
    os.offlineFileS f fd (child (child r (tmpName nm)) (walFileName 0 0)) (DFrac.own 1) (DFrac.own 1)
      (⟨i, false, true, lo, lk⟩ : OsFd) 64000000 (finalBytes id cid ctx) ∗
    fdLocksW fd (⟨i, false, true, lo, lk⟩ : OsFd) ∗ ⌜0 ≤ fd.toInt⌝)

theorem wp_saveSnapshot (R : Roots) (jr J : Ino) (r nm : GoString) (qp a : Qp) (x : Nat)
    (w lg : Loc) (mp : GoSlice) (id cid : w64) (ctx : List w8) (pc sp : Loc) (hfs : FsNoErr) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ osInv ∗
       publishedOffline w R jr J r nm qp a x ∗ savedSegment w lg r nm mp id cid ctx ∗
       walSnapOwnAtP walRaftMr pc sp (finalSnapshot id) false true }}
      (App (Val (w @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.WAL.ty @!!
        go!"SaveSnapshot")) (Val #sp))
    {{ RET #interface.nil; publishedOffline w R jr J r nm qp a x ∗
       walSnapOwnAtP walRaftMr pc sp (finalSnapshot id) false true ∗
       finalSegment w lg r nm mp id cid ctx }} := by
  iintro %Φ ⟨#Hpkg, #Hos, Hpub, Hsaved, Hsnap⟩ HΦ
  iunfold savedSegment at Hsaved
  icases Hsaved with ⟨%e, %lt, %f, %hp, %fd, %i, %lo, %lk,
    Hpre, -, Hdrop, Henc, HS, Hlks, %hfile⟩
  wp_apply (wal.wp_SaveSnapshotOffline walRaftMr R jr J r nm qp a x w lg mp (walMetaEnc id cid)
    e lt f (W64 0) (W64 1) fd (child (child r (tmpName nm)) (walFileName 0 0))
    (⟨i, false, true, lo, lk⟩ : OsFd) (firstBytes id cid ctx) (firstCrc id cid ctx)
    pc sp (finalSnapshot id) false true (Or.inr rfl)
    (finalSnapshot_room _ _ _ hfile.2) hfile.1 rfl hfs.on)
    $$ [$Hpkg $Hos $Hpub $Hpre $Hdrop $Henc $HS $Hsnap]
    as ⟨Hpub, Hsnap, %snapi, %enti, Hpre, -, -, Henc, HS⟩
  iapply HΦ
  iframe Hpub Hsnap
  iunfold finalSegment
  iexists e, lt, f, fd, i, lo, lk, snapi, enti
  unfold finalCrc finalBytes
  iframe
  ipureintro; exact hfile.1

theorem wp_close (R : Roots) (jr J : Ino) (r nm : GoString) (qp a : Qp) (x : Nat)
    (w lg : Loc) (mp : GoSlice) (id cid : w64) (ctx : List w8) (hfs : FsNoErr) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ osInv ∗
       publishedOffline w R jr J r nm qp a x ∗ finalSegment w lg r nm mp id cid ctx }}
      (App (Val (w @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.WAL.ty @!!
        go!"Close")) (Val #()))
    {{ RET #interface.nil; closedOffline R jr J r nm qp a x ∗ ∃ i : Ino, durableOffline i (finalBytes id cid ctx) }} := by
  iintro %Φ ⟨#Hpkg, #Hos, Hpub, Hfinal⟩ HΦ
  iunfold finalSegment at Hfinal
  icases Hfinal with ⟨%e, %lt, %f, %fd, %i, %lo, %lk, %snapi, %enti, Hpre, Henc, HS, Hlks, %hfd⟩
  wp_apply (wal.wp_CloseOffline R jr J r nm qp a x w lg mp (walMetaEnc id cid) e lt f snapi enti fd
    (child (child r (tmpName nm)) (walFileName 0 0)) (⟨i, false, true, lo, lk⟩ : OsFd)
    (finalBytes id cid ctx) (finalCrc id cid ctx) hfd rfl hfs)
    $$ [$Hpkg $Hos $Hpub $Hpre $Henc $HS $Hlks] as ⟨Hclosed, Hdur⟩
  iapply HΦ
  iframe Hclosed
  iexists i
  iexact Hdur

end restore
end Perennial.EtcdGrove
