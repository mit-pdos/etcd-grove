/- Apply the offline WAL proof to the single new member produced by restore.
The first entry and the hard state reach the same sync before Save returns. -/
module

public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.RestoreMetadataLinked
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.RestoreConfChangeLinked
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreateOfflineLinked
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.SaveOneLinked
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.OfflineSyncLinked
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.RaftModel.LawsHsMarshal
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.RaftModel.PbHardStateCodecOkLinked
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.RestoreRaftLinked
public import Proof.go_etcd_io.raft.v3.InvPbLog

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.restore

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Fs WalFs WalEnc go_etcd_io.raft.v3

variable [GooseExts]

def firstHardState (id : w64) : HardStateM := ⟨W64 1, id, W64 1⟩

def headerCrc (id cid : w64) : w32 :=
  hash.crc32.crc32c (hash.crc32.crc32c (hash.crc32.crc32c 0#32 []) (walMetaEnc id cid))
    (walSrvMr.encSnap snapC0.model true)

def firstBytes (id cid : w64) (ctx : List w8) : List w8 :=
  savedBytes walSrvMr (createStream walSrvMr (walMetaEnc id cid)) (headerCrc id cid)
    (walEntW (firstEntry id ctx)) (firstHardState id)

def firstCrc (id cid : w64) (ctx : List w8) : w32 :=
  savedCrc walSrvMr (headerCrc id cid) (walEntW (firstEntry id ctx)) (firstHardState id)

theorem firstEntry_walSize (id : w64) (ctx : List w8) (hctx : ctx ≠ []) (hlen : ctx.length ≤ 2 ^ 20) :
    (walSrvMr.encEntry (walEntW (firstEntry id ctx))).length ≤ 2 ^ 20 + 41 := by
  have ⟨hpos, hbound⟩ := firstEntry_size id ctx hctx hlen
  change (walEncEntW _).length ≤ _
  rw [walEncEntW_W (c := firstEntry id ctx) (ufWire_nil _) hpos (by omega)]
  have := (firstEntry_wire id ctx hctx hlen).2.1
  omega

theorem firstBytes_room (id cid : w64) (ctx : List w8) (hctx : ctx ≠ []) (hlen : ctx.length ≤ 2 ^ 20) :
    (firstBytes id cid ctx).length ≤ 2 ^ 21 :=
  savedBytes_room walSrvMr _ _ _ _ walSrvMr_createOk
    (by have := (walMetaEnc_bounds id cid).1; omega)
    (firstEntry_walSize id ctx hctx hlen) (walHsCanon_enc_len (firstHardState id))

variable [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]

theorem firstHardState_ro [go_etcd_io.raft.v3.Assumptions] (p pt pv pc : Loc) (id : w64) :
    (p ↦ (⟨zero_val _, pt, pv, pc, slice.nil, 0⟩ : raftpb.HardState) ∗
      pt ↦ W64 1 ∗ pv ↦ id ∗ pc ↦ W64 1 : IProp GF) ⊢ |={⊤}=> hsROC p (firstHardState id) :=
  hsROC_of_struct p (⟨zero_val _, pt, pv, pc, slice.nil, 0⟩ : raftpb.HardState) (firstHardState id) ⊤ rfl

variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

def savedSegment (w lg : Loc) (r nm : GoString) (mp : GoSlice) (id cid : w64)
    (ctx : List w8) (i : Ino) : IProp GF :=
  iprop(∃ (e lt f hp : Loc) (fd : w64) (lo lk : Option Bool),
    walPreIn w lg (child r nm) mp (walMetaEnc id cid) e lt f (W64 0) (W64 1) ∗
    structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"state" w ↦ hp ∗
    structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"drop" w ↦ (null : Loc) ∗
    ownEncoder e (wal.fileWi f) (firstCrc id cid ctx) [] ∗
    os.offlineFileS f fd (child (child r (tmpName nm)) (walFileName 0 0)) (DFrac.own 1) (DFrac.own 1)
      (⟨i, false, true, lo, lk⟩ : OsFd) 64000000 (firstBytes id cid ctx) ∗
    fdLocksW fd (⟨i, false, true, lo, lk⟩ : OsFd) ∗
    ⌜0 ≤ fd.toInt ∧ (firstBytes id cid ctx).length ≤ 2 ^ 21⌝)

variable [go.BasicIntoValInj] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

theorem wp_firstSave (w lg : Loc) (r nm : GoString) (mp : GoSlice) (id cid : w64)
    (ctx : List w8) (hp : Loc) (sl : GoSlice) (ep : Loc) (i : Ino)
    (hctx : ctx ≠ []) (hlen : ctx.length ≤ 2 ^ 20) (hNI : FsNoErrIno) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ osInv ∗
       offlineSegment walSrvMr w lg r nm mp (walMetaEnc id cid) i ∗
       hsROC hp (firstHardState id) ∗ sl ↦*□ [ep] ∗ entRoC ep (firstEntry id ctx) }}
      (App (App (Val (w @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.WAL.ty @!!
        go!"Save")) (Val #hp)) (Val #sl))
    {{ RET #GoInterface.nil; savedSegment w lg r nm mp id cid ctx i }} := by
  iintro %Φ ⟨#Hpkg, #Hinv, Hseg, #Hhs, #Hsl, #Hent⟩ HΦ
  iunfold offlineSegment at Hseg
  icases Hseg with ⟨%e, %lt, %f, %fd, %lo, %lk, %m, %zs, Hpre, Hstate, Hdrop, Henc,
    HS, Hlocks, %hfile⟩
  obtain ⟨hfd, hmaps, hsize, -, hcut, hzp⟩ := hfile
  have hroom := firstBytes_room id cid ctx hctx hlen
  have hout : (createStream walSrvMr (walMetaEnc id cid)).length ≤ 64000000 := by
    simp only [firstBytes, savedBytes, List.length_append] at hroom; omega
  have hne : ¬ hsEmptyP (firstHardState id) := fun h => absurd h.1 (show W64 1 ≠ W64 0 by decide)
  have L := walSrvPb_laws (GF := GF) (hG := hG) RaftLink.entryCodec
  have Lhs := walSrvP_marshalHs (GF := GF) (hG := hG) pbHsC_codecOk_linked proto.MarshalPb.wp_proof
  have ⟨hpos, hbound⟩ := firstEntry_size id ctx hctx hlen
  ihave #Hwrapped : walEntInW ep (walEntW (firstEntry id ctx)) $$ []
  · iunfold walEntInW
    iexists firstEntry id ctx
    iframe Hent
    ipureintro; exact ⟨rfl, ufWire_nil _, hpos, by omega⟩
  ihave #Hopt := hsROC_hsOptC hp (firstHardState id) $$ Hhs
  ihave #Hhard := walHsIn_of_hsOptC hp (firstHardState id) $$ Hopt
  let name := child (child r (tmpName nm)) (walFileName 0 0)
  let d : OsFd := ⟨i, false, true, lo, lk⟩
  ihave HW := os.offlineFileW_start f fd name (DFrac.own 1) (DFrac.own 1) d m
      (zs.map (fun c => ((0 : w8), c))) _ 64000000 hsize hmaps hcut hout (by simp) hzp $$ HS
  ihave #Hwriter := os.File.writerStreamOffline f fd name (DFrac.own 1) (DFrac.own 1) d
      64000000 (2 ^ 21) hfd rfl (by decide) (by decide) $$ Hinv
  have hseek := os.offlineFileW_preSeekOk (GF := GF) f fd name (DFrac.own 1) (DFrac.own 1) d
    64000000 (2 ^ 21) (by decide)
  have hsync := os.offlineFileW_preSyncOk (GF := GF) f fd name (DFrac.own 1) (DFrac.own 1) d 64000000
  have hsizeE := firstEntry_walSize id ctx hctx hlen
  wp_apply (go_etcd_io.etcd.server.v3.storage.wal.WAL.Save.wp_proofOffline
    walSrvP walSrvMr walSrvU L Lhs w lg (child r nm) mp (walMetaEnc id cid) e lt f hp
    (firstHardState id) sl ep (walEntW (firstEntry id ctx)) _ _ (2 ^ 21)
    (createStream walSrvMr (walMetaEnc id cid)) (headerCrc id cid)
    hNI hne hseek hsync (by decide) (by omega) hroom)
    $$ [Hwriter] [Hpre Hstate Hdrop Henc HW] as ⟨Hpre, Hstate, Hdrop, Henc, HS⟩
  · iexact Hwriter
  · iframe Hpre Hstate Hdrop
    unfold headerCrc walSrvP
    iframe; iframe #
  iapply HΦ
  iunfold savedSegment
  iexists e, lt, f, hp, fd, lo, lk
  unfold firstBytes firstCrc
  iframe
  ipureintro; exact ⟨hfd, hroom⟩

end Perennial.EtcdGrove.restore
