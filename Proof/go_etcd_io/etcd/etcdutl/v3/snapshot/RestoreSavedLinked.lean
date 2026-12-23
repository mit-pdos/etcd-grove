/- The client name and byte ownership and the server's completion witness
supply the input to etcdutl. The two resources must describe the same list. -/
module
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.v3Manager__saveDBLinked
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.v3Manager__updateCIndexLinked
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.TrimContentsLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotCompletionLinked
public import Proof.go_etcd_io.etcd.client.v3.snapshot.SaveWithVersionLinked
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Link
@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.restore
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Fs backend backend.SnapshotPipe EtcdPb
open go_etcd_io.etcd.etcdutl.v3.snapshot

set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 300000
/-- The remaining WAL step must install the peer list in the trimmed file.
When updateCIndex closes that file, both the exact history and the logical
MVCC state match the snapshot that the server read. -/
theorem compareIndexed [GooseExts] (D : Data) (T : Nat) (id : w64) (v : GoString)
    (himage : validImage D T)
    (hmem : bktEnts (bktOf D mvcc.membersBI.name) = [(types.idStr id, v)])
    (peers : List apply.MemberM) (hne : peers ≠ []) (hfit : peers.length < 2 ^ 64) :
    let db := Restore.membership (D.insert mvcc.membersBI.name ∅) [] [] peers
    let out := indexed db (W64 (peers.length : Int)) (W64 1)
    Restore.history out = Restore.history D ∧ metaIs out (W64 (peers.length : Int), W64 1) ∧
      ∃ L c u, mvcc.api.mvccImageOk D L c u ∧ mvcc.api.mvccImageOk out L c u := by
  have hp : 0 < peers.length := by cases peers <;> simp_all
  have h : W64 (peers.length : Int) ≠ W64 0 := by word
  dsimp only
  rw [indexed_membership _ [] [] peers h, trimRewritten D id v hmem peers]
  obtain ⟨L, c, u, hD, hout⟩ := himage
  exact ⟨Restore.history_eq _ _ _ _, Restore.index _ _ _ _ hne hfit, L, c, u, hD, hout _ _ _⟩

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.etcdutl.v3.snapshot.Assumptions]
variable [go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go.BasicIntoValInj] [ExtSemantics Fs.fsExt] [FsSemOk] [HasExt Fs.fsExt]

variable [HasExt reflectExt] [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]

/-- Carry the same list of responses from publication into the offline
restore. Restrict the membership shape only on images of these bytes. -/
theorem v3Manager.saveDB.wp_proofSaved
    (s lg : Loc) (d b parent name : GoString) (R : Roots) (j jp : Ino) (qd qc qp : Qp)
    (hp : NamesH) (hb : NameOk b)
    (hne : FsNoErr) (hdb : PathFits (child d b))
    (hname : NameOk name) (hsnap : (child parent name).length < 2 ^ 60) (hfresh : hp.cur !! name = none)
    (hparent : PathFits parent) (hd : PathFits (child parent name))
    (htouch : PathFits (child (child parent name) go!".touch"))
    (cid mid : w64) (digest : List w8 → List w8)
    (vs : GoString) (γ : StreamNames) (xs : List SnapshotRespC)
    (size : w64) (hsize : sint.Z size ≤ 0xFFFFFFFFFFFF)
    (hsingle : ∀ D T, validImage D T → RestoreInput D T digest (payload xs) →
      (∃ id v, bktEnts (bktOf D mvcc.membersBI.name) = [(types.idStr id, v)]) ∧
        bktEnts (bktOf D mvcc.membersRemovedBI.name) = [])
    (hashState : GoInterfaceOk → List w8 → IProp GF)
    (hcmp : compare32 (GF := GF) _root_.Perennial.reflect.DeepEqual.impl)
    (hNew : {{ isPkgInit (PROP := IProp GF) pkg_id.crypto.sha256 }}
      (App (Val (@! _root_.Perennial.crypto.sha256.New)) (Val #()))
      {{ (h : GoInterfaceOk), RET #(GoInterface.ok h);
          ⌜go.typeSetContains h.ty _root_.Perennial.syscall.Conn.ty = false ∧
            go.typeSetContains h.ty _root_.Perennial.io.ReaderFrom.ty = false⌝ ∗
          hashState h [] ∗ hashWrite h hashState ∗ hashSum h hashState digest }}) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.etcdutl.v3.snapshot ∗
     s.[v3Manager, go!"lg"] ↦ lg ∗ s.[v3Manager, go!"srcDbPath"] ↦ (child d b) ∗
     s.[v3Manager, go!"snapDir"] ↦ (child parent name) ∗ s.[v3Manager, go!"skipHashCheck"] ↦ false ∗
     s.[v3Manager, go!"initialMmapSize"] ↦ size ∗ ⌜EtcdVerifyOff (GF := GF)⌝ ∗ threadTok ∗
     zapLoggerOk lg ∗ osInv ∗ osSharedInv R ∗ osAboveInv ∗
     osPathS R d (DFrac.own qd) j ∗ osCallPerm (callKey R d) qc ∗
     savedAt b j validImage digest vs γ xs ∗ completed cid mid validImage digest xs ∗
     osPathS R parent (DFrac.own qp) jp ∗ osCallPerm (callKey R parent) 1 ∗
     osNames jp (.only [name]) (DFrac.own 1) hp }}
    (App (Val (s @!! go.GoType.PointerType v3Manager.ty @!! go!"saveDB")) (Val #()))
  {{ (err : GoInterface), RET #err;
      ⌜err ≠ interface.nil⌝ ∨ (⌜err = interface.nil⌝ ∗
       s.[v3Manager, go!"lg"] ↦ lg ∗ s.[v3Manager, go!"srcDbPath"] ↦ (child d b) ∗
       s.[v3Manager, go!"snapDir"] ↦ (child parent name) ∗ s.[v3Manager, go!"skipHashCheck"] ↦ false ∗
       s.[v3Manager, go!"initialMmapSize"] ↦ size ∗ threadTok ∗ ⌜filepath.CleanAbs (child parent name)⌝ ∗
       ∃ (D : Data) (T : Nat) (id : w64) (v : GoString),
       ⌜validImage D T ∧ RestoreInput D T digest (payload xs) ∧
         bktEnts (bktOf D mvcc.membersBI.name) = [(types.idStr id, v)] ∧
         bktEnts (bktOf D mvcc.membersRemovedBI.name) = [] ∧
         Restore.history (D.insert mvcc.membersBI.name ∅) = Restore.history D⌝ ∗
       fileHolds (child (child parent name) go!"db") (D.insert mvcc.membersBI.name ∅)) }} := by
  iintro %Φ ⟨#Hpkg, Hlog, Hpath, Hsnap, Hskip, Hsize, %hoff, Htok, #Hlg, #Hi, #Hsi, #Ha, Hd, Hc, Hsave, Hdone, Hp, Hpc, Hpn⟩ HΦ
  iunfold completed at Hdone
  icases Hdone with ⟨-, %D, %T, HT, %hdata⟩
  iunfold savedAt at Hsave
  icases Hsave with ⟨%src, %dst, %i, %m, %eof, %c, -, Hdst, Hm, Hb, -, -, %hs⟩
  obtain ⟨⟨id, v, hmem⟩, hrem⟩ := hsingle D T hdata.1 hdata.2
  wp_apply (v3Manager.saveDB.wp_proof
    s lg d b parent name R j i jp qd qc qp dst hp m (payload xs) hb hs.2.1 hs.2.2.1 hne hdb
    hname hsnap hfresh hparent hd htouch D T digest hdata.2 hashState hcmp hNew size id v hsize hmem hrem)
    $$ [Hlog Hpath Hsnap Hskip Hsize Htok HT Hd Hc Hdst Hm Hb Hp Hpc Hpn] as %err Hres
  · iframe; iframe #
    ipureintro; exact hoff
  iapply HΦ
  icases Hres with (Herr | ⟨%hok, %hc, Hlog, Hsnap, Hsize, Hskip, Hpath, Hfile, Htok⟩)
  · ileft; iexact Herr
  iright
  iframe %hok Hlog Hpath Hsnap Hskip Hsize Htok %hc
  iexists D, T, id, v
  isimp only [mvcc.membersBI]
  iframe Hfile
  ipureintro
  exact ⟨hdata.1, hdata.2, hmem, hrem, trimHistory D⟩

end Perennial.EtcdGrove.restore
