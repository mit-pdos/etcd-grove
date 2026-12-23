/- The default output layout, with an existing data directory and no
member subdirectory. The source and target may share one root permission. -/
module

public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.RestoreBodyLinked
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.RestoreFreshLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.restore
open WalFs WalEnc Iris Iris.BI Iris.ProgramLogic Iris.ProofMode Fs backend backend.SnapshotPipe
open go_etcd_io.etcd.api.v3
open _root_.Perennial.go_etcd_io.raft.v3
open go_etcd_io.etcd.etcdutl.v3.snapshot go_etcd_io.etcd.server.v3.etcdserver.api
open _root_.Perennial.go_etcd_io.etcd.server.v3.storage

set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 32768
set_option autoImplicit false
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.etcdutl.v3.snapshot.Assumptions]
variable [go.BasicIntoValInj] [ExtSemantics Fs.fsExt] [FsSemOk] [HasExt Fs.fsExt]

variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
variable [go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]

variable [go_etcd_io.etcd.server.v3.etcdserver.Assumptions] [HasExt idIssueExt]



def newMemberDir (R : Roots) (root : GoString) (jr : Ino) (qr : Qp) (h : NamesH) : IProp GF :=
  iprop(osPathS R root (.own qr) jr ∗ osNames jr (.only [go!"member"]) (.own 1) h)

omit [HasExt reflectExt] [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    [go_etcd_io.etcd.server.v3.etcdserver.Assumptions] [HasExt idIssueExt] in
private theorem createSameRoot (lg : Loc) (R : Roots) (jr : Ino) (d root : GoString) (qr : Qp)
    (h : NamesH) (hlen : (child (child root go!"member") go!"snap").length < 2 ^ 60)
    (hfresh : h.cur !! go!"member" = none) (hne : FsNoErr)
    (ht : PathFits (child (child (child root go!"member") go!"snap") go!".touch"))
    (hk : callKey R d = callKey R root) :
    createSpec (GF := GF) lg R d (child root go!"member") go!"snap" 1
      (newMemberDir R root jr qr h) (walNamesFree go!"wal") := by
  unfold createSpec
  rw [hk]
  iintro %Φ ⟨#Hpkg, #Hlg, #Hi, #Hsi, #Ha, Hperm, Hdir⟩ HΦ
  iunfold newMemberDir at Hdir
  icases Hdir with ⟨Hp, Hn⟩
  wp_apply wp_createFreshDirectory lg R jr root qr h hlen hfresh hne ht
    $$ [Hp Hperm Hn] as Hout
  · iframe; iframe #
  iapply HΦ
  isimp only [freshWal] at Hout
  isimp only [walNamesFree]
  iexact Hout

theorem v3Manager.saveDB.wp_fresh
    (s lg : Loc) (d b root : GoString) (R : Roots) (j i jr : Ino) (qd qr : Qp)
    (ht hr : NamesH) (m : OsMeta) (file : List w8)
    (hb : NameOk b) (hi : ht.cur !! b = some (.file i)) (hlen : m.synced.size = file.length)
    (hne : FsNoErr) (hdb : PathFits (child d b))
    (hsnap : (child (child root go!"member") go!"snap").length < 2 ^ 60)
    (hparent : PathFits (child root go!"member"))
    (htouch : PathFits (child (child (child root go!"member") go!"snap") go!".touch"))
    (D : Data) (T : Nat) (digest : List w8 → List w8) (him : RestoreInput D T digest file)
    (hashState : GoInterfaceOk → List w8 → IProp GF)
    (hcmp : compare32 (GF := GF) _root_.Perennial.reflect.DeepEqual.impl)
    (hNew : {{ isPkgInit (PROP := IProp GF) pkg_id.crypto.sha256 }}
      (App (Val (@! _root_.Perennial.crypto.sha256.New)) (Val #()))
      {{ (h : GoInterfaceOk), RET #(GoInterface.ok h);
          ⌜go.typeSetContains h.ty _root_.Perennial.syscall.Conn.ty = false ∧
            go.typeSetContains h.ty _root_.Perennial.io.ReaderFrom.ty = false⌝ ∗
          hashState h [] ∗ hashWrite h hashState ∗ hashSum h hashState digest }})
    (size id : w64) (v : GoString) (hsize : sint.Z size ≤ 0xFFFFFFFFFFFF)
    (hmem : bktEnts (bktOf D mvcc.membersBI.name) = [(types.idStr id, v)])
    (hrem : bktEnts (bktOf D mvcc.membersRemovedBI.name) = [])
    (ms : GMap w64 Loc) (mm : apply.MemberM) (hpeers : mm.peerURLs ≠ [])
    (cid lid : w64) (c : Loc) (oldv : GoInterface)
    (hfresh : hr.cur !! go!"member" = none)
    (hk : callKey R d = callKey R root)
    (hwd : PathFits (child (child root go!"member") go!"wal")) (hwt : PathFits (child (child (child root go!"member") go!"wal") go!".touch"))
    (hshort : (child (child root go!"member") go!"wal").length < 2 ^ 59)
    (htmp : PathFits (child (child root go!"member") (tmpName go!"wal")))
    (htt : PathFits (child (child (child root go!"member") (tmpName go!"wal")) go!".touch"))
    (hts : PathFits (child (child (child root go!"member") (tmpName go!"wal")) (walFileName 0 0)))
    (hpf : PathFits (child (child (child root go!"member") go!"wal") (pipeTmp 0)))
    (hctxlen : (apply.memberEnc mm).length ≤ 2 ^ 20) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.etcdutl.v3.snapshot ∗
     s.[v3Manager, go!"lg"] ↦ lg ∗ s.[v3Manager, go!"srcDbPath"] ↦ (child d b) ∗
     s.[v3Manager, go!"snapDir"] ↦ (child (child root go!"member") go!"snap") ∗ s.[v3Manager, go!"skipHashCheck"] ↦ false ∗
     s.[v3Manager, go!"initialMmapSize"] ↦ size ∗ ⌜EtcdVerifyOff (GF := GF)⌝ ∗ threadTok ∗
     zapLoggerOk lg ∗ osInv ∗ osSharedInv R ∗ osAboveInv ∗ ⧖ T ∗
     osPathS R d (DFrac.own qd) j ∗ osCallPerm (callKey R d) 1 ∗
     osNames j (.only [b]) (DFrac.own 1) ht ∗
     osMeta i (DFrac.own 1) m.synced ∗ osBytes i 0 (DFrac.own 1) (file.map durB) ∗
     newMemberDir R root jr qr hr ∗
     s.[v3Manager, go!"walDir"] ↦ (child (child root go!"member") go!"wal") ∗
     s.[v3Manager, go!"name"] ↦ mm.name ∗ s.[v3Manager, go!"cl"] ↦ c ∗
     c.[membership.RaftCluster, go!"be"] ↦ oldv ∗
     membership.rcMutexAddr c ↦ (zero_val _root_.Perennial.sync.Mutex) ∗
     membership.memAt c 1 ms (membership.memOfList [mm]) ∗ membership.rcLgAddr c ↦□ lg ∗
     membership.rcCidAddr c ↦□ cid ∗ membership.rcLocalIDAddr c ↦□ lid }}
    (App (Val (s @!! go.GoType.PointerType v3Manager.ty @!! go!"saveDB")) (Val #()))
  {{ (err : GoInterface), RET #err;
      ⌜err ≠ interface.nil⌝ ∨ (⌜err = interface.nil⌝ ∗
        s.[v3Manager, go!"srcDbPath"] ↦ (child d b) ∗
        ∃ jp : Ino, WP (App (Val (s @!! go.GoType.PointerType v3Manager.ty @!! go!"saveWALAndSnap")) (Val #()))
          {{ r, ∃ h : Loc, ⌜r = PairV #h #GoInterface.nil⌝ ∗
            WP (updateFromHardState s h) {{ e, ⌜e = #GoInterface.nil⌝ ∗
              restoreDone s lg (child (child root go!"member") go!"snap") (child (child root go!"member") go!"wal") (child root go!"member") go!"wal" size R jp D id cid mm }} }}) }} := by
  exact v3Manager.saveDB.wp_thenWalIndex s lg d b (child root go!"member") go!"snap" R j i qd 1 ht m file
    hb hi hlen hne hdb hsnap hparent htouch D T digest him hashState hcmp hNew size id v hsize hmem hrem
    ms mm hpeers cid lid c oldv go!"wal" (by decide) hwd hwt hshort htmp htt hts hpf hctxlen _
    (createSameRoot lg R jr d root qr hr hsnap hfresh hne htouch hk)

end Perennial.EtcdGrove.restore
