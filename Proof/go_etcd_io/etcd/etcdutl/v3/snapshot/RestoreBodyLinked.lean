/- The no-bump restore calls, allowing creation of the parent directory.
The nested WPs expose exactly which successful result feeds each call.
The configuration checks and final logging in Restore are outside this rule. -/
module

public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.RestoreNamedLinked
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.RestoreIndexLinked
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.TrimContentsLinked
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.v3Manager__saveDBLinked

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
def restoredData [GooseExts] (D : Data) (old : Option w64) (mm : apply.MemberM) : Data :=
  Restore.rewritten D (old.toList.map types.idStr) [] [mm]

theorem restoredData_image [GooseExts] [GooseInterp] {GF : BundledGFunctors}
    [GooseGlobalGS HasLC.hasLC GF] (D : Data) (old : Option w64) (mm : apply.MemberM)
    {L : mvcc.Log} {rev : Int} {u : Bool} :
    mvcc.api.mvccImage (GF := GF) D L rev u ⊢
      mvcc.api.mvccImage (restoredData D old mm) L rev u :=
  Restore.mvccImage D (old.toList.map types.idStr) [] [mm]

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.etcdutl.v3.snapshot.Assumptions]
variable [go.BasicIntoValInj] [ExtSemantics Fs.fsExt] [FsSemOk] [HasExt Fs.fsExt]

variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
variable [go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]

variable [go_etcd_io.etcd.server.v3.etcdserver.Assumptions] [HasExt idIssueExt]


def restoreDone (s lg : Loc) (sd wd parent name : GoString) (size : w64)
    (R : Roots) (jp : Ino) (D : Data) (old : Option w64) (cid : w64) (mm : apply.MemberM) : IProp GF :=
  iprop(s.[v3Manager, go!"lg"] ↦ lg ∗ s.[v3Manager, go!"snapDir"] ↦ sd ∗
    s.[v3Manager, go!"initialMmapSize"] ↦ size ∗ s.[v3Manager, go!"walDir"] ↦ wd ∗
    threadTok ∗ fileHolds (child sd go!"db") (restoredData D old mm) ∗
    ⌜Restore.history (restoredData D old mm) = Restore.history D ∧
      metaIs (restoredData D old mm) (W64 1, W64 1)⌝ ∗
    osCallPerm (callKey R parent) (1 : Qp).half ∗ ∃ a : Qp, namedWal R parent name jp a mm.id cid (apply.memberEnc mm))

theorem v3Manager.saveWALAndSnap.wp_thenIndex
    (ms : GMap w64 Loc) (mm : apply.MemberM) (hpeers : mm.peerURLs ≠ [])
    (cid lid : w64)
    (s lg c : Loc) (sd : GoString) (D : Data) (size : w64) (oldv : GoInterface)
    (id : w64) (v : GoString)
    (hmem : bktEnts (bktOf D mvcc.membersBI.name) = [(types.idStr id, v)])
    (hc : filepath.CleanAbs sd) (hsnap : sd.length < 2 ^ 60)
    (hsize : sint.Z size ≤ 0xFFFFFFFFFFFF)
    (R : Roots) (parent name : GoString) (jp : Ino) (qp : Qp) (hp : NamesH)
    (hname : NameOk name) (hfresh : hp.cur !! name = none)
    (hne : FsNoErr) (hparent : PathFits parent) (hd : PathFits (child parent name))
    (htouch : PathFits (child (child parent name) go!".touch"))
    (ht : NamesH) (hT : ht.cur !! tmpName name = none)
    (hshort : (child parent name).length < 2 ^ 59)
    (htmp : PathFits (child parent (tmpName name)))
    (htt : PathFits (child (child parent (tmpName name)) go!".touch"))
    (hts : PathFits (child (child parent (tmpName name)) (walFileName 0 0)))
    (hpf : PathFits (child (child parent name) (pipeTmp 0)))
    (hctxlen : (apply.memberEnc mm).length ≤ 2 ^ 20) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.etcdutl.v3.snapshot ∗
     s.[v3Manager, go!"lg"] ↦ lg ∗ s.[v3Manager, go!"snapDir"] ↦ sd ∗
     s.[v3Manager, go!"initialMmapSize"] ↦ size ∗ s.[v3Manager, go!"walDir"] ↦ (child parent name) ∗
     s.[v3Manager, go!"name"] ↦ mm.name ∗ s.[v3Manager, go!"cl"] ↦ c ∗ c.[membership.RaftCluster, go!"be"] ↦ oldv ∗ zapLoggerOk lg ∗
     membership.rcMutexAddr c ↦ (zero_val _root_.Perennial.sync.Mutex) ∗
     membership.memAt c 1 ms (membership.memOfList [mm]) ∗ membership.rcLgAddr c ↦□ lg ∗
     membership.rcCidAddr c ↦□ cid ∗ membership.rcLocalIDAddr c ↦□ lid ∗
     ⌜EtcdVerifyOff (GF := GF)⌝ ∗ threadTok ∗ loanFile R parent (child sd go!"db") (D.insert mvcc.membersBI.name ∅) ∗
     osInv ∗ osSharedInv R ∗ osAboveInv ∗ osPathS R parent (DFrac.own qp) jp ∗
     osCallPerm (callKey R parent) 1 ∗ osNames jp (.only [name]) (DFrac.own 1) hp ∗
     osNames jp (.only [tmpName name]) (.own 1) ht }}
    (App (Val (s @!! go.GoType.PointerType v3Manager.ty @!! go!"saveWALAndSnap")) (Val #()))

  {{ (h : Loc), RET (PairV #h #GoInterface.nil);
     WP (updateFromHardState s h) {{ r, ⌜r = #GoInterface.nil⌝ ∗
       restoreDone s lg sd (child parent name) parent name size R jp D id cid mm }} }} := by
  iintro %Φ ⟨#Hpkg, Hlog, Hsnap, Hsize, Hwal, Hname, Hcl, Hbe, #Hlg, Hmu, Hmem, #Hclg, #Hcid, #Hlid, %hoff, Htok, Hdb, #Hi, #Hsi, #Ha, Hp, Hpc, Hpn, HX⟩ HΦ
  wp_apply (v3Manager.saveWALAndSnap.wp_proof ms mm hpeers cid lid s lg c sd
    (D.insert mvcc.membersBI.name ∅) size oldv hc hsnap hsize R parent name jp qp hp hname
    hfresh hne hparent hd htouch ht hT hshort htmp htt hts hpf hctxlen)
    $$ [Hlog Hsnap Hsize Hwal Hname Hcl Hbe Hmu Hmem Htok Hdb Hp Hpc Hpn HX]
    as %h ⟨%hctx, #Hhs, Htok, Hwal, Hlog, Hsnap, Hsize, Hdb, Hfile⟩
  · iframe; iframe #
    ipureintro; exact hoff
  iapply HΦ
  imod restoredWal_named R parent name jp qp mm.id cid (apply.memberEnc mm) hctx hctxlen
    $$ Hsi Hfile with ⟨Hperm, Hnamed⟩
  have split := osCallPerm_split (L := hG.goose_localGS) (callKey R parent) (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at split
  icases split.1 $$ Hperm with ⟨Hperm, Hread⟩
  ihave Hdb := loanFile_fileHolds R parent _ _ (1 : Qp).half hne $$ [$Hdb $Hperm]
  wp_apply (wp_indexMembership s lg sd (D.insert mvcc.membersBI.name ∅) size [] [] mm h hc hsnap hsize)
    $$ [Hlog Hsnap Hsize Htok Hdb] as ⟨Hlog, Hsnap, Hsize, Htok, Hdb⟩
  · iframe; iframe #
    ipureintro; exact hoff
  isplit
  · ipureintro; rfl
  iunfold restoreDone
  have heq : Restore.rewritten (D.insert go!"members" ∅) [] [] [mm] = restoredData D id mm :=
    trimRewritten D id v hmem [mm]
  isimp only [heq] at Hdb
  iframe Hlog Hsnap Hsize Hwal Htok Hdb Hread
  isplit
  · ipureintro
    exact ⟨Restore.history_eq _ _ _ _, Restore.index D [types.idStr id] [] [mm] (by simp) (by simp)⟩
  iexists qp
  iexact Hnamed

/-- These names must be fresh in the directory that saveDB actually used. -/
def walNamesFree (wn : GoString) (jp : Ino) : IProp GF :=
  iprop(∃ (hw hx : NamesH), osNames jp (.only [wn]) (DFrac.own 1) hw ∗
    osNames jp (.only [tmpName wn]) (.own 1) hx ∗
    ⌜hw.cur !! wn = none ∧ hx.cur !! tmpName wn = none⌝)

theorem v3Manager.saveDB.wp_thenWalIndex
    (s lg : Loc) (d b parent name : GoString) (R : Roots) (j i : Ino) (qd qc : Qp)
    (ht : NamesH) (m : OsMeta) (file : List w8)
    (hb : NameOk b) (hi : ht.cur !! b = some (.file i)) (hlen : m.synced.size = file.length)
    (hne : FsNoErr) (hdb : PathFits (child d b))
    (hsnap : (child parent name).length < 2 ^ 60)
    (hparent : PathFits parent)
    (htouch : PathFits (child (child parent name) go!".touch"))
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
    (wn : GoString)
    (hwn : NameOk wn)
    (hwd : PathFits (child parent wn)) (hwt : PathFits (child (child parent wn) go!".touch"))
    (hshort : (child parent wn).length < 2 ^ 59)
    (htmp : PathFits (child parent (tmpName wn)))
    (htt : PathFits (child (child parent (tmpName wn)) go!".touch"))
    (hts : PathFits (child (child parent (tmpName wn)) (walFileName 0 0)))
    (hpf : PathFits (child (child parent wn) (pipeTmp 0)))
    (hctxlen : (apply.memberEnc mm).length ≤ 2 ^ 20)
    (P : IProp GF) (hcreate : createSpec lg R d parent name qc P (walNamesFree wn)) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.etcdutl.v3.snapshot ∗
     s.[v3Manager, go!"lg"] ↦ lg ∗ s.[v3Manager, go!"srcDbPath"] ↦ (child d b) ∗
     s.[v3Manager, go!"snapDir"] ↦ (child parent name) ∗ s.[v3Manager, go!"skipHashCheck"] ↦ false ∗
     s.[v3Manager, go!"initialMmapSize"] ↦ size ∗ ⌜EtcdVerifyOff (GF := GF)⌝ ∗ threadTok ∗
     zapLoggerOk lg ∗ osInv ∗ osSharedInv R ∗ osAboveInv ∗ ⧖ T ∗
     osPathS R d (DFrac.own qd) j ∗ osCallPerm (callKey R d) qc ∗
     osNames j (.only [b]) (DFrac.own 1) ht ∗
     osMeta i (DFrac.own 1) m.synced ∗ osBytes i 0 (DFrac.own 1) (file.map durB) ∗
     P ∗
     s.[v3Manager, go!"walDir"] ↦ (child parent wn) ∗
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
              restoreDone s lg (child parent name) (child parent wn) parent wn size R jp D id cid mm }} }}) }} := by
  iintro %Φ ⟨#Hpkg, Hlog, Hsrc, Hsnap, Hskip, Hsize, %hoff, Htok, #Hlg, #Hi, #Hsi, #Ha,
    HT, Hd, Hc, Hn, Hm, Hb, HP, Hwal, Hname, Hcl, Hbe, Hmu, Hmem, #Hclg, #Hcid, #Hlid⟩ HΦ
  wp_apply (v3Manager.saveDB.wp_withDirectory s lg d b parent name R j i qd qc ht m file
    hb hi hlen hne hdb hsnap htouch D T digest him hashState hcmp hNew
    size (some id) hsize ⟨v, hmem⟩ hrem P (walNamesFree wn) hcreate)
    $$ [Hlog Hsrc Hsnap Hskip Hsize Htok HT Hd Hc Hn Hm Hb HP] as %err Hres
  · iframe; iframe #
    ipureintro; exact hoff
  iapply HΦ
  icases Hres with (Hbad | ⟨%he, %hc, Hlog, Hsnap, Hsize, -, Hsrc, Htok, %jp, HQ, %a, Hp, Hpc, Hfile⟩)
  · ileft; iexact Hbad
  iright
  iframe %he Hsrc
  iexists jp
  iunfold walNamesFree at HQ
  icases HQ with ⟨%hw, %hx, Hw, Hx, %hwfree⟩
  obtain ⟨hwf, hxf⟩ := hwfree
  wp_apply (v3Manager.saveWALAndSnap.wp_thenIndex ms mm hpeers cid lid s lg c (child parent name)
    D size oldv id v hmem hc hsnap hsize R parent wn jp a hw hwn hwf hne hparent hwd hwt hx
    hxf hshort htmp htt hts hpf hctxlen)
    $$ [Hlog Hsnap Hsize Hwal Hname Hcl Hbe Hmu Hmem Htok Hfile Hp Hpc Hw Hx] as %h Hidx
  · iframe; iframe #
    ipureintro; exact hoff
  iexists h
  iframe Hidx
  ipureintro; rfl

end Perennial.EtcdGrove.restore
