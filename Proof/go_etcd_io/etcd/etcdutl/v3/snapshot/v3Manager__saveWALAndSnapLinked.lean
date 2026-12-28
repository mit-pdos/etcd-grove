/- Successful offline restore for one new voter. The caller has already
trimmed the old membership. The WAL uses a fresh directory and a single
preallocated segment. The postcondition identifies the published
segment, its encoded records and the zero tail after its last frame. -/
module
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.OfflineOpenLinked
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.RestoreSnapshotLinked
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.RestoreFinalizeLinked
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.RestoreSaveLinked
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.RestoreRaftLinked
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreateOfflineLinked
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.RaftModel.Srv
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.RestoreMemberLinked
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.RestoreConfChangeLinked
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.RestoreMetadataLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Link
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.AddMemberStoreLinked
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.MembersOwnedCloneLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Build
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.v3Manager__updateCIndexLinked
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.SetBackendStoreLinked
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.SaveMemberStoreLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotDestinationLinked
public import Proof.go_etcd_io.etcd.server.v3.storage.schema.NewMembershipBackend

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.restore
open WalFs WalEnc Iris Iris.BI Iris.ProgramLogic Iris.ProofMode Fs backend backend.SnapshotPipe
open go_etcd_io.etcd.api.v3
open _root_.Perennial.go_etcd_io.raft.v3
open go_etcd_io.etcd.etcdutl.v3.snapshot go_etcd_io.etcd.server.v3.etcdserver.api
open _root_.Perennial.go_etcd_io.etcd.server.v3.storage
attribute [-instance] pure_wp_slice_for_range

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

/-- The replacement directory names the same inode as the synced segment.
The temporary directory and unused pipeline file have been removed. -/
def restoredWal (R : Roots) (parent name : GoString) (jp : Ino) (qp : Qp)
    (bytes : List w8) : IProp GF :=
  iprop(osPathS R parent (DFrac.own qp) jp ∗ osCallPerm (callKey R parent) 1 ∗
    ∃ (J i : Ino) (hB hT h0 : NamesH) (x : Nat),
      osNames jp (.only [name]) (DFrac.own 1) hB ∗
      osNames jp (.only [tmpName name]) (DFrac.own 1) hT ∗
      osNames J (.only [pipeTmp 0]) (DFrac.own 1) h0 ∗ osCommitLb (x + 1) ∗
      ⌜hB.cur !! name = some (.dir J) ∧ hB.next ≤ x + 1 ∧
        hT.cur !! tmpName name = none ∧ h0.cur !! pipeTmp 0 = none⌝ ∗
      offlineNames J i ∗ durableOffline i bytes)

theorem v3Manager.saveWALAndSnap.wp_proof
    (ms : GMap w64 Loc) (mm : apply.MemberM) (hpeers : mm.peerURLs ≠ [])
    (cid lid : w64)
    (s lg c : Loc) (sd : GoString) (D : Data) (size : w64) (oldv : GoInterface)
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
     ⌜EtcdVerifyOff (GF := GF)⌝ ∗ threadTok ∗ loanFile R parent (child sd go!"db") D ∗
     osInv ∗ osSharedInv R ∗ osAboveInv ∗ osPathS R parent (DFrac.own qp) jp ∗
     osCallPerm (callKey R parent) 1 ∗ osNames jp (.only [name]) (DFrac.own 1) hp ∗
     osNames jp (.only [tmpName name]) (.own 1) ht }}
    (App (Val (s @!! go.GoType.PointerType v3Manager.ty @!! go!"saveWALAndSnap")) (Val #()))
  {{ (h : Loc), RET (PairV #h #GoInterface.nil);
     ⌜apply.memberEnc mm ≠ []⌝ ∗ hsROC h (firstHardState mm.id) ∗ threadTok ∗
     s.[v3Manager, go!"walDir"] ↦ (child parent name) ∗
     s.[v3Manager, go!"lg"] ↦ lg ∗ s.[v3Manager, go!"snapDir"] ↦ sd ∗
     s.[v3Manager, go!"initialMmapSize"] ↦ size ∗
     loanFile R parent (child sd go!"db") (Restore.membership D [] [] [mm]) ∗
     restoredWal R parent name jp qp (finalBytes mm.id cid (apply.memberEnc mm)) }} := by
  wp_start as ⟨Hlog, Hsnap, Hsize, Hwal, Hname, Hcl, Hbe, #Hlg, Hmu, Hmem, #Hclg, #Hcid, #Hlid, %hoff, Htok, Hdb, #Hi, #Hsi, #Ha, Hp, Hpc, Hpn, HX⟩
  wp_auto
  -- Both deferred closes run on the successful path.
  wp_apply wp_with_defer as %defer defer
  wp_apply walfs.fileutil.wp_CreateDirAllNE lg R jp (child parent name) parent name qp hp rfl hname (by omega) hfresh hne hparent hd htouch
    $$ [Hp Hpc Hpn] as ⟨Hp, Hpc, %hp1, %hJ, %J, %n, %hdir, Hpn, HJ, Hlb⟩
  · iframe Hlg Hi Hsi Ha Hp Hpc Hpn
  try wp_auto
  wp_apply v3Manager.outDbPath.wp_proof walfs.filepath.wp_Join s sd hc hsnap
    $$ [$Hpkg $Hsnap] as Hsnap
  ihave #Hbackend : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave #Hschema : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  wp_apply backend.WithMmapSize.wp_proof size $$ Hbackend as %opt #Hopt
  try wp_auto
  wp_apply wp_slice_literal (V := GoFunc) [opt]
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  wp_auto
  wp_apply (backend.NewDefaultBackend.wp_withFile
    (fun p D => iprop(loanFile R parent p D ∗ osCallPerm (callKey R parent) 1))
    (fun γ p => iprop(loanBPath R parent γ p ∗ osCallPerm (callKey R parent) 1))
    (fun cfg P D W Pk K => backend.newBackend.wp_offline cfg P D W Pk K R parent 1 hne)
    lg (child sd go!"db")
    _ (.own 1) opt size trimP D trimUnit trimUnit bFresh) $$ [Hsl Hdb Hpc Htok] as %result ⟨-, Hnew⟩
  · iframe Hsl Hopt Hdb Hpc Htok
    isplitr
    · iunfold zapLoggerOrNil; iright; iexact Hlg
    isplitr
    · ipureintro; exact ⟨BParams.WfAt_of trimP_wf rfl, rfl, hsize⟩
    isplitr
    · ipureintro; exact hoff
    iapply trim_fresh
  icases Hnew with (⟨%be, %γ, %heq, Hnew, -, -, ⟨Hbp, Hpc⟩, Htok⟩ | %hbad)
  rotate_left
  · exact absurd (show dbOpenOk from trivial) hbad.1
  subst result
  icases trim_open γ be D $$ Hnew with ⟨#HB, #HBS, #Hstop, Ho, Hwb, Hrest, Hrb, -, Hhook⟩
  wp_auto
  wp_apply schema.NewMembershipBackend.wp_proof lg _ $$ Hschema as %mb ⟨#Hmlg, #Hmbe⟩
  try wp_auto
  ihave #Hm : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership $$ []
  · iPkgInit
  wp_apply wp_setBackendStore γ be c oldv mb D $$ [$Hm $Hschema $Hbe $Hmbe $HB $Ho $Hwb $Hrb] as ⟨Hbe, Ho, Hrb⟩
  try wp_auto
  wp_apply wp_membersOne c ms mm hpeers $$ [$Hm $Hmu $Hmem] as %members ⟨Hmu, Hmem, %m, Hms, Hmbr⟩
  try wp_auto
  icases (ownToks_add 1 (wbInit - 2) γ.wb).1 $$ [Hrest] with ⟨-, H1⟩
  · rw [show wbInit - 2 + 1 = wbInit - 1 by decide]; iexact Hrest
  ihave Hwb := (wbTok_toks γ).2 $$ H1
  wp_func_lits
  wp_apply (membership.wp_slice_for_range_ro (V := Loc) _ members [m] (.own 1) _
    (fun i => iprop(s_ptr ↦ s ∗ s.[v3Manager, go!"cl"] ↦ c ∗
      membership.rcMutexAddr c ↦ (zero_val _root_.Perennial.sync.Mutex) ∗
      membership.rcBeAddr c ↦ (interface.mkOk (go.GoType.PointerType schema.membershipBackend.ty) #mb : GoInterface) ∗
      bOpen γ 1 ∗ plHook γ func.nil ∗
      (if i = 0 then iprop(m_ptr ↦ (null : Loc) ∗ membership.memAt c 1 ms (membership.memOfList [mm]) ∗
        membership.memberAt m 1 mm ∗ wbTok γ ∗ rbOwn γ (schema.withMemBkts D))
      else iprop(m_ptr ↦ m ∗ membership.memAt c 1 (ms.insert mm.id m) (membership.memOfList [mm]) ∗
        rbOwn γ (apply.bkPut (schema.withMemBkts D) go!"members" (apply.memberKey mm.id) (apply.memberEnc mm)))))))
    $$ Hms [s Hcl Hmu Hbe Ho Hhook m Hmem Hmbr Hwb Hrb]
  · simp only [↓reduceIte]; iframe
  · imodintro
    iintro %i %x %hx ⟨s, Hcl, Hmu, Hbe, Ho, Hhook, Hcase⟩ Hms
    have hi : i = 0 := by
      have := (List.getElem?_eq_some_iff.1 hx).1; simp at this; omega
    subst i
    have hxm : x = m := (by simpa using hx : m = x).symm
    subst x
    simp only [↓reduceIte]
    icases Hcase with ⟨m, Hmem, Hmbr, Hwb, Hrb⟩
    try wp_auto
    wp_apply (wp_addMemberStore γ be mb c (schema.withMemBkts D) ms (membership.memOfList [mm])
      m mm (.own 1) lg cid lid ((membership.memOfList_lookup_some [mm] (by simp) mm.id mm).2 ⟨by simp, rfl⟩))
      $$ [$Hm $Hschema $Hmu $Hmem $Hmbr $Hclg $Hlg $Hcid $Hlid $Hbe $Hmbe $HB $Ho $Hhook $Hwb $Hrb]
      as ⟨Hmu, Hmem, Hbe, Ho, Hhook, Hrb⟩
    try wp_auto
    simp only [Nat.zero_add, Nat.one_ne_zero, ↓reduceIte]
    iframe
    try itrivial
  iintro ⟨s, Hcl, Hmu, Hbe, Ho, Hhook, Hcase⟩ Hms
  simp only [List.length_singleton, Nat.one_ne_zero, ↓reduceIte]
  icases Hcase with ⟨-, Hmem, Hrb⟩
  try wp_auto
  have uniq : membership.memNamesUniq (membership.memOfList [mm]) := by
    intro k1 k2 m1 m2 h1 h2 _
    rw [membership.memOfList_lookup_some [mm] (by simp)] at h1 h2
    simp at h1 h2
    grind
  wp_apply (membership.RaftCluster.wp_MemberByName c 1 (ms.insert mm.id m)
    (membership.memOfList [mm]) mm.name mm.id mm uniq
    ((membership.memOfList_lookup_some [mm] (by simp) mm.id mm).2 ⟨by simp, rfl⟩) rfl)
    $$ [$Hm $Hmu $Hmem] as %mc ⟨Hmu, Hmem, Hmc⟩
  iunfold membership.memberIs at Hmc
  icases Hmc with ⟨-, %pu, %cu, %il, %nm, %pus, %cus, Hid, -⟩
  try wp_auto
  wp_apply membership.RaftCluster.ID.wp_proofO c DFrac.discard cid $$ [$Hm $Hcid] as -
  try wp_auto
  ihave #Hproto : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto $$ []
  · iPkgInit
  wp_apply (wp_marshalMetadata «$r0_ptr» «$v0_ptr» «$v1_ptr» mm.id cid)
    $$ [$Hproto $«$r0» $«$v0» $«$v1»] as %metadata ⟨Hmd, %hmd⟩
  try wp_auto
  ihave #Hwalpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal $$ []
  · iPkgInit
  ipersist Hmd
  -- Create replaces the empty directory produced by CreateDirAll.
  have hmdlen := (walMetaEnc_bounds mm.id cid).1
  wp_apply (wal.Create.wp_proofOffline walSrvMr lg R jp J parent name metadata (walMetaEnc mm.id cid)
    qp hp1 hJ ht hname hshort hmd (by omega) walSrvMr_createOk hdir.1 hdir.2.2 hT hne
    hparent hd htmp htt hts hpf)
    $$ [$Hwalpkg $Hlg $Hmd $Hi $Ha $Hsi $Hp $Hpc $Hpn $HJ $HX]
    as %w ⟨%ino, Hw, %J', %a, %ht', %x, Hpub, Hp, Hpc, Htmp, %ht0, Hlb', Hnames⟩
  try wp_auto
  wp_apply (wp_memberIDsOne c (ms.insert mm.id m) mm) $$ [$Hm $Hmu $Hmem] as %ids ⟨Hmu, Hmem, Hids⟩
  try wp_auto
  ihave %hids := ownSlice_len _ _ _ $$ Hids
  wp_apply (wp_slice_make2 (V := Peer) (st := go.GoType.SliceType Peer.ty) ids.len) as %psl ⟨Hpsl, -⟩
  · ipureintro; exact hids.2
  try wp_auto
  wp_apply (wp_memberIDsOne c (ms.insert mm.id m) mm) $$ [$Hm $Hmu $Hmem] as %ids2 ⟨Hmu, Hmem, Hids2⟩
  try wp_auto
  -- Form the peer from the member JSON, then encode its AddNode entry.
  have hlen1 : sint.nat ids.len = 1 := hids.1.symm
  simp only [hlen1, List.replicate_succ, List.replicate_zero]
  ihave #Hjson : isPkgInit (PROP := IProp GF) pkg_id.encoding.json $$ []
  · iPkgInit
  wp_func_lits
  wp_apply (membership.wp_slice_for_range_ro (V := w64) _ ids2 [mm.id] (.own 1) _
    (fun j => iprop(peers_ptr ↦ psl ∗
      (if j = 0 then iprop(i_ptr ↦ (zero_val w64) ∗ id_ptr ↦ (zero_val w64) ∗
        s_ptr ↦ s ∗ s.[v3Manager, go!"cl"] ↦ c ∗
        membership.rcMutexAddr c ↦ (zero_val _root_.Perennial.sync.Mutex) ∗
        membership.memAt c 1 (ms.insert mm.id m) (membership.memOfList [mm]) ∗
        psl ↦* [zero_val Peer])
      else iprop(∃ cs : GoSlice, psl ↦* [Peer.mk mm.id cs] ∗ cs ↦*□ apply.memberEnc mm ∗
        ⌜apply.memberEnc mm ≠ []⌝)))))
    $$ Hids2 [peers i id s Hcl Hmu Hmem Hpsl]
  · simp only [↓reduceIte]; iframe
  · imodintro
    iintro %j %x %hx ⟨peers, Hcase⟩ Hids2
    have hj : j = 0 := by
      have := (List.getElem?_eq_some_iff.1 hx).1; simp at this; omega
    subst j
    have hxm : x = mm.id := (by simpa using hx : mm.id = x).symm
    subst x
    simp only [↓reduceIte]
    icases Hcase with ⟨i, id, s, Hcl, Hmu, Hmem, Hpsl⟩
    try wp_auto
    wp_apply (wp_memberOne c (ms.insert mm.id m) mm hpeers) $$ [$Hm $Hmu $Hmem] as %ml ⟨-, -, Hml⟩
    try wp_auto
    wp_apply (wp_marshalMember ml mm) $$ [$Hjson $Hml] as %cs ⟨-, Hctx, %hctx⟩
    ipersist Hctx
    try wp_auto
    ihave %hpl := ownSlice_len _ _ _ $$ Hpsl
    have hc : sint.Z (W64 0) < sint.Z psl.len := by
      have h : sint.nat psl.len = 1 := hpl.1.symm
      word
    simp only [show 0 ≤ sint.Z (W64 (↑(0:Nat))) by decide, show sint.Z (W64 (↑(0:Nat))) < sint.Z psl.len from hc, _root_.and_self]
    wp_apply (wp_store_slice_index (t := Peer.ty) psl (sint.Z (W64 0)) _
      (Peer.mk mm.id cs)) $$ [Hpsl] as Hpsl
    · iframe Hpsl; ipureintro; exact ⟨by decide, by change sint.Z (W64 0) < (1:Int); decide⟩
    try wp_auto
    simp only [Nat.zero_add, Nat.one_ne_zero, ↓reduceIte]
    iframe peers Hids2
    iexists cs
    simp only [List.set_cons_zero]
    iframe Hpsl Hctx
    ipureintro; exact hctx.2
  iintro ⟨peers, Hcase⟩ Hids2
  simp only [List.length_singleton, Nat.one_ne_zero, ↓reduceIte]
  icases Hcase with ⟨%cs, Hpsl, #Hctx, %hctx⟩
  try wp_auto
  ihave %hps := ownSlice_len _ _ _ $$ Hpsl
  wp_apply (wp_slice_make2 (V := Loc) (st := go.GoType.SliceType (.PointerType raftpb.Entry.ty)) psl.len) as %es ⟨Hes, -⟩
  · ipureintro; exact hps.2
  try wp_auto
  wp_apply (wp_slice_make2 (V := w64) (st := go.GoType.SliceType go.uint64) psl.len) as %ns ⟨Hns, -⟩
  · ipureintro; exact hps.2
  try wp_auto
  have hpl : sint.nat psl.len = 1 := hps.1.symm
  simp only [hpl, List.replicate_succ, List.replicate_zero]
  wp_func_lits
  wp_apply (membership.wp_slice_for_range_ro (V := Peer) _ psl [Peer.mk mm.id cs] (.own 1) _
    (fun j => iprop(ents_ptr ↦ es ∗ nodeIDs_ptr ↦ ns ∗
      (if j = 0 then iprop(i_ptr ↦ (zero_val w64) ∗ p_ptr ↦ (zero_val Peer) ∗
        es ↦* [zero_val Loc] ∗ ns ↦* [zero_val w64])
      else iprop(∃ ep : Loc, es ↦* [ep] ∗ ns ↦* [mm.id] ∗
        entRoC ep (firstEntry mm.id (apply.memberEnc mm)))))))
    $$ Hpsl [ents nodeIDs i p Hes Hns]
  · simp only [↓reduceIte]; iframe
  · imodintro
    iintro %j %x %hx ⟨ents, nodeIDs, Hcase⟩ Hpsl
    have hj : j = 0 := by
      have := (List.getElem?_eq_some_iff.1 hx).1; simp at this; omega
    subst j
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
    subst x
    simp only [↓reduceIte]
    icases Hcase with ⟨i, p, Hes, Hns⟩
    try wp_auto
    ihave %hnl := ownSlice_len _ _ _ $$ Hns
    have hnl1 : sint.nat ns.len = 1 := hnl.1.symm
    have hc : sint.Z (W64 (↑(0:Nat))) < sint.Z ns.len := by word
    simp only [show 0 ≤ sint.Z (W64 (↑(0:Nat))) by decide, hc, _root_.and_self]
    wp_apply (wp_store_slice_index (t := go.uint64) ns (sint.Z (W64 0)) _ mm.id) $$ [Hns] as Hns
    · iframe Hns; ipureintro; exact ⟨by decide, by change sint.Z (W64 0) < (1:Int); decide⟩
    try wp_auto
    ihave #Hraftpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
    · iPkgInit
    wp_apply (RaftLink.confChangeTypeEnum (W32 0)) $$ Hraftpb as %pt Hpt
    try wp_auto
    wp_apply (wp_marshalConfChange cc_ptr pt «$v1_ptr» cs mm.id (apply.memberEnc mm) hctx)
      $$ [$Hproto $cc $Hpt $«$v1» $Hctx] as %ds ⟨Hds, %hds⟩
    try wp_auto
    wp_apply (RaftLink.entryTypeEnum (W32 1)) $$ Hraftpb as %py Hpy
    try wp_auto
    ihave %hel := ownSlice_len _ _ _ $$ Hes
    have hel1 : sint.nat es.len = 1 := hel.1.symm
    have hce : sint.Z (W64 (↑(0:Nat))) < sint.Z es.len := by word
    simp only [show 0 ≤ sint.Z (W64 (↑(0:Nat))) by decide, hce, _root_.and_self]
    iapply wp_fupd
    simp only [show W64 (↑(0:Nat)) + W64 1 = W64 1 by decide]
    imod (firstEntry_ro «$r0_ptr» «$v1_ptr» «$v2_ptr» py ds mm.id (apply.memberEnc mm) hds)
      $$ [$«$r0» $«$v1» $«$v2» $Hpy $Hds] with Hentry
    wp_apply (wp_store_slice_index (t := go.GoType.PointerType raftpb.Entry.ty) es (sint.Z (W64 0))
      _ «$r0_ptr») $$ [Hes] as Hes
    · iframe Hes; ipureintro; exact ⟨by decide, by change sint.Z (W64 0) < (1:Int); decide⟩
    try wp_auto
    simp only [Nat.zero_add, Nat.one_ne_zero, ↓reduceIte, List.set_cons_zero]
    iframe ents nodeIDs Hpsl
    iexists «$r0_ptr»
    iframe Hes Hns
    try imodintro
    iexact Hentry
  iintro ⟨ents, nodeIDs, Hcase⟩ Hpsl
  simp only [List.length_singleton, Nat.one_ne_zero, ↓reduceIte]
  icases Hcase with ⟨%ep, Hes, Hns, #Hentry⟩
  try wp_auto
  have hle : sint.Z psl.len = 1 := by word
  try simp only [hle, show 0 ≤ sint.Z (W64 0) by decide, show sint.Z (W64 0) < 1 by decide, _root_.and_self]
  try wp_auto
  icases ownSlice_elem_acc (sint.Z (W64 0)) (Peer.mk mm.id cs) psl (DFrac.own 1) _
    (by decide) (by rfl) $$ Hpsl with ⟨Hpeer, -⟩
  try wp_auto
  -- The single entry determines the hard state and snapshot index.
  ihave %hes := ownSlice_len _ _ _ $$ Hes
  have hes1 : es.len = W64 1 := by
    have h : sint.nat es.len = 1 := hes.1.symm
    word
  simp only [hes1]
  ipersist Hes
  iapply wp_fupd
  imod (firstHardState_ro hardState_ptr «$v0_ptr» «$v1_ptr» «$v2_ptr» mm.id)
    $$ [$hardState $«$v0» $«$v1» $«$v2»] with #Hhs
  wp_apply (wp_firstSave w lg parent name metadata mm.id cid (apply.memberEnc mm)
      hardState_ptr es ep ino hctx hctxlen hne.on)
    $$ [$Hwalpkg $Hi $Hw $Hhs $Hes $Hentry] as Hsaved
  try wp_auto
  iapply wp_fupd
  imod (ownFirstSnapshot snapshot_ptr «$v0_ptr» «$v1_ptr» «$r0_ptr» ns mm.id)
    $$ [$snapshot $«$v0» $«$v1» $«$r0» $Hns] with Hss
  have hss := wp_saveSnapshot (GF := GF) R jp J' parent name qp a x w lg metadata mm.id cid (apply.memberEnc mm) ino «$r0_ptr» snapshot_ptr hne
  unfold finalSnapshot at hss
  wp_apply hss
    $$ [$Hwalpkg $Hi $Hpub $Hsaved $Hss] as ⟨Hpub, -, Hfinal⟩
  try wp_auto
  wp_apply (wp_close R jp J' parent name qp a x w lg metadata mm.id cid (apply.memberEnc mm) ino hne)
    $$ [$Hwalpkg $Hi $Hpub $Hfinal] as ⟨Hclosed, Hdur⟩
  try wp_auto
  have hdb : Restore.membership D [] [] [mm] =
      apply.bkPut (schema.withMemBkts D) go!"members" (apply.memberKey mm.id) (apply.memberEnc mm) := rfl
  rw [← hdb]
  wp_apply (wp_trimCloseWith γ be (Restore.membership D [] [] [mm]) trimP (fun _ => rfl)
    _ _ (loanBPath_join R parent γ.db (child sd go!"db") (Restore.membership D [] [] [mm]) hne)) $$ [$Hbackend $HBS $Hstop $Ho $Hrb $Hbp] as Hdb
  try wp_auto
  repeat imodintro
  wp_auto
  try imodintro
  iapply HΦ
  isplit
  · ipureintro; exact hctx
  iframe Hhs Htok Hlog Hsnap Hsize Hdb Hwal
  icases reclaimParent R jp J' parent name qp a x hname $$ [$Hclosed $Hp $Hpc]
    with ⟨Hp, Hpc, %hb, %h0, %seq, Hb, H0, -, %hh⟩
  iunfold restoredWal
  iframe Hp Hpc
  iexists J', ino, hb, ht', h0, x
  iframe Hb Htmp H0 Hlb' Hnames Hdur
  ipureintro; exact ⟨hh.1, hh.2.1, ht0, hh.2.2⟩
end Perennial.EtcdGrove.restore
