/- Restore a one-member database into an existing empty data directory. -/
module
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.RestoreClusterLinked
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.RestoreJoinLinked
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.RestoreExistsLinked
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.RestoreURLsLinked
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.RestoreFreshBodyLinked
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.RestoreEmptyLinked
public import Proof.go_etcd_io.etcd.server.v3.verify.VerifyIfEnabledLinked
public import Proof.go_etcd_io.etcd.pkg.v3.netutil.ParsePeerURL
public import Proof.go_etcd_io.etcd.client.pkg.v3.types.NewURLs
@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.restore
open WalFs WalEnc Iris Iris.BI Iris.ProgramLogic Iris.ProofMode Fs backend backend.SnapshotPipe
open go_etcd_io.etcd.api.v3
open _root_.Perennial.go_etcd_io.raft.v3
open go_etcd_io.etcd.etcdutl.v3.snapshot go_etcd_io.etcd.server.v3.etcdserver.api
open _root_.Perennial.go_etcd_io.etcd.server.v3.storage

set_option maxHeartbeats 14000000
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




def singleConfig (source root name url token : GoString) (peers : GoSlice) (size : w64) : RestoreConfig :=
  ⟨source, name, root, go!"", peers, name ++ go!"=" ++ url, token, false, size, W64 0, false⟩

def singleMember (name url token : GoString) :=
  membership.memberOfURLs name [netutil.peerURLOf url] token

theorem v3Manager.Restore.wp_proof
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
    (name url token : GoString) (peers : GoSlice)
    (hcomma : W8 44 ∉ name) (heq : W8 61 ∉ name) (hurl : types.plainPeerURL url)
    (hip : netutil.ipv4HostPort (netutil.peerURLOf url).Host')
    (hurllen : url.length + name.length + 2 < 2 ^ 61)
    (hnz : (singleMember name url token).id ≠ W64 0)
    (hempty : hr.cur = ∅) (hroot : root ≠ [])
    (henv : Fs.fsEnv (L := hG.goose_localGS) go!"ETCD_VERIFY" = go!"")
    (hfips : crypto.fips140.GodebugFips140Off)
    (hk : callKey R d = callKey R root)
    (hwd : PathFits (child (child root go!"member") go!"wal")) (hwt : PathFits (child (child (child root go!"member") go!"wal") go!".touch"))
    (hshort : (child (child root go!"member") go!"wal").length < 2 ^ 59)
    (htmp : PathFits (child (child root go!"member") (tmpName go!"wal")))
    (htt : PathFits (child (child (child root go!"member") (tmpName go!"wal")) go!".touch"))
    (hts : PathFits (child (child (child root go!"member") (tmpName go!"wal")) (walFileName 0 0)))
    (hpf : PathFits (child (child (child root go!"member") go!"wal") (pipeTmp 0)))
    (hctxlen : (apply.memberEnc (singleMember name url token)).length ≤ 2 ^ 20) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.etcdutl.v3.snapshot ∗
     s ↦ ({ (zero_val v3Manager) with lg' := lg } : v3Manager) ∗ peers ↦* [url] ∗
     ⌜EtcdVerifyOff (GF := GF)⌝ ∗ threadTok ∗
     zapLoggerOk lg ∗ osInv ∗ osSharedInv R ∗ osAboveInv ∗ ⧖ T ∗
     osPathS R d (DFrac.own qd) j ∗ osCallPerm (callKey R d) 1 ∗
     osNames j (.only [b]) (DFrac.own 1) ht ∗
     osMeta i (DFrac.own 1) m.synced ∗ osBytes i 0 (DFrac.own 1) (file.map durB) ∗
     osPathS R root (.own qr) jr ∗ osNames jr (.except []) (.own 1) hr }}
    (App (Val (s @!! go.GoType.PointerType v3Manager.ty @!! go!"Restore"))
      (Val #(singleConfig (child d b) root name url token peers size)))
  {{ (err : GoInterface), RET #err;
     ⌜err ≠ GoInterface.nil⌝ ∨ (∃ jp : Ino,
       restoreDone s lg (child (child root go!"member") go!"snap") (child (child root go!"member") go!"wal")
         (child root go!"member") go!"wal" size R jp D id
         (membership.clusterIdOf [(singleMember name url token).id]) (singleMember name url token)) }} := by
  wp_start as ⟨Hs, Hpeers, %hoff, Htok, #Hlg, #Hi, #Hsi, #Ha, HT, Hd, Hc, Hn, Hm, Hb, Hr, Hrn⟩
  ihave #Htypes : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types $$ []
  · iPkgInit
  wp_auto
  wp_apply types.NewURLs.wp_proof peers (.own 1) [url] (by simp) (by simpa using hurl)
    $$ [$Htypes $Hpeers] as %ps %uvs ⟨-, Hps, %hps⟩
  try wp_auto

  obtain ⟨up, hup⟩ := List.length_eq_one_iff.mp hps.1
  obtain ⟨_, hstr, hp⟩ := hps.2 up (by simp [hup])
  simp only [List.mem_singleton] at hstr
  subst uvs
  rw [hstr] at hp
  have eu := netutil.parsedPeerURL_unique url up (netutil.peerURLOf url) hp (netutil.peerURLOf_parsed url hurl)
  subst up
  wp_apply types.NewURLsMap.wp_readOnlyOne name url hcomma heq hurl hurllen $$ [$Htypes] as %mp %sl ⟨#Hmp, #Hurls, %hmapok⟩
  obtain ⟨hdom, hplain, hstr, hlenMap⟩ := hmapok
  try wp_auto
  ipersist Hps
  ipersist srv
  iStructNamedSuffix srv "F"
  ihave #Hconfig : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
  · iPkgInit
  let cv : go_etcd_io.etcd.server.v3.config.ServerConfig :=
    { (zero_val go_etcd_io.etcd.server.v3.config.ServerConfig) with Name' := name, PeerURLs' := ps, InitialPeerURLsMap' := mp, Logger' := lg, InitialClusterToken' := token }
  wp_apply (config.ServerConfig.wp_VerifyBootstrap srv_ptr cv ((∅ : GMap GoString GoSlice).insert name sl)
    (fun _ => [netutil.peerURLOf url]) [netutil.peerURLOf url]
    (by rw [hdom]; simp) (by intro k _ u hu; simp only [List.mem_singleton] at hu; subst u; exact hplain)
    hlenMap (fun _ => config.advOk_single _ hplain hip)) $$ [] as %err %herr
  · iframe #
  try wp_auto
  rcases herr with hfail | ⟨rfl, _⟩
  · cases err
    rotate_left
    · exact absurd rfl hfail
    wp_auto
    iapply HΦ
    ileft
    ipureintro; exact hfail
  try wp_auto
  ihave #HmemPkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership $$ []
  · iPkgInit
  wp_apply (wp_NewClusterFromURLsMap membership.wp_newClusterOptsNone membership.wp_NewMember
    membership.RaftCluster.wp_genID lg token name mp ((∅ : GMap GoString GoSlice).insert name sl)
    (fun _ => [netutil.peerURLOf url]) hdom hfips
    (by intro u hu; simp only [List.mem_singleton] at hu; subst u; exact hplain) hnz
    (by simp) (by simp [hstr]; omega)) $$ [$HmemPkg $Hlg $Hmp $Hurls]
    as %c ⟨-, %ms, Hbe, Hmu, Hmem, #Hclg, #Hcid, #Hlid⟩
  try wp_auto
  wp_if_destruct
  · contradiction
  try wp_auto
  ihave #Hfu : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil $$ []
  · iPkgInit
  have hfit := pathFits_of_child hparent
  isimp only [hk] at Hc
  wp_apply (wp_ExistDir root R jr qr hne hfit) $$ [$Hfu $Hi $Hsi $Hr $Hc] as ⟨Hr, Hc⟩
  try wp_auto
  wp_apply (wp_DirEmpty root R jr qr hr hempty hne hfit) $$ [$Hfu $Hi $Hsi $Hr $Hc $Hrn] as ⟨Hr, Hc, Hrn⟩
  try wp_auto
  icases osPathS_cleanAbs_keep R _ _ jr $$ Hr with ⟨Hr, %hc⟩
  ihave #Hfp : isPkgInit (PROP := IProp GF) pkg_id.path.filepath $$ []
  · iPkgInit
  wp_apply wp_slice_literal (V := GoString) [root, go!"member", go!"wal"]
  isplitr
  · ipureintro; rfl
  iintro %wl ⟨Hwl, -⟩
  try wp_auto
  wp_apply wp_joinMember root go!"wal" hc (by decide) (by omega) _ $$ [$Hfp $Hwl]
  try wp_auto
  wp_apply wp_slice_literal (V := GoString) [root, go!"member", go!"snap"]
  isplitr
  · ipureintro; rfl
  iintro %ss ⟨Hss, -⟩
  try wp_auto
  wp_apply wp_joinMember root go!"snap" hc (by decide) hsnap _ $$ [$Hfp $Hss]
  try wp_auto
  ihave #Hz : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  wp_apply zap.String.wp_proof $$ [$Hz] as %f1 -
  try wp_auto
  wp_apply zap.String.wp_proof $$ [$Hz] as %f2 -
  try wp_auto
  wp_apply zap.String.wp_proof $$ [$Hz] as %f3 -
  try wp_auto
  wp_apply zap.String.wp_proof $$ [$Hz] as %f4 -
  try wp_auto
  wp_apply zap.Uint64.wp_proof $$ [$Hz] as %f5 -
  try wp_auto
  wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f1, f2, f3, f4, f5]
  isplitr
  · ipureintro; rfl
  iintro %fs -
  try wp_auto
  wp_apply walfs.zap.Logger.wp_Info lg _ _ $$ [$Hz $Hlg]
  try wp_auto
  iStructNamedSuffix Hs "M"
  imod osNames_splitAt R jr go!"member" hr CoPset.subseteq_top $$ Hsi Hrn with ⟨Hrm, -⟩
  isimp only [← hk] at Hc
  have hfresh : (hr.restrict jr (.only [go!"member"])).cur !! go!"member" = none := by
    simp only [NamesH.restrict, hempty]; rfl
  wp_apply (v3Manager.saveDB.wp_withDirectory s lg d b (child root go!"member") go!"snap"
    R j i qd 1 ht m file hb hi hlen hne hdb hsnap htouch D T digest him hashState hcmp hNew
    size id v hsize hmem hrem _ _ (createSameRoot lg R jr d root qr _ hsnap hfresh hne htouch hk))
    $$ [lgM srcDbPathM snapDirM skipHashCheckM initialMmapSizeM Htok HT Hd Hc Hn Hm Hb Hr Hrm]
    as %dbErr Hres
  · iunfold newMemberDir
    iframe; iframe #
    ipureintro; exact hoff
  icases Hres with (%hbad | ⟨%he, %hclean, Hlog, Hsnap, Hsize, -, Hsrc, Htok,
    %jp, Hfree, %a, Hp, Hpc, Hfile⟩)
  · cases dbErr
    rotate_left
    · exact absurd rfl hbad
    wp_auto
    iapply HΦ
    ileft
    ipureintro; exact hbad
  subst dbErr
  try wp_auto
  iunfold walNamesFree at Hfree
  icases Hfree with ⟨%hw, %hx, Hw, Hx, %hwfree⟩
  let mm := singleMember name url token
  let cid := membership.clusterIdOf [mm.id]
  let sd := child (child root go!"member") go!"snap"
  let parent := child root go!"member"
  wp_apply (v3Manager.saveWALAndSnap.wp_proof ms mm (by simp [mm, singleMember, membership.memberOfURLs])
    cid (W64 0) s lg c sd (D.insert mvcc.membersBI.name ∅) size GoInterface.nil hclean hsnap hsize
    R parent go!"wal" jp a hw (by decide) hwfree.1 hne hparent hwd hwt hx hwfree.2
    hshort htmp htt hts hpf hctxlen)
    $$ [Hlog Hsnap Hsize walDirM nameM clM Hbe Hmu Hmem Htok Hfile Hp Hpc Hw Hx]
    as %h ⟨%hctx, #Hhs, Htok, Hwal, Hlog, Hsnap, Hsize, Hdb, Hfile⟩
  · iframe; iframe #
    isplitr
    · isimp only [cid, mm, singleMember, membership.memberOfURLs]
      iexact Hcid
    ipureintro; exact hoff
  try wp_auto
  ihave #Hpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
  · iPkgInit
  ihave #Hro := hsROC_hsRO h (firstHardState mm.id) $$ Hhs
  wp_apply RaftLink.hardGetCommit.1 h (firstHardState mm.id) $$ [$Hpb $Hro]
  try wp_auto
  wp_apply RaftLink.hardGetTerm.1 h (firstHardState mm.id) $$ [$Hpb $Hro]
  try wp_auto
  imod restoredWal_named R parent go!"wal" jp a mm.id cid (apply.memberEnc mm) hctx hctxlen
    $$ Hsi Hfile with ⟨Hperm, Hnamed⟩
  have split := osCallPerm_split (L := hG.goose_localGS) (callKey R parent) (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at split
  icases split.1 $$ Hperm with ⟨Hperm, Hread⟩
  ihave Hdb := loanFile_fileHolds R parent _ _ (1 : Qp).half hne $$ [$Hdb $Hperm]
  wp_apply (v3Manager.updateCIndex.wp_proof s lg sd
      (Restore.membership (D.insert mvcc.membersBI.name ∅) [] [] [mm]) size (W64 1) (W64 1)
      hclean hsnap hsize (by decide) (by decide)) $$ [Hlog Hsnap Hsize Htok Hdb]
    as ⟨Hlog, Hsnap, Hsize, Htok, Hdb⟩
  · iframe; iframe #
    ipureintro; exact hoff
  try wp_auto
  wp_apply zap.String.wp_proof $$ [$Hz] as %g1 -
  try wp_auto
  wp_apply zap.String.wp_proof $$ [$Hz] as %g2 -
  try wp_auto
  wp_apply zap.String.wp_proof $$ [$Hz] as %g3 -
  try wp_auto
  wp_apply zap.String.wp_proof $$ [$Hz] as %g4 -
  try wp_auto
  wp_apply zap.Uint64.wp_proof $$ [$Hz] as %g5 -
  try wp_auto
  wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [g1, g2, g3, g4, g5]
  isplitr
  · ipureintro; rfl
  iintro %fs -
  try wp_auto
  wp_apply walfs.zap.Logger.wp_Info lg _ _ $$ [$Hz $Hlg]
  try wp_auto
  ihave #Hverify : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.verify $$ []
  · iPkgInit
  wp_apply VerifyIfEnabled.wp_proof _ henv $$ [$Hverify]
  try wp_auto
  iapply HΦ
  iright
  iexists jp
  iunfold restoreDone
  have hout : indexed (Restore.membership (D.insert go!"members" ∅) [] [] [mm]) (W64 1) (W64 1) =
      restoredData D id mm := by
    change indexed (Restore.membership (D.insert mvcc.membersBI.name ∅) [] [] [mm])
      (W64 ([mm].length : Int)) (W64 1) = _
    rw [indexed_membership _ _ _ _ (by simp), trimRewritten D id v hmem [mm]]
    rfl
  isimp only [hout] at Hdb
  iframe Hlog Hsnap Hsize Hwal Htok Hdb Hread
  isplit
  · ipureintro
    exact ⟨Restore.history_eq _ _ _ _, Restore.index D [types.idStr id] [] [mm] (by simp) (by simp)⟩
  iexists a
  iexact Hnamed

end Perennial.EtcdGrove.restore
