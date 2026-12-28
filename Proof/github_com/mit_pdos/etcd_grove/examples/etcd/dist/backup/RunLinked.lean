/- The translated Go workload runs Save and Restore on a single source.
It compares the ordered database records of the two files. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.putget.Defs
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.ApiResults
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.backup.copyImageLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.backup.historyOpenLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.backup.FilesLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.backup.checkHistory
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintSnapshotRestoreLinked
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.NewV3
public import Proof.go_uber_org.zap.NewNop
public import Proof.go_etcd_io.etcd.client.pkg.v3.verify.Env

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
variable [go.BasicIntoValInj] [ExtSemantics Fs.fsExt] [FsSemOk] [HasExt Fs.fsExt]
open EtcdPb Net etcd_dist client
variable [go_etcd_io.etcd.etcdutl.v3.snapshot.Assumptions]

variable [HasExt clockExt] [HasExt reflectExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]

variable [go_etcd_io.etcd.server.v3.etcdserver.Assumptions] [HasExt idIssueExt]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [HasExt netExt] [π : NetProtoGS]

open CorruptionCheck
variable [github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.Assumptions]
set_option synthInstance.maxHeartbeats 400000


open github_com.mit_pdos.etcd_grove.examples.etcd.dist
variable [backup.Assumptions]
local notation "srcName" => go!"db"
local notation "outName" => go!"out"
local notation "peerURL" => go!"http://127.0.0.1:2381"
local notation "memberName" => go!"copy"

/-- For a single voter with auth disabled, this checks the ordered history in
the downloaded file against the offline restore. The checksum implementations
are explicit parameters. Only a Save error can return false. This proof gives no
freshness guarantee relative to the last write. The process starts with no proxy variable set (`henvp`; #102,
2026-12-25): the client passes no `WithNoProxy()`. -/
theorem wp_backupRun
    (kf : w64 → Option GName) (c : ClusterNames) (dep : Deployment) (hd : dep.WellFormed)
    (i : Nat) (m : Member) (hm : dep.members[i]? = some m)
    (st : OsState) (d : GoString) (j jr : Ino)
    (hi : FsInit st) (hdir : (d, j) ∈ st.fs.roots)
    (hout : st.fs.treeDur.entry j outName = some (.dir jr))
    (hem : ∀ x, st.fs.treeDur.entry jr x = none)
    (hb : NameOk srcName) (hp : st.fs.treeDur.entry j (srcName ++ go!".part") = none)
    (habs : st.fs.treeDur.entry j srcName = none)
    (hbef : st.fs.treeDur.entry j go!"before" = none)
    (hclean : FsNoErr) (hpath : PathFits (child d srcName))
    (hfits : PathFits (child d (srcName ++ go!".part")))
    [_root_.Perennial.reflect.Assumptions]
    [FuncUnfold _root_.Perennial.crypto.sha256.New [] Sha256Stream.newImpl]
    [MethodUnfold Sha256Stream.receiver go!"Write" Sha256Stream.writeImpl]
    [MethodUnfold Sha256Stream.receiver go!"Sum" Sha256Stream.sumImpl]
    (hconn : go.typeSetContains Sha256Stream.receiver _root_.Perennial.syscall.Conn.ty = false)
    (hread : go.typeSetContains Sha256Stream.receiver _root_.Perennial.io.ReaderFrom.ty = false)
    (hsnap : (child (child (child d outName) go!"member") go!"snap").length < 2 ^ 60)
    (hparent : PathFits (child (child d outName) go!"member"))
    (htouch : PathFits (child (child (child (child d outName) go!"member") go!"snap") go!".touch"))
    (hcomma : W8 44 ∉ memberName) (heq : W8 61 ∉ memberName) (hurl : types.plainPeerURL peerURL)
    (hip : netutil.ipv4HostPort (netutil.peerURLOf peerURL).Host')
    (hurllen : (peerURL).length + (memberName).length + 2 < 2 ^ 61)
    (hnz : (singleMember memberName peerURL memberName).id ≠ W64 0)
    (henv : Fs.fsEnv (L := hG.goose_localGS) go!"ETCD_VERIFY" = go!"")
    (henvp : ∀ k ∈ http.proxyEnvKeys, Fs.fsEnv (L := hG.goose_localGS) k = go!"")
    (hfips : crypto.fips140.GodebugFips140Off)
    (hwd : PathFits (child (child (child d outName) go!"member") go!"wal")) (hwt : PathFits (child (child (child (child d outName) go!"member") go!"wal") go!".touch"))
    (hshort : (child (child (child d outName) go!"member") go!"wal").length < 2 ^ 59)
    (htmp : PathFits (child (child (child d outName) go!"member") (tmpName go!"wal")))
    (htt : PathFits (child (child (child (child d outName) go!"member") (tmpName go!"wal")) go!".touch"))
    (hts : PathFits (child (child (child (child d outName) go!"member") (tmpName go!"wal")) (walFileName 0 0)))
    (hpf : PathFits (child (child (child (child d outName) go!"member") go!"wal") (pipeTmp 0)))
    (hctxlen : (apply.memberEnc (singleMember memberName peerURL memberName)).length ≤ 2 ^ 20) :
  isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.etcdutl.v3.snapshot ∗ threadTok ∗
    Net.fsStartResG hG.goose_localGS st ∗
    snapshotAddrAt (G := hG.goose_globalGS) kf c m.client (dep.ids.getD i (W64 0)) Sha256Stream.digest ⊢
  WP (App (App (Val (@! backup.Run)) (Val #m.client)) (Val #d)) {{ v, ∃ ok : Bool, ⌜v = #ok⌝ }} := by
  iintro ⟨#Hpkg, Htok, Hfs, #Haddr⟩
  have hep : Net.addrOk m.client = true :=
    hd.addrs.2 _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨m, List.mem_of_getElem? hm, m.client_mem_addrs⟩))

  wp_func_call
  wp_auto
  wp_apply zap.NewNop.wp_proofEmpty as %lg ⟨#Hlg, #Hname⟩
  try wp_auto
  wp_apply NewV3.wp_proof lg $$ [$Hpkg] as %s Hs
  try wp_auto
  wp_apply context.wp_Background
  try wp_auto
  wp_apply (client.wp_WithTimeout_bg context.WithTimeoutBackground.wp_proof context.wp_ErrAny
    rpctypesEtcdError_asTarget (W64 30 * W64 1000000000)) as %ci %cd %cancel ⟨#Hcancel, #Hctx, -, #Hci, -⟩
  try wp_auto
  wp_apply wp_slice_literal
  try (isplitr; (ipureintro; rfl))
  iintro %eps ⟨Heps, -⟩
  simp only [go.arrayLiteralSize, List.foldl]
  imod ownSlice_persist _ _ _ $$ Heps with #Heps
  try wp_auto
  iapply fupd_wp
  imod snapshotFilesBefore_start st d srcName outName go!"before" j jr hi hdir hout hem hp habs hbef (by decide) (by decide) $$ Hfs with
    ⟨%hs, %ht, %hr, %hc, %hf, #Hi, #Hsi, Hd, Hc, Ha, Hb, #Habove, Hr, Hrn, %hfresh, Hbefore⟩
  obtain ⟨hpart, hdb, hempty, hroot, hk⟩ := hf
  imodintro
  let V := Classical.choice (etcd_putget_dist.wenv_nonempty (GF := GF) mvcc.api.mvccApi_names_nonempty_law_holds)
  haveI : ThreadBoundLe GF (2 ^ 30) := ⟨Nat.le_trans (ThreadBoundLe.le (GF := GF) (2 ^ 29)) (by decide)⟩
  rw [show d ++ go!"/db" = child d srcName from rfl]
  wp_apply (SnapshotPipe.v3Manager.Save.wp_at_member (GF := GF) (hG := hG) kf c (dep.ids.getD i (W64 0))
    s lg { Endpoints' := slice.mk eps (W64 (max (max (0 + 1) 0) 0)) (W64 (max (max (0 + 1) 0) 0)),
             AutoSyncInterval' := 0, DialTimeout' := 0, DialKeepAliveTime' := 0, DialKeepAliveTimeout' := 0,
             MaxCallSendMsgSize' := 0, MaxCallRecvMsgSize' := 0, TLS' := null, Username' := [], Password' := [],
             Token' := [], RejectOldCluster' := false, DialOptions' := slice.nil, Context' := GoInterface.nil,
             Logger' := lg, LogConfig' := null, PermitWithoutStream' := false, MaxUnaryRetries' := 0,
             BackoffWaitBetween' := 0, BackoffJitterFraction' := 0 } m.client d srcName st.fs.roots j 1 hs ht
    hb hpart hdb ci V rfl hep hclean hpath hfits cd Sha256Stream.digest)
    $$ [Hs Htok Hd Hc Ha Hb] as %vs %err ⟨Hs, Htok, Hres⟩
  · ihave #Htracing : tracingOff (GF := GF) $$ []
    · iapply _root_.Perennial.go_etcd_io.etcd.etcdutl.v3.snapshot.tracingOff_of_init
      iPkgInit
    iframe; iframe #
    iunfold clientCfgOk
    simp only
    iframe #
    isplitr
    · iexists 0
      isplitl []
      · iapply noProxyOptsAt_nil
      -- (#102, 2026-12-25) no proxy variable in the process's start environment
      iunfold clientDirect
      iright; iright
      iunfold http.noProxyEnv
      ipureintro; exact Fs.envIs_of henvp
    ipureintro
    exact ⟨plainEndpoints_singleton _ (addrOk_plainEndpoint hep), trivial, trivial, trivial, by change sint.Z (W64 0) ≤ 0; decide, by change sint.Z (W64 0) ≤ 0; decide, trivial, rfl⟩
  wp_apply Hcancel
  icases Hres with (%he | ⟨%he, Hd, Hc, %cid, %mid, %D, %T, Hpub, %hboot⟩)
  · cases err with
    | nil => exact absurd rfl he
    | ok _ => wp_auto; iexists false; ipureintro; rfl
  subst err
  wp_auto
  iunfold published at Hpub
  icases Hpub with ⟨%γ, %xs, Hfile, #HT, %hattr⟩
  iunfold savedAt at Hfile
  icases Hfile with ⟨%hs', %ht', %ino, %mt, %eof, %resp, Hpart, Hsrc, Hmeta, Hbytes, Heof, Hend, %hfile⟩
  ihave #Hos : isPkgInit (PROP := IProp GF) pkg_id.os $$ []
  · iPkgInit
  rw [show d ++ go!"/before" = child d go!"before" from rfl]
  have hbefore : PathFits (child d go!"before") := by
    apply pathFits_child (pathFits_of_child hfits).2 (by decide)
    have h := hfits.1
    simp [child] at h
    simp
    omega
  wp_apply (etcd_dist.backup.copyImage.wp_proof d srcName go!"before" st.fs.roots j ino 1 1 ht' hc mt (payload xs)
    hb hfile.2.1 hfile.2.2.1 hclean hpath (by decide) D T Sha256Stream.digest hattr.2.2 hfresh hbefore)
    $$ [$Hos $Hi $Hsi $HT $Hd $Hc $Hsrc $Hmeta $Hbytes $Hbefore]
    as %copied ⟨Hd, Hc, Hsrc, Hmeta, Hbytes, Hcopy⟩
  icases Hcopy with ⟨%hy, %ib, %hcb, %hnew, Hnew, Himage⟩
  subst copied
  wp_auto
  ihave Hpub : published srcName j cid mid Sha256Stream.digest vs D T $$ [Hpart Hsrc Hmeta Hbytes Heof Hend]
  · iunfold published
    iexists γ, xs
    iframe HT
    isplitl
    · iunfold savedAt
      iexists hs', ht', ino, mt, eof, resp
      iframe
      ipureintro; exact hfile
    ipureintro; exact hattr
  ihave #Hschema : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  ihave #Hbolt : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt $$ []
  · iPkgInit
  ihave Hnh : bbolt.nameHolds hcb go!"before" D $$ [Himage]
  · iunfold bbolt.nameHolds
    ileft; iexists ib; iframe
    ipureintro; exact hnew.1
  ihave Hopen := historyOpen_named st.fs.roots d go!"before" (.own 1) j 1 hcb D (by decide) hclean hbefore
    $$ [$Hbolt $Hi $Hsi $Hd $Hc $Hnew $Hnh]
  icases (threadTok_level0 (GF := GF)).1 $$ Htok with ⟨Hlev, Hrest⟩
  rw [show d ++ go!"/before" = child d go!"before" from rfl]
  wp_apply wp_history (child d go!"before") D
    (iprop(osPathS st.fs.roots d (.own 1) j ∗ osCallPerm (callKey st.fs.roots d) 1))
    $$ [$Hschema $Hlev $Hopen] as %a %ok ⟨Hlev, Hread⟩
  icases Hread with ⟨%ha, Hrows, Hd, Hc⟩
  obtain ⟨rfl, ha⟩ := ha
  ihave Htok := (threadTok_level0 (GF := GF)).2 $$ [$Hlev $Hrest]
  wp_auto
  wp_apply wp_slice_literal
  try (isplitr; (ipureintro; rfl))
  iintro %peers ⟨Hpeers, -⟩
  simp only [go.arrayLiteralSize, List.foldl]
  wp_auto
  obtain ⟨hashState, hNew⟩ := BackupChecks.accumulator (GF := GF) (hG := hG) hconn hread
  have hcmp := BackupChecks.compare (GF := GF) (hG := hG)
  rw [show d ++ go!"/out" = child d outName from rfl]
  have hcfg :
      (⟨child d srcName, memberName, child d outName, [],
        slice.mk peers (W64 (max (max (0 + 1) 0) 0)) (W64 (max (max (0 + 1) 0) 0)),
        go!"copy=http://127.0.0.1:2381", memberName, false, 0, 0, false⟩ : RestoreConfig) =
      singleConfig (child d srcName) (child d outName) memberName peerURL memberName
        (slice.mk peers (W64 1) (W64 1)) (W64 0) := by rfl
  rw [hcfg]
  wp_apply (v3Manager.Restore.wp_fromDownload (GF := GF) (hG := hG) s lg d srcName (child d outName)
    st.fs.roots j jr 1 1 hr hb hclean hpath hsnap hparent htouch cid mid Sha256Stream.digest vs D T
    hashState hcmp hNew (W64 0) (by decide) memberName peerURL memberName (slice.mk peers (W64 1) (W64 1))
    hcomma heq hurl hip hurllen hnz hempty hroot henv hfips hk hwd hwt hshort htmp htt hts hpf hctxlen)
    $$ [Hs Htok Hpeers Hd Hc Hpub Hr Hrn] as Hres
  · iframe; iframe #
    ipureintro; exact ⟨etcdVerifyOff_of_env henv, hboot⟩
  icases Hres with ⟨%jp, %old, %hpres, Hdone⟩
  iunfold restoreDone at Hdone
  icases Hdone with ⟨-, -, -, -, Htok, Hout, %hmeta, -⟩
  let restored := restoredData D old (singleMember memberName peerURL memberName)
  let dest := child (child (child (child d outName) go!"member") go!"snap") go!"db"
  rw [show d ++ go!"/out/member/snap/db" = dest by simp [dest, child, slashB, List.append_assoc]]
  wp_apply wp_historyStat dest restored hmeta.2 $$ [$Hout] as %fi %statErr ⟨%he, Hout⟩
  subst statErr
  wp_auto
  ihave Hopen := historyOpen_file dest restored $$ [$Hbolt $Hout]
  icases (threadTok_level0 (GF := GF)).1 $$ Htok with ⟨Hlev, -⟩
  have hequal : Restore.history restored = Restore.history D := hpres.2.1
  wp_apply wp_history dest restored iprop(True)
    $$ [$Hschema $Hlev $Hopen] as %z %ok ⟨-, Hread⟩
  icases Hread with ⟨%hz, Hz, -⟩
  obtain ⟨rfl, hz⟩ := hz
  wp_auto
  isimp only [hequal] at Hz
  rw [hequal] at hz
  cases a with | mk present before =>
    cases z with | mk flag after =>
      simp only at ha hz
      subst present flag
      wp_apply wp_checkHistory _ before after _ _ _ $$ [$Hrows $Hz] as -
      iexists true
      ipureintro; rfl

end Perennial.EtcdGrove.restore
