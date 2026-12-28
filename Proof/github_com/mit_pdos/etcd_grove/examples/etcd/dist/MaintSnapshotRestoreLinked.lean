/- Save at the registered member. On success the caller may immediately
invoke Restore using the same manager and the downloaded file. -/
module
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.BackupChecks.Results
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintSnapshotBackupLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintSnapshotFilesLinked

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

variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
variable [go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]

variable [go_etcd_io.etcd.server.v3.etcdserver.Assumptions] [HasExt idIssueExt]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [HasExt netExt] [π : NetProtoGS]

/-- Save and offline Restore for the one-voter, auth-off service. The caller
supplies the member address, an empty target and explicit checksum library
bindings. After Save succeeds, Restore returns nil and preserves the downloaded MVCC history, log and
compaction state. No freshness relative to the last write is claimed. -/
theorem wp_save_restore
    (kf : w64 → Option GName) (c : ClusterNames) (dep : Deployment) (hd : dep.WellFormed)
    (i : Nat) (m : Member) (hm : dep.members[i]? = some m)
    (s lg : Loc) (cfg : go_etcd_io.etcd.client.v3.Config)
    (st : OsState) (d b out : GoString) (j jr : Ino)
    (hi : FsInit st) (hdir : (d, j) ∈ st.fs.roots)
    (hout : st.fs.treeDur.entry j out = some (.dir jr))
    (hem : ∀ x, st.fs.treeDur.entry jr x = none)
    (hb : NameOk b) (hp : st.fs.treeDur.entry j (b ++ go!".part") = none)
    (habs : st.fs.treeDur.entry j b = none)
    (ci : GoInterfaceOk) (V : WEnv GF)
    (hu : cfg.Username' = [])
    (hclean : FsNoErr) (hpath : PathFits (child d b))
    (hfits : PathFits (child d (b ++ go!".part")))
    (cd : context.ContextDesc (IProp GF))
    [_root_.Perennial.reflect.Assumptions]
    [FuncUnfold _root_.Perennial.crypto.sha256.New [] Sha256Stream.newImpl]
    [MethodUnfold Sha256Stream.receiver go!"Write" Sha256Stream.writeImpl]
    [MethodUnfold Sha256Stream.receiver go!"Sum" Sha256Stream.sumImpl]
    (hconn : go.typeSetContains Sha256Stream.receiver _root_.Perennial.syscall.Conn.ty = false)
    (hread : go.typeSetContains Sha256Stream.receiver _root_.Perennial.io.ReaderFrom.ty = false)
    (hsnap : (child (child (child d out) go!"member") go!"snap").length < 2 ^ 60)
    (hparent : PathFits (child (child d out) go!"member"))
    (htouch : PathFits (child (child (child (child d out) go!"member") go!"snap") go!".touch"))
    (size : w64) (hsize : sint.Z size ≤ 0xFFFFFFFFFFFF)
    (name url token : GoString) (peers : GoSlice)
    (hcomma : W8 44 ∉ name) (heq : W8 61 ∉ name) (hurl : types.plainPeerURL url)
    (hip : netutil.ipv4HostPort (netutil.peerURLOf url).Host')
    (hurllen : url.length + name.length + 2 < 2 ^ 61)
    (hnz : (singleMember name url token).id ≠ W64 0)
    (henv : Fs.fsEnv (L := hG.goose_localGS) go!"ETCD_VERIFY" = go!"")
    (hfips : crypto.fips140.GodebugFips140Off)
    (hwd : PathFits (child (child (child d out) go!"member") go!"wal")) (hwt : PathFits (child (child (child (child d out) go!"member") go!"wal") go!".touch"))
    (hshort : (child (child (child d out) go!"member") go!"wal").length < 2 ^ 59)
    (htmp : PathFits (child (child (child d out) go!"member") (tmpName go!"wal")))
    (htt : PathFits (child (child (child (child d out) go!"member") (tmpName go!"wal")) go!".touch"))
    (hts : PathFits (child (child (child (child d out) go!"member") (tmpName go!"wal")) (walFileName 0 0)))
    (hpf : PathFits (child (child (child (child d out) go!"member") go!"wal") (pipeTmp 0)))
    (hctxlen : (apply.memberEnc (singleMember name url token)).length ≤ 2 ^ 20) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.etcdutl.v3.snapshot ∗
      s ↦ ({ (zero_val v3Manager) with lg' := lg } : v3Manager) ∗ threadTok ∗ clientCfgOk cfg [m.client] ∗
      zapLoggerOk lg ∗ lg.[go_uber_org.zap.Logger, go!"name"] ↦□ go!"" ∗
      snapshotAddrAt (G := hG.goose_globalGS) kf c m.client (dep.ids.getD i (W64 0)) Sha256Stream.digest ∗
      ctxOk ci cd ∗ context.isContext ci cd ∗
      Net.fsStartResG hG.goose_localGS st ∗ peers ↦* [url] ∗ ⌜EtcdVerifyOff (GF := GF)⌝ }}
    (App (App (App (Val (s @!! go.GoType.PointerType v3Manager.ty @!! go!"Save"))
      (Val #(GoInterface.ok ci))) (Val #cfg)) (Val #(child d b)))
  {{ (vs : GoString) (err : GoInterface), RET (PairV #vs #err);
    ⌜err ≠ GoInterface.nil⌝ ∨ (⌜err = GoInterface.nil⌝ ∗
      ∃ (cid mid : w64) (D : Data) (T : Nat), ⌜bootImage D T⌝ ∗
        published b j cid mid Sha256Stream.digest vs D T ∗
        (published b j cid mid Sha256Stream.digest vs D T -∗
        WP (App (Val (s @!! go.GoType.PointerType v3Manager.ty @!! go!"Restore"))
          (Val #(singleConfig (child d b) (child d out) name url token peers size)))
        {{ v, ⌜v = #GoInterface.nil⌝ ∗
          (∃ (jp : Ino) (old : Option w64),
            ⌜sourceMembers D old ∧ Restore.history (restoredData D old (singleMember name url token)) = Restore.history D ∧
              ∃ L rev u, mvcc.api.mvccImageOk D L rev u ∧
                mvcc.api.mvccImageOk (restoredData D old (singleMember name url token)) L rev u⌝ ∗
            restoreDone s lg (child (child (child d out) go!"member") go!"snap") (child (child (child d out) go!"member") go!"wal")
              (child (child d out) go!"member") go!"wal" size st.fs.roots jp D old
              (membership.clusterIdOf [(singleMember name url token).id]) (singleMember name url token)) }})) }} := by
  obtain ⟨hashState, hNew⟩ := BackupChecks.accumulator (GF := GF) (hG := hG) hconn hread
  have hcmp := BackupChecks.compare (GF := GF) (hG := hG)
  haveI : ThreadBoundLe GF (2 ^ 30) := ⟨Nat.le_trans (ThreadBoundLe.le (GF := GF) (2 ^ 29)) (by decide)⟩
  have hep : Net.addrOk m.client = true :=
    hd.addrs.2 _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨m, List.mem_of_getElem? hm, m.client_mem_addrs⟩))
  iintro %Φ ⟨#Hpkg, Hs, Htok, Hcfg, #Hlg, #Hname, Haddr, Hctx, Hci, Hfs, Hpeers, %hoff⟩ HΦ
  iapply fupd_wp
  imod snapshotFiles_start st d b out j jr hi hdir hout hem hp habs $$ Hfs with
    ⟨%hs, %ht, %hr, %hf, #Hi, #Hsi, Hd, Hc, Ha, Hb, #Habove, Hr, Hrn⟩
  obtain ⟨hpart, hdb, hempty, hroot, hk⟩ := hf
  imodintro
  wp_apply (SnapshotPipe.v3Manager.Save.wp_at_member (GF := GF) (hG := hG) kf c (dep.ids.getD i (W64 0))
    s lg cfg m.client d b st.fs.roots j 1 hs ht
    hb hpart hdb ci V hu hep hclean hpath hfits cd Sha256Stream.digest)
    $$ [$Hpkg $Hs $Htok $Hcfg $Hlg $Hname $Haddr $Hctx $Hci $Hi $Hsi $Hd $Hc $Ha $Hb]
    as %vs %err ⟨Hs, Htok, Hres⟩
  iapply HΦ
  icases Hres with (He | ⟨He, Hd, Hc, %cid, %mid, %D, %T, Hpub, %hboot⟩)
  · ileft; iexact He
  iright; iframe He
  iexists cid, mid, D, T
  isplitr; · ipureintro; exact hboot
  isplitl [Hpub]; · iexact Hpub
  iintro Hpub
  wp_apply (v3Manager.Restore.wp_fromDownload (GF := GF) (hG := hG) s lg d b (child d out) st.fs.roots j jr 1 1 hr hb
    hclean hpath hsnap hparent htouch cid mid Sha256Stream.digest vs D T hashState hcmp hNew size hsize
    name url token peers hcomma heq hurl hip hurllen hnz hempty hroot henv hfips hk hwd hwt
    hshort htmp htt hts hpf hctxlen)
    $$ [Hs Htok Hpeers Hd Hc Hpub Hr Hrn] as Hres
  · iframe; iframe #
    ipureintro; exact ⟨hoff, hboot⟩
  isplitr; · ipureintro; rfl
  iExactEq Hres; rfl

end Perennial.EtcdGrove.restore
