/- A stable client runs etcdutl against one crash-restarting voter.
A failed Save skips Restore. The separate wp_save_restore theorem relates
the two successful calls to the same MVCC history. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintSnapshotDisk
public import GooseLang.Ext.Fs.PathFitsLemmas
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintSnapshotCallsLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintSnapshotBootLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.MaintSnapshotRobustLinked

@[expose] public section

set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 100000

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3
open go_etcd_io.etcd.server.v3.etcdserver etcdstart Sha256Stream
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasReflect etcdNetExts_hasClock etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall
  etcdFsSemOk

open Fs restore WalFs WalEnc backend
open go_etcd_io.etcd.server.v3.etcdserver.api
open _root_.Perennial.go_etcd_io.etcd.server.v3.storage

theorem etcd_robust_backup [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [go_etcd_io.etcd.etcdutl.v3.snapshot.Assumptions]
    [FuncUnfold _root_.Perennial.crypto.sha256.New [] newImpl]
    [MethodUnfold receiver go!"Write" writeImpl]
    [MethodUnfold receiver go!"Sum" sumImpl]
    (hconn : go.typeSetContains receiver _root_.Perennial.syscall.Conn.ty = false)
    (hread : go.typeSetContains receiver _root_.Perennial.io.ReaderFrom.ty = false)
    (d : Deployment) (Hd : d.WellFormed) (ha : d.cfg.auth = false)
    (id : w64) (hid : d.ids = [id]) (m : Member) (hm : d.members[0]? = some m)
    (boot : List LogEntry) (Hbf : BootFacts d boot) (Henv : EtcdEnv d)
    (σs σc : state) (g : GlobalState)
    (Hσs : ServerStart m σs) (Hσc : ClientStart σc)
    (HEnv : (extLocal Fs.fsExt σs.world).env go!"ETCD_VERIFY" = go!"")
    (Hbinlog : (extLocal Fs.fsExt σs.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (Hfips : crypto.fips140.GodebugFips140Off) (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1")
    (hve : (extLocal Fs.fsExt σc.world).env go!"ETCD_VERIFY" = go!"")
    (hbl : (extLocal Fs.fsExt σc.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (base b out : GoString) (j jr : Ino)
    (hdir : (base, j) ∈ (extLocal Fs.fsExt σc.world).fs.roots)
    (hout : (extLocal Fs.fsExt σc.world).fs.treeDur.entry j out = some (.dir jr))
    (hem : ∀ x, (extLocal Fs.fsExt σc.world).fs.treeDur.entry jr x = none)
    (hb : NameOk b) (hp : (extLocal Fs.fsExt σc.world).fs.treeDur.entry j (b ++ go!".part") = none)
    (habs : (extLocal Fs.fsExt σc.world).fs.treeDur.entry j b = none)
    (hfits : PathFits (child base (b ++ go!".part")))
    (size : w64) (hsize : sint.Z size ≤ 0xFFFFFFFFFFFF)
    (name url token : GoString) (timeout : w64)
    (hcomma : W8 44 ∉ name) (heq : W8 61 ∉ name) (hurl : types.plainPeerURL url)
    (hip : netutil.ipv4HostPort (netutil.peerURLOf url).Host')
    (hurllen : url.length + name.length + 2 < 2 ^ 61)
    (hnz : (singleMember name url token).id ≠ W64 0)
    (hts : PathFits (child (child (child (child base out) go!"member") (tmpName go!"wal")) (walFileName 0 0)))
    (hctxlen : (apply.memberEnc (singleMember name url token)).length ≤ 2 ^ 20) :
    @RobustWithAssumption _ etcdNetExtsReal _ lctx (@etcdEnvAssumption _ etcdNetExtsReal _ _)
      (servers d [σs]) [(SnapshotInit.initialize' #() ;; snapshotCalls m.client base b out name url token size timeout, σc)]
      g etcdThreads etcdSteps := by
  refine etcd_robust_snapshot hconn hread d Hd ha id hid m hm boot Hbf Henv _
    σs σc g Hσs Hσc HEnv Hbinlog Hfips Hmux ?_
  intro G π c
  refine snapshotClientBoot c m.client id Sha256Stream.digest _ σc Hσc Hfips hbl ?_
  intro L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro th rb hen
  have hclean : FsNoErr := by
    obtain ⟨S, hi, hp, hn, hm⟩ := etcdFsNoErr.ok
    exact ⟨S, hi, hn, hm, hp⟩
  have hve' : Fs.fsEnv (L := hG.goose_localGS) go!"ETCD_VERIFY" = go!"" := (congrFun hen _).trans hve
  -- The staged file and the first WAL segment are the longest paths
  -- in their respective directories. Derive the remaining limits here.
  have hpath : PathFits (child base b) := pathFits_prefix hfits
    ⟨go!".part", by simp [child]⟩
  let parent := child (child base out) go!"member"
  have htmp : PathFits (child parent (tmpName go!"wal")) := pathFits_area hts
  have hparent : PathFits parent := pathFits_area htmp
  have hlen : parent.length + 46 < 4096 := by
    have h : (child (child parent (tmpName go!"wal")) (walFileName 0 0)).length < 4096 := hts.1
    simp only [child, List.length_append, List.length_cons, walFileName_length] at h
    have ht : (tmpName go!"wal").length = 7 := rfl
    omega
  have hw : WinOk parent := hparent.2
  have hwd : PathFits (child parent go!"wal") :=
    pathFits_child hw (by decide) (by simp; omega)
  have hs : PathFits (child parent go!"snap") :=
    pathFits_child hw (by decide) (by simp; omega)
  have hsnap : (child parent go!"snap").length < 2 ^ 60 := Nat.lt_trans hs.1 (by decide)
  have hshort : (child parent go!"wal").length < 2 ^ 59 := Nat.lt_trans hwd.1 (by decide)
  have htouch : PathFits (child (child parent go!"snap") go!".touch") :=
    pathFits_child hs.2 (by decide) (by simp [child]; omega)
  have hwt : PathFits (child (child parent go!"wal") go!".touch") :=
    pathFits_child hwd.2 (by decide) (by simp [child]; omega)
  have htt : PathFits (child (child parent (tmpName go!"wal")) go!".touch") :=
    pathFits_child htmp.2 (by decide) (by simp [child, tmpName]; omega)
  have hpf : PathFits (child (child parent go!"wal") (pipeTmp 0)) :=
    pathFits_child hwd.2 (by decide) (by simp [child, pipeTmp]; omega)
  have Hw := wp_snapshotCalls (GF := etcdDistGF) (hG := hG) noFloor c d Hd 0 m hm
    (extLocal Fs.fsExt σc.world) base b out j jr Hσc hdir hout hem hb hp habs
    hclean hpath hfits hconn hread hsnap hparent htouch size hsize name url token timeout
    hcomma heq hurl hip hurllen hnz hve' Hfips hwd hwt hshort htmp htt hts hpf hctxlen
  simpa only [hid, List.getD, List.getElem?_cons_zero, Option.getD_some] using Hw

/-- The client starts from a concrete empty work directory containing
only the restore directory. No assumptions about the client disk remain. -/
theorem etcd_robust_backup_fresh [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [go_etcd_io.etcd.etcdutl.v3.snapshot.Assumptions]
    [FuncUnfold _root_.Perennial.crypto.sha256.New [] newImpl]
    [MethodUnfold receiver go!"Write" writeImpl]
    [MethodUnfold receiver go!"Sum" sumImpl]
    (hconn : go.typeSetContains receiver _root_.Perennial.syscall.Conn.ty = false)
    (hread : go.typeSetContains receiver _root_.Perennial.io.ReaderFrom.ty = false)
    (d : Deployment) (Hd : d.WellFormed) (ha : d.cfg.auth = false)
    (id : w64) (hid : d.ids = [id]) (m : Member) (hm : d.members[0]? = some m)
    (boot : List LogEntry) (Hbf : BootFacts d boot) (Henv : EtcdEnv d)
    (σs : state) (g : GlobalState)
    (Hσs : ServerStart m σs)
    (HEnv : (extLocal Fs.fsExt σs.world).env go!"ETCD_VERIFY" = go!"")
    (Hbinlog : (extLocal Fs.fsExt σs.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (Hfips : crypto.fips140.GodebugFips140Off) (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1")
    (name url token : GoString) (timeout : w64)
    (hcomma : W8 44 ∉ name) (heq : W8 61 ∉ name) (hurl : types.plainPeerURL url)
    (hip : netutil.ipv4HostPort (netutil.peerURLOf url).Host')
    (hurllen : url.length + name.length + 2 < 2 ^ 61)
    (hnz : (singleMember name url token).id ≠ W64 0)
    (hctxlen : (apply.memberEnc (singleMember name url token)).length ≤ 2 ^ 20) :
    @RobustWithAssumption _ etcdNetExtsReal _ lctx (@etcdEnvAssumption _ etcdNetExtsReal _ _)
      (servers d [σs]) [(SnapshotInit.initialize' #() ;; snapshotCalls m.client go!"/work" go!"db" go!"out"
        name url token (W64 0) timeout, snapshotClientState)]
      g etcdThreads etcdSteps := by

  obtain ⟨Hσc, hve, hbl, hdir, hout, hem, hb, hp, habs⟩ := snapshotClientState_start
  obtain ⟨hfits, hts⟩ := snapshotDisk_paths
  exact etcd_robust_backup hconn hread d Hd ha id hid m hm boot Hbf Henv σs snapshotClientState g
    Hσs Hσc HEnv Hbinlog Hfips Hmux hve hbl go!"/work" go!"db" go!"out" 0 1 hdir hout hem hb hp habs
    hfits (W64 0) (by decide) name url token timeout hcomma heq hurl hip hurllen hnz hts hctxlen

end Perennial.EtcdGrove.etcd_dist
