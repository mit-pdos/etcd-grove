/- A stable client runs etcdutl against one crash-restarting voter.
A failed Save skips Restore. The separate wp_save_restore theorem relates
the two successful calls to the same MVCC history. -/
module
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
    (hpath : PathFits (child base b))
    (hfits : PathFits (child base (b ++ go!".part")))
    (hsnap : (child (child (child base out) go!"member") go!"snap").length < 2 ^ 60)
    (hparent : PathFits (child (child base out) go!"member"))
    (htouch : PathFits (child (child (child (child base out) go!"member") go!"snap") go!".touch"))
    (size : w64) (hsize : sint.Z size ≤ 0xFFFFFFFFFFFF)
    (name url token : GoString) (timeout : w64)
    (hcomma : W8 44 ∉ name) (heq : W8 61 ∉ name) (hurl : types.plainPeerURL url)
    (hip : netutil.ipv4HostPort (netutil.peerURLOf url).Host')
    (hurllen : url.length + name.length + 2 < 2 ^ 61)
    (hnz : (singleMember name url token).id ≠ W64 0)
    (hwd : PathFits (child (child (child base out) go!"member") go!"wal")) (hwt : PathFits (child (child (child (child base out) go!"member") go!"wal") go!".touch"))
    (hshort : (child (child (child base out) go!"member") go!"wal").length < 2 ^ 59)
    (htmp : PathFits (child (child (child base out) go!"member") (tmpName go!"wal")))
    (htt : PathFits (child (child (child (child base out) go!"member") (tmpName go!"wal")) go!".touch"))
    (hts : PathFits (child (child (child (child base out) go!"member") (tmpName go!"wal")) (walFileName 0 0)))
    (hpf : PathFits (child (child (child (child base out) go!"member") go!"wal") (pipeTmp 0)))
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
  have Hw := wp_snapshotCalls (GF := etcdDistGF) (hG := hG) noFloor c d Hd 0 m hm
    (extLocal Fs.fsExt σc.world) base b out j jr Hσc hdir hout hem hb hp habs
    hclean hpath hfits hconn hread hsnap hparent htouch size hsize name url token timeout
    hcomma heq hurl hip hurllen hnz hve' Hfips hwd hwt hshort htmp htt hts hpf hctxlen
  simpa only [hid, List.getD, List.getElem?_cons_zero, Option.getD_some] using Hw

end Perennial.EtcdGrove.etcd_dist
