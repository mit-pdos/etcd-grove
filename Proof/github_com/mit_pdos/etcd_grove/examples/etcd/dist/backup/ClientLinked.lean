/- Discharge the directory, URL, member and WAL premises for the literal
backup client on the fresh disk. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.backup.RunLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.backup.ConfigLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.MemberGen

@[expose] public section
noncomputable section
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 3200000
set_option maxRecDepth 32768

namespace Perennial.EtcdGrove.etcd_dist
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Fs Robustness Net restore
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Sha256Stream
attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasReflect etcdNetExts_hasClock etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall
  etcdFsSemOk

/-- The one-voter, auth-off service supplies the registered address. The
stable client uses its private fresh disk and explicit checksum bindings.
A true result concerns the downloaded image and carries no freshness claim. -/
theorem wp_backupClient [GoGlobalContext] [GoLocalContext] [go.Semantics]
    [github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions] [backup.Assumptions]
    [FuncUnfold _root_.Perennial.crypto.sha256.New [] newImpl]
    [MethodUnfold receiver go!"Write" writeImpl]
    [MethodUnfold receiver go!"Sum" sumImpl]
    (hconn : go.typeSetContains receiver _root_.Perennial.syscall.Conn.ty = false)
    (hread : go.typeSetContains receiver _root_.Perennial.io.ReaderFrom.ty = false)
    (c : ClusterNames) (dep : Deployment) (hd : dep.WellFormed)
    (m : Member) (hm : dep.members[0]? = some m) (hfips : crypto.fips140.GodebugFips140Off)
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] (L : GooseLocalGS etcdDistGF) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    ∀ [ThreadBoundLe etcdDistGF (2 ^ 29)] [ReceiptBoundLe etcdDistGF (2 ^ 60)],
      (Fs.gooseOsGS (L := hG.goose_localGS)).env = (extLocal fsExt snapshotClientState.world).env →
      isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.etcdutl.v3.snapshot ∗
        threadTok ∗ Net.fsStartResG hG.goose_localGS (extLocal fsExt snapshotClientState.world) ∗
        snapshotAddrAt (G := G) noFloor c m.client (dep.ids.getD 0 (W64 0)) digest ⊢
        WP (App (App (Val (@! backup.Run)) (Val #m.client)) (Val #go!"/work"))
          {{ v, ∃ ok : Bool, ⌜v = #ok⌝ }} := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro th rb hen
  obtain ⟨hi, hv, -, hdir, hout, hem, hb, hp, habs⟩ := snapshotClientState_start
  obtain ⟨hbef, -⟩ := snapshotClientState_before
  obtain ⟨ha, he, hu, hip, hlen, hnz, hctx⟩ := backupConfig
  obtain ⟨hpath, hfits, hsnap, hparent, htouch, hwd, hwt, hshort, htmp, htt, hts, hpf⟩ := backupPathsAt go!"/work" (by decide)
  have hclean : FsNoErr := by
    obtain ⟨S, hi, hp, hn, hm⟩ := etcdFsNoErr.ok
    exact ⟨S, hi, hn, hm, hp⟩
  exact wp_backupRun noFloor c dep hd 0 m hm (extLocal fsExt snapshotClientState.world)
    go!"/work" 0 1 hi hdir hout hem hb hp habs hbef hclean hpath hfits hconn hread hsnap hparent
    htouch ha he hu hip hlen hnz ((congrFun hen _).trans hv)
    (fun k hk => (congrFun hen k).trans (snapshotClientState_noProxy k hk)) hfips hwd hwt hshort htmp htt hts hpf hctx

end Perennial.EtcdGrove.etcd_dist
