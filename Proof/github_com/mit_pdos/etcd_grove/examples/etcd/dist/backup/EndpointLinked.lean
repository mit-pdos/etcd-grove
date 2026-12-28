/- The ordinary backup worker uses the work directory selected by client.BackupDir.
Its private root contains only the empty out directory at startup. -/
module
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.MainReady
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunBackupLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.backup.RunLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.backup.ConfigLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AddrPlain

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
section worker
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
/-- Discharge the restore configuration and every path bound for the
ordinary workload from the checked member and its initial disk. -/
theorem wp_backupRun_endpoint
    (kf : w64 → Option GName) (c : ClusterNames) (dep : Deployment) (hd : dep.WellFormed)
    (i : Nat) (m : Member) (hm : dep.members[i]? = some m)
    (st : OsState) (j jr : Ino) (hi : FsInit st)
    (hdir : (go!"/tmp/etcd-grove-backup-" ++ m.client, j) ∈ st.fs.roots)
    (hout : st.fs.treeDur.entry j go!"out" = some (.dir jr))
    (hrest : ∀ x, x ≠ go!"out" → st.fs.treeDur.entry j x = none)
    (hem : ∀ x, st.fs.treeDur.entry jr x = none)
    (hclean : FsNoErr)
    [_root_.Perennial.reflect.Assumptions]
    [FuncUnfold _root_.Perennial.crypto.sha256.New [] Sha256Stream.newImpl]
    [MethodUnfold Sha256Stream.receiver go!"Write" Sha256Stream.writeImpl]
    [MethodUnfold Sha256Stream.receiver go!"Sum" Sha256Stream.sumImpl]
    (hconn : go.typeSetContains Sha256Stream.receiver _root_.Perennial.syscall.Conn.ty = false)
    (hread : go.typeSetContains Sha256Stream.receiver _root_.Perennial.io.ReaderFrom.ty = false)
    (henv : Fs.fsEnv (L := hG.goose_localGS) go!"ETCD_VERIFY" = go!"")
    (henvp : ∀ k ∈ http.proxyEnvKeys, Fs.fsEnv (L := hG.goose_localGS) k = go!"")
    (hfips : crypto.fips140.GodebugFips140Off) :
  isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.etcdutl.v3.snapshot ∗ threadTok ∗
    Net.fsStartResG hG.goose_localGS st ∗
    snapshotAddrAt (G := hG.goose_globalGS) kf c m.client (dep.ids.getD i (W64 0)) Sha256Stream.digest ⊢
  WP (App (App (Val (@! backup.Run)) (Val #m.client)) (Val #(go!"/tmp/etcd-grove-backup-" ++ m.client))) {{ v, ∃ ok : Bool, ⌜v = #ok⌝ }} := by
  have hep : Net.addrOk m.client = true :=
    hd.addrs.2 _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨m, List.mem_of_getElem? hm, m.client_mem_addrs⟩))
  have hlen : (go!"/tmp/etcd-grove-backup-" ++ m.client).length ≤ 64 := by
    rw [List.length_append]
    exact Nat.le_trans (Nat.add_le_add_left (addrOk_length_le hep) _) (by decide)
  obtain ⟨hpath, hfits, hsnap, hparent, htouch, hwd, hwt, hshort, htmp, htt, hts, hpf⟩ :=
    backupPathsAt _ hlen
  obtain ⟨ha, he, hu, hip, hurl, hnz, hctx⟩ := backupConfig
  exact wp_backupRun kf c dep hd i m hm st _ j jr hi hdir hout hem (by decide)
    (hrest _ (by decide)) (hrest _ (by decide)) (hrest _ (by decide))
    hclean hpath hfits hconn hread hsnap hparent htouch ha he hu hip hurl hnz
    henv henvp hfips hwd hwt hshort htmp htt hts hpf hctx

/-- The actual wrapper establishes both environment checks before calling the worker. -/
theorem wp_RunBackup_endpoint
    [github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    (kf : w64 → Option GName) (c : ClusterNames) (dep : Deployment) (hd : dep.WellFormed)
    (i : Nat) (m : Member) (hm : dep.members[i]? = some m)
    (st : OsState) (j jr : Ino) (hi : FsInit st)
    (hdir : (go!"/tmp/etcd-grove-backup-" ++ m.client, j) ∈ st.fs.roots)
    (hout : st.fs.treeDur.entry j go!"out" = some (.dir jr))
    (hrest : ∀ x, x ≠ go!"out" → st.fs.treeDur.entry j x = none)
    (hem : ∀ x, st.fs.treeDur.entry jr x = none)
    (hclean : FsNoErr)
    [_root_.Perennial.reflect.Assumptions]
    [FuncUnfold _root_.Perennial.crypto.sha256.New [] Sha256Stream.newImpl]
    [MethodUnfold Sha256Stream.receiver go!"Write" Sha256Stream.writeImpl]
    [MethodUnfold Sha256Stream.receiver go!"Sum" Sha256Stream.sumImpl]
    (hconn : go.typeSetContains Sha256Stream.receiver _root_.Perennial.syscall.Conn.ty = false)
    (hread : go.typeSetContains Sha256Stream.receiver _root_.Perennial.io.ReaderFrom.ty = false)
    (hfips : crypto.fips140.GodebugFips140Off) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
      threadTok ∗ Net.fsStartResG hG.goose_localGS st ∗
      snapshotAddrAt (G := hG.goose_globalGS) kf c m.client (dep.ids.getD i (W64 0)) Sha256Stream.digest }}
      (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunBackup)) (Val #m.client))
    {{ (r : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Result), RET #r; True }} := by
  have hep : Net.addrOk m.client = true :=
    hd.addrs.2 _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨m, List.mem_of_getElem? hm, m.client_mem_addrs⟩))
  apply etcd_dist_client.wp_RunBackup m.client hep
  intro hv hnp
  iintro %Φ H HΦ
  ihave Hrun := wp_backupRun_endpoint kf c dep hd i m hm st j jr hi hdir hout hrest hem
    hclean hconn hread hv hnp hfips $$ H
  iapply (wp_wand (Φ := fun v => iprop((∀ ok : Bool, True -∗ Φ #ok) ∗ ∃ ok : Bool, ⌜v = #ok⌝))) $$ [HΦ Hrun]
  · iapply (wp_frame_step_l' (by rfl) Std.LawfulSet.subset_refl)
    iframe
  iintro %v ⟨HΦ, %ok, %hv'⟩
  subst v
  iapply HΦ
  itrivial

/-- Supply the one-shot call to MainReady from the private disk and the first member. -/
theorem backupAt_of_endpoint
    [github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    (kf : w64 → Option GName) (c : ClusterNames) (dep : Deployment) (hd : dep.WellFormed)
    (idx : w64) (m : Member) (hm : dep.members[0]? = some m)
    (st : OsState) (j jr : Ino) (hi : FsInit st)
    (hdir : (go!"/tmp/etcd-grove-backup-" ++ m.client, j) ∈ st.fs.roots)
    (hout : st.fs.treeDur.entry j go!"out" = some (.dir jr))
    (hrest : ∀ x, x ≠ go!"out" → st.fs.treeDur.entry j x = none)
    (hem : ∀ x, st.fs.treeDur.entry jr x = none)
    (hclean : FsNoErr)
    [_root_.Perennial.reflect.Assumptions]
    [FuncUnfold _root_.Perennial.crypto.sha256.New [] Sha256Stream.newImpl]
    [MethodUnfold Sha256Stream.receiver go!"Write" Sha256Stream.writeImpl]
    [MethodUnfold Sha256Stream.receiver go!"Sum" Sha256Stream.sumImpl]
    (hconn : go.typeSetContains Sha256Stream.receiver _root_.Perennial.syscall.Conn.ty = false)
    (hread : go.typeSetContains Sha256Stream.receiver _root_.Perennial.io.ReaderFrom.ty = false)
    (hfips : crypto.fips140.GodebugFips140Off) :
    Net.fsStartResG hG.goose_localGS st ∗
      snapshotAddrAt (G := hG.goose_globalGS) kf c m.client (dep.ids.getD 0 (W64 0)) Sha256Stream.digest ⊢
      backupAt (hG := hG) dep idx := by
  unfold backupAt backupCall
  iintro ⟨Hfs, Haddr⟩ %w %_ %_
  iexists m.client
  isplitr
  · ipureintro; simp only [List.getElem?_map, hm, Option.map_some]
  iintro %Φ ⟨Hpkg, Htok⟩ HΦ
  iapply (wp_RunBackup_endpoint kf c dep hd 0 m hm st j jr hi hdir hout hrest hem hclean
    hconn hread hfips) $$ [$Hpkg $Htok $Hfs $Haddr] HΦ

end worker
open etcd_dist

/-- Workloads other than backup do not require a filesystem or an address. -/
theorem backupAt_other (dep : Deployment) (idx : w64)
    (hn : ∀ w, 0 ≤ sint.Z idx → dep.workloads[sint.nat idx]? = some w → w.kind ≠ W64 24) :
    ⊢ backupAt (hG := hG) dep idx := by
  unfold backupAt backupCall
  iintro %w %hw %hk
  exact absurd hk (hn w hw.1 hw.2)

end Perennial.EtcdGrove.restore
end
