/- I-L. The normal-entry handler at the installed writer, on the arms whose closes need no batch-lock view: the replay
(`v3 = false`) and an entry with no data (zeldovich-4's applyNormal lead, 2026-12-13). The arms with data at `v3` wait for
the view-carrying close (codex-1's ruling (a), #92 7684522850); `hNormal` stays open until they are in. -/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StartLentLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterBatchPhysical

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.cindex
  _root_.Perennial.EtcdGrove.go_etcd_io.etcd.server.v3.storage go_etcd_io.etcd.server.v3.etcdserver
  _root_.Perennial.EtcdGrove.go_etcd_io.etcd.server.v3 _root_.Perennial.go_etcd_io.etcd.pkg.v3 go_uber_org go_etcd_io.raft.v3

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

open etcd_dist.Skel

/-- I-L. An empty normal entry's skip at the installed writer: both models unchanged (`kvModel_snoc_nonwrite`,
`ilModel_nodata`), `skip_done_writer`. -/
theorem skip_nodata_writer (γil : GName) (γ : ApplyNames) (s : ApplyState) (i : w64) (γr : ReadNames) (γw : GName)
    (E : apply.AEnv GF) (k0 : Nat) (A : List EntryModel) (m : EntryModel) (hp : s.pending = false)
    (hi : i = s.p + 1) (hlt : uint.Z s.p < uint.Z i) (hlen : uint.Z γr.raft.ai0 + A.length + 1 = uint.Z i)
    (ht : m.typ = W32 0) (hd : m.data = []) :
    inv applyN (consInv (GF := GF) γ TRow.triv (writerLink (srvLink γr.raft.raft γw) γr k0 γil)) ⊢
      srvLatePub γw γr E -∗ srvRLogLb γr.raft (A ++ [m]) -∗ applyThread γ s ={⊤}=∗ applyThread γ { s with p := i } :=
  skip_done_writer γ s i γr γw E k0 γil A m hp hi hlt hlen (kvModel_snoc_nonwrite γr.kv A m (Or.inl hd))
    (ilModel_nodata γr k0 A m ht hd)

variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]

/-- I-L. **`applyEntryNormal.specOnF` at the installed writer and `srvPr`, for the replay and the entries with no
data** (`wp_proofOnG` at `writerEntryOps` and `skip_nodata_writer`). -/
theorem EtcdServer.wp_applyEntryNormalWriterPart (γil : GName) :
    EtcdServer.applyEntryNormal.specOnF (GF := GF) (hG := hG)
      (fun γr k0 lw => writerLink (srvLink γr.raft.raft lw) γr k0 γil) (fun γr k0 ls => srvPr γr k0 ls)
      (fun v3 d => v3 = false ∨ d = []) :=
  EtcdServer.applyEntryNormal.wp_proofOnG raftpb.Entry.wp_GetIndex raftpb.Entry.wp_GetTerm
    consistentIndex.wp_ConsistentIndex consistentIndex.wp_SetConsistentIndex notify.Notifier.wp_Notify
    EtcdServer.wp_isLeader config.ServerConfig.wp_ElectionTimeout apply.wp_Apply apply.uberApplier.wp_Apply errors.wp_Is
    v3alarm.AlarmStore.wp_Get EtcdServer.wp_Logger zap.wp_String zap.wp_Int64 zap.wp_Error go_humanize.wp_Bytes
    zap.Logger.wp_Warn EtcdServer.wp_GoAttach EtcdServer.wp_MemberID mvcc.api.mvccApi_persistent_law_holds
    mvcc.api.mvccApi_mvccState_reachable_law_holds _ _ _
    (fun v3 d hF h3 hd => by rcases hF with h | h <;> simp_all)
    (writerEntryOps γil)
    (fun γ s i γr γw E k0 A m hp hi hlt hlen ht hd => skip_nodata_writer γil γ s i γr γw E k0 A m hp hi hlt hlen ht hd)

end linked
end EtcdGrove
end Perennial
