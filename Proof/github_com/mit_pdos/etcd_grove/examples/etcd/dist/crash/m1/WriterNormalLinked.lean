/- I-L. The normal-entry handler at the installed writer and `srvPr`, at the Stage 1 names (`stageNames`), on every arm
but a cluster save (zeldovich-4's applyNormal lead, 2026-12-13/14): the replay, an entry with no data, and with `v3` the
requests that leave the rest image alone, through codex-1's `hookClose_writer_unchanged` (#92 7684963952); a grant, a
revocation and any other admin step are not admitted at these names (codex-1's ruling, #92 7685089364). The cluster
save's close (D67 lead 24's `cc`, #92 7684984760) is not merged here yet, so `hNormal` (`specOnStage`) is not closed. -/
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

/-- I-L. The writer link reads the published prefix's lower bound as the server link does (`writerLink_opened`,
`srvLink_lb`): `srvNxT_entry_at`'s `hread` (as in `writerCluster_pre`). -/
theorem writerLink_lbRead (γil : GName) (γ : ApplyNames) (γr : ReadNames) (γw : GName) (k0 : Nat) (st : ApplyState)
    (nm : SrvLate) :
    latePub γw nm ∗ lendHalf γw false ∗ consLk γ (writerLink (srvLink (GF := GF) γr.raft.raft γw) γr k0 γil) st ⊢
      lendHalf γw false ∗ consLk γ (writerLink (srvLink γr.raft.raft γw) γr k0 γil) st ∗
        monoNatLbOwn nm.γp (uint.nat st.p) := by
  iintro ⟨#Hp, Hlh, HL⟩
  icases writerLink_opened γ γr γw k0 γil st nm $$ [$Hp $HL] with ⟨HL, Hil⟩
  icases srvLink_lb γ γr.raft.raft γw st nm $$ [$Hp $Hlh $HL] with ⟨Hlh, HL, #Hlb⟩
  iframe Hlh Hlb
  iapply writerLink_close_opened γ γr γw k0 γil st nm $$ [$Hp $HL $Hil]

/-- I-L. An entry that leaves the rest image alone by dispatch (`keepsRestE`) leaves the writer's image alone
(`noRestChange`). -/
theorem ilModel_keepsRestE (γr : ReadNames) (k0 : Nat) (A : List EntryModel) (m : EntryModel) (hk : keepsRestE m) :
    ilModel γr k0 (A ++ [m]) = ilModel γr k0 A := by
  obtain ⟨ht, hd, rq, hdec, h1, h2, h3, h4, h5⟩ := hk
  exact noRestChange γr k0 A m rq ht hd hdec ⟨h1, h2, h3, h4, h5⟩

/-- I-L. **The installed writer's normal-entry steps** (`NormalLinkOps`): the target read through `writerLink_lbRead`,
the skip `skip_done_writer` and the close `hookClose_writer_unchanged` (codex-1), at the image identity
`ilModel_keepsRestE`. -/
theorem writerNormalOps (γil : GName) :
    NormalLinkOps (GF := GF) (fun γr k0 lw => writerLink (srvLink γr.raft.raft lw) γr k0 γil) where
  nxT γ st γr γw E k0 A m hlen hi hlt :=
    srvNxT_entry_at γ st γr γw E A m hlen hi hlt _ (writerLink_lbRead γil γ γr γw k0 st)
  skip γ s i γr γw E k0 A m hp hi hlt hlen hk hid :=
    skip_done_writer γ s i γr γw E k0 γil A m hp hi hlt hlen hid (ilModel_keepsRestE γr k0 A m hk)
  close := fun γ TM γr γw E k0 A m st ci b rt hlen hpre {_ _ _ _ _ _} hk hid =>
    hookClose_writer_unchanged k0 γil γ TM γr γw E A m st ci b rt hlen hpre (ilModel_keepsRestE γr k0 A m hk) hid

variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]

/-- I-L. **`applyEntryNormal.specOnF` at the installed writer and `srvPr`, at the Stage 1 names, for every call but a
cluster save** (`wp_proofOnG` at `writerEntryOps`, `writerNormalOps` and `skip_nodata_writer`). -/
theorem EtcdServer.wp_applyEntryNormalWriterPart (γil : GName) :
    EtcdServer.applyEntryNormal.specOnF (GF := GF) (hG := hG)
      (fun γr k0 lw => writerLink (srvLink γr.raft.raft lw) γr k0 γil) (fun γr k0 ls => srvPr γr k0 ls)
      stageNames noClusterF :=
  EtcdServer.applyEntryNormal.wp_proofOnG raftpb.Entry.wp_GetIndex raftpb.Entry.wp_GetTerm
    consistentIndex.wp_ConsistentIndex consistentIndex.wp_SetConsistentIndex notify.Notifier.wp_Notify
    EtcdServer.wp_isLeader config.ServerConfig.wp_ElectionTimeout apply.wp_Apply apply.uberApplier.wp_Apply errors.wp_Is
    v3alarm.AlarmStore.wp_Get EtcdServer.wp_Logger zap.wp_String zap.wp_Int64 zap.wp_Error go_humanize.wp_Bytes
    zap.Logger.wp_Warn EtcdServer.wp_GoAttach EtcdServer.wp_MemberID mvcc.api.mvccApi_persistent_law_holds
    mvcc.api.mvccApi_mvccState_reachable_law_holds _ _
    (writerEntryOps γil) (writerNormalOps γil)
    (fun γ s i γr γw E k0 A m hp hi hlt hlen ht hd => skip_nodata_writer γil γ s i γr γw E k0 A m hp hi hlt hlen ht hd)

end linked
end EtcdGrove
end Perennial
