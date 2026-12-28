/- Reindex the deployment's private disks and the cluster registration at
the ordinary client machine. -/
module
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.TopLevelRobustness
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.Start
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.backup.BootEndpointLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Net Fs restore Sha256Stream
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open github_com.mit_pdos.etcd_grove.examples.lib.remote

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 3200000

/-- The checked deployment supplies the single voter required by the
current Snapshot restart proof, even in a mixed workload list. -/
theorem Deployment.WellFormed.backup_ids {d : Deployment} (hd : d.WellFormed)
    (hb : ∃ w ∈ d.workloads, w.kind = W64 24) : ∃ id, d.ids = [id] := by
  obtain ⟨t, he, ht⟩ := hd
  obtain ⟨w, hw, hk⟩ := hb
  obtain ⟨tw, htw, hen⟩ := wf_mem he hw
  have htKind : tw = .backup := by
    have e := hen.kind
    rw [hk] at e
    clear htw hen
    cases tw <;> simp only [typed.Workload.kindW, typed.Workload.kind] at e ⊢ <;>
      first | rfl | exact absurd e (by decide)
  subst tw
  have hlen : t.members.length = 1 := by grind [typed.Deployment.WellFormed]
  apply List.length_eq_one_iff.mp
  simpa only [Deployment.ids, List.length_map, he.1] using hlen

variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet
  etcdFsSemStall etcdFsSemOk GooseGlobalGS.gooseInvGS

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
variable [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
variable [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions]
variable [cl_sem : client.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions]

/-- Only a backup index needs the registered Snapshot endpoint. -/
def orchWithBackup [github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] (ρ : RemoteGS)
    (kf : w64 → Option GName) (c : ClusterNames) (d : Deployment) (i : Nat) : IProp etcdDistGF :=
  let Q := orchAt (Gg := G) (ρ := ρ) d i
  if (d.workloads[i]?).map Workload.kind = some (W64 24) then
    iprop(Q ∗ ∃ m : Member, ⌜d.members[0]? = some m⌝ ∗
      snapshotAddrAt (G := G) kf c m.client (d.ids.getD 0 (W64 0)) digest)
  else Q

/-- The statement's zipped disk premise applies at precisely the index
selected by clientProg. The other arm only consumes its ordinary share. -/
theorem orchBootAt
    [github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions] [backup.Assumptions]
    [FuncUnfold _root_.Perennial.crypto.sha256.New [] newImpl]
    [MethodUnfold receiver go!"Write" writeImpl]
    [MethodUnfold receiver go!"Sum" sumImpl]
    (hconn : go.typeSetContains receiver _root_.Perennial.syscall.Conn.ty = false)
    (hread : go.typeSetContains receiver _root_.Perennial.io.ReaderFrom.ty = false)
    (d : Deployment) (hd : d.WellFormed) (hfips : crypto.fips140.GodebugFips140Off)
    (σc : List state) (hc : ∀ σ ∈ σc, ClientStart σ) (hdisk : BackupDiskStart d σc)
    (i : Nat) (hi : i < 2 ^ 63) (σ : state) (hσ : σc[i]? = some σ)
    (hbl : (extLocal fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] (ρ : RemoteGS)
    (kf : w64 → Option GName) (c : ClusterNames) :
    Net.DistBootWpSLT etcdThreads 0 etcdSteps (clientProg d i) σ
      (orchWithBackup ρ kf c d i) := by
  unfold orchWithBackup
  rw [← orchShareF_at d i hi]
  dsimp only
  split
  · rename_i h
    obtain ⟨w, hw, hk⟩ := Option.map_eq_some_iff.1 h
    have hp : (w, σ) ∈ d.workloads.zip σc := by
      obtain ⟨hw, rfl⟩ := List.getElem?_eq_some_iff.1 hw
      obtain ⟨hs, rfl⟩ := List.getElem?_eq_some_iff.1 hσ
      exact List.mem_iff_getElem.mpr ⟨i, by simp [List.length_zip]; omega, by simp [List.getElem_zip]⟩
    intro hG hGG hL hlo hrb hT
    iintro ⟨Ho, %m, %hm, Ha⟩
    have hb := orchBootBackup hconn hread d hfips i σ hbl ρ kf c m hm
      (hc σ (List.mem_of_getElem? hσ)) (hdisk hd (w, σ) hp hk m (List.mem_of_getElem? hm))
    iapply (hb hG hGG hL hlo hrb hT) $$ [$Ho $Ha]
  · rename_i h
    apply orchBootOther d hfips i σ hbl ρ
    intro _ w _ hw hk
    rw [(W64_nat_bounds i hi).2] at hw
    exact h (by simp only [hw, Option.map_some, hk])

open go_etcd_io.raft.v3

/-- A cluster without a backup workload need not register Snapshot. Otherwise
the registration may be used by every backup orchestrator. -/
def backupCalls [github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]
    (kf : w64 → Option GName) (c : ClusterNames) (d : Deployment) : IProp etcdDistGF :=
  iprop(□ (⌜∃ w ∈ d.workloads, w.kind = W64 24⌝ -∗
    [∗list] n ∈ cmsD d, snapshotAddrAt (G := G) kf c n.client n.id digest))

section
variable [github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
variable [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]

theorem backupCalls_of_snapshot (kf : w64 → Option GName) (c : ClusterNames) (d : Deployment) :
    ([∗list] n ∈ cmsD d, withHealth d kf
      (fun c a mid => snapshotAddrAt (G := G) kf c a mid digest) c n.client n.id) ⊢
      backupCalls kf c d := by
  unfold backupCalls
  iintro #Ha
  imodintro
  iintro -
  iapply withHealth_addrs d kf (fun c a mid => snapshotAddrAt (G := G) kf c a mid digest) c $$ Ha

theorem backupCalls_of_other (kf : w64 → Option GName) (c : ClusterNames) (d : Deployment)
    (hn : ∀ w ∈ d.workloads, w.kind ≠ W64 24) : ⊢ backupCalls (G := G) kf c d := by
  unfold backupCalls
  imodintro
  iintro %h
  obtain ⟨w, hw, hk⟩ := h
  exact absurd hk (hn w hw)

end

/-- Preserve each linear workload share and use the persistent service
registration only for indices that dispatch to backup. -/
theorem orchWithBackup_start [github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] (ρ : RemoteGS)
    (kf : w64 → Option GName) (c : ClusterNames) (d : Deployment) (hd : d.WellFormed)
    (boot : List LogEntry) :
    backupCalls kf c d ∗
      ([∗list] i ↦ _w ∈ d.workloads, startShares (Gg := G) (ρ := ρ) d boot (d.members.length + i)) ⊢
      [∗list] i ↦ _w ∈ d.workloads, orchWithBackup ρ kf c d i := by
  unfold backupCalls
  iintro ⟨#Ha, Ho⟩
  iapply (BigSepL.bigSepL_impl (Ψ := fun i _ => orchWithBackup ρ kf c d i)) $$ Ho
  imodintro
  iintro %i %w %hw Hi
  rw [startShares_orch (List.getElem?_eq_some_iff.1 hw).1]
  simp only [orchWithBackup, hw, Option.map_some]
  split
  · rename_i hk
    have hk' : w.kind = W64 24 := Option.some.inj hk
    have h0 : 0 < d.members.length := List.length_pos_iff.2 hd.members.1
    have hm := List.getElem?_eq_getElem h0
    isplitl [Hi]
    · iexact Hi
    iexists d.members[0]
    isplitr
    · ipureintro; exact hm
    have ha := snapshotClientsAt_member (G := G) kf digest c d 0 _ hm
    rw [(members_getD_ids d 0 _ hm).2] at ha
    iapply ha
    iapply Ha
    ipureintro; exact ⟨w, List.mem_of_getElem? hw, hk'⟩
  · iexact Hi

end Perennial.EtcdGrove.etcd_dist
end
