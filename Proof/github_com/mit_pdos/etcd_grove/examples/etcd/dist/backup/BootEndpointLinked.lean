/- Boot the ordinary deployment orchestrator from the checked private disk. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.NetExtsCrash
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AdequacyClient
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.backup.EndpointLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Net Fs restore Sha256Stream
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open github_com.mit_pdos.etcd_grove.examples.lib.remote

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 3200000

section other
variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet
  etcdFsSemStall etcdFsSemOk GooseGlobalGS.gooseInvGS

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
variable [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
variable [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions]
variable [cl_sem : client.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions]

/-- For a non-backup index the ordinary workload share suffices. -/
theorem orchBootOther (d : Deployment) (hfips : crypto.fips140.GodebugFips140Off)
    (idx : Nat) (σ : state) (hbl : (extLocal fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] (ρ : RemoteGS)
    (hn : d.WellFormed → ∀ w, 0 ≤ sint.Z (W64 idx) →
      d.workloads[sint.nat (W64 idx)]? = some w → w.kind ≠ W64 24) :
    Net.DistBootWpSLT etcdThreads 0 etcdSteps (clientProg d idx) σ
      (orchShareF (GF := etcdDistGF) (ρ := ρ) d (W64 idx)) := by
  have hb := orchBootWith d hfips idx σ hbl ρ iprop(emp) (by
    intro L th rb
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, { L with goose_go_local_context := lctx }⟩
    iintro -
    imodintro
    iintro %hd
    iapply backupAt_other d _ (hn hd))
  intro hG hGG hL hlo hrb hT
  iintro H
  iapply (hb hG hGG hL hlo hrb hT) $$ [H]
  iframe

end other

attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasReflect etcdNetExts_hasClock etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall
  etcdFsSemOk GooseGlobalGS.gooseInvGS

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
variable [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
variable [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions]
variable [cl_sem : client.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions]

/-- Snapshot and the private directory are supplied by the cluster and the
client machine respectively. The program is the ordinary clientProg. -/
theorem orchBootBackup
    [github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions] [backup.Assumptions]
    [FuncUnfold _root_.Perennial.crypto.sha256.New [] newImpl]
    [MethodUnfold receiver go!"Write" writeImpl]
    [MethodUnfold receiver go!"Sum" sumImpl]
    (hconn : go.typeSetContains receiver _root_.Perennial.syscall.Conn.ty = false)
    (hread : go.typeSetContains receiver _root_.Perennial.io.ReaderFrom.ty = false)
    (d : Deployment) (hfips : crypto.fips140.GodebugFips140Off)
    (idx : Nat) (σ : state) (hbl : (extLocal fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] (ρ : RemoteGS)
    (kf : w64 → Option GName) (c : ClusterNames) (m : Member) (hm : d.members[0]? = some m)
    (hi : FsInit (extLocal fsExt σ.world))
    (hdisk : let st := extLocal fsExt σ.world
      ∃ j jr, (go!"/tmp/etcd-grove-backup-" ++ m.client, j) ∈ st.fs.roots ∧
        st.fs.treeDur.entry j go!"out" = some (.dir jr) ∧
        (∀ x, x ≠ go!"out" → st.fs.treeDur.entry j x = none) ∧
        ∀ x, st.fs.treeDur.entry jr x = none) :
    Net.DistBootWpSLT etcdThreads 0 etcdSteps (clientProg d idx) σ
      iprop(orchShareF (GF := etcdDistGF) (ρ := ρ) d (W64 idx) ∗
        snapshotAddrAt (G := G) kf c m.client (d.ids.getD 0 (W64 0)) digest) := by
  obtain ⟨j, jr, hdir, hout, hrest, hem⟩ := hdisk
  have hclean : FsNoErr := by
    obtain ⟨S, hi, hp, hn, hm⟩ := etcdFsNoErr.ok
    exact ⟨S, hi, hn, hm, hp⟩
  apply orchBootWith d hfips idx σ hbl ρ
  intro L th rb
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, { L with goose_go_local_context := lctx }⟩
  letI := etcdNetExtsCrashInterpD4b
  iintro ⟨Haddr, Hls⟩
  imod Net.fsStartResG_of_localStart hG.goose_localGS σ.world hi $$ Hls with ⟨-, Hfs⟩
  imodintro
  iintro %hd
  iapply (backupAt_of_endpoint kf c d hd (W64 idx) m hm _ j jr hi hdir hout hrest hem
    hclean hconn hread hfips) $$ [$Hfs $Haddr]

end Perennial.EtcdGrove.etcd_dist
end
