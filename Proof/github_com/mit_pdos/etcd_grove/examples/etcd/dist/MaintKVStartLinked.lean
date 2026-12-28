/- Application of the Maintenance registration to the deployed remote
KV nodes. The existing orchestrator, node address, and deployment indices
are preserved. Each node uses its own endpoint rotation. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintCallerBridgeLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AdequacyClient

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist

open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Net go_etcd_io.raft.v3
open etcd_dist.view etcd_dist_client etcd_txnlin
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote
open github_com.mit_pdos.etcd_grove.examples.lib.remote

section start

variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [GoGlobalContext] [GoLocalContext] [go.Semantics]
variable [go_etcd_io.etcd.client.v3.Assumptions] [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions] [go_etcd_io.raft.v3.Assumptions]
variable [github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Assumptions]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS .hasLC GF] [π : NetProtoGS]

attribute [local instance] GooseGlobalGS.gooseInvGS

/-- The kv client machine runs `NodeNS` at the given index, at the namespaced store
(`kvNodePreNs`, etcd-grove#100). -/
theorem maintKVNodePre [ρ : RemoteGS] (c : ClusterNames) (d : Deployment) (Hd : d.WellFormed)
    (hV : Nonempty (client.WEnv GF))
    (hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty)
    (G : InM → Prop) (i : w64) (a : GoString) (γr : GName) :
    ([∗list] n ∈ cmsD d, maintAddrAt (G := Gg) noFloor c n.client n.id) ∗
      remoteAddr (ρ := ρ) (kvRG (GF := GF) G (kvSysNs (Gg := Gg) c.γk γr gstOfNs) kvEop) a ⊢
    kvNodePreNs (Gg := Gg) G i a (rotateL (d.members.map Member.client) (sint.nat i)) := by
  iintro ⟨#Hreg, #Hr⟩
  iunfold kvNodePreNs
  iexists c.view, γr
  isplitr
  · ipureintro; exact ⟨rfl, rotateL_plain Hd _, hAs, hV⟩
  isplitl []
  · ihave #Hm := maintClientsAt_rotate noFloor c d (sint.nat i) $$ Hreg
    iExactEq Hm; rfl
  iExactEq Hr; rfl

/-- Allocate the existing KV orchestrator at j and all its remote nodes.
Other workloads with no nodes may precede or follow the KV workload.
Member registrations remain available to the Maintenance machine. -/
theorem maintKVStart (c : ClusterNames) (d : Deployment) (Hd : d.WellFormed)
    (boot : List LogEntry) (Hbf : BootFacts d boot) (hlog : c.γk.log0 = [[], []])
    (j : Nat) (w : Workload) (ns : List GoString) (hj : d.workloads[j]? = some w)
    (hns : d.nodes[j]? = some ns) (hk : w.kind = W64 0) (hb : SoleBounds w ns)
    (hoth : ∀ j' ns', d.nodes[j']? = some ns' → j' ≠ j → ns' = [])
    (Hrb : receiptBound GF ≤ 2 ^ 60) (hV : Nonempty (client.WEnv GF))
    (hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty) :
    ⊢ regCtx (Gg := Gg) -∗ ([∗list] n ∈ cmsD d, maintAddrAt (G := Gg) noFloor c n.client n.id) -∗
      etcdKV c.γk (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0))) -∗
      ([∗list] a ∈ d.nodes.flatten, addrUnset (Gg := Gg) a) ={⊤}=∗
      ∃ ρ : RemoteGS,
        orchAt (Gg := Gg) (ρ := ρ) d j ∗ [∗list] n ↦ _x ∈ d.nodeList, nodeAt (Gg := Gg) (ρ := ρ) d n := by
  have Hbc : BootCore (distPs d) (distCtxs d) boot := Hbf
  have hbl := srvBootLogOk_of_BootLog _ _ _ Hbc.boot
  have hnd := Hd.addrs.1
  simp only [Deployment.addrs] at hnd
  have hfnd : d.nodes.flatten.Nodup := (List.nodup_append.1 hnd).2.1
  have hflat : d.nodes.flatten = ns := cls_flatten_single d.nodes j ns hns hoth
  rw [hflat] at hfnd ⊢
  iintro #Hreg #Hcs Hetcd Hn
  ihave Hsys := kvSysNs_boot (Gg := Gg) kvAll c.γk hlog (distPs d) _ hbl $$ Hetcd
  imod (kvSysNs_upInit (Gg := Gg) kvAll c.γk) $$ Hsys with ⟨%γr, Hsys⟩
  imod (kv_startS (Gg := Gg) (kvSysNs (Gg := Gg) c.γk γr gstOfNs) ns w.ops hfnd
      ⟨by omega, hb.1, hb.2.2.1, hb.2.2.2.2 hk⟩) $$ Hreg Hn Hsys
    with ⟨%ρ, Ho, #Ha⟩
  imodintro
  iexists ρ
  isplitl [Ho]
  · rw [orchAt_eq hj hns, wlShareH_ne (by rw [hk]; decide), wlShare_kv hk]
    iunfold kvOrchPreNs
    iexists c.view, γr
    isplitr
    · ipureintro; rfl
    isplitl []
    · ihave #Hm := maintClientsAt_callers noFloor c d $$ Hcs
      iExactEq Hm; rfl
    rw [show c.view.kv = c.γk from rfl]
    iexact Ho
  have hX : ∀ (i : Nat) (a : GoString), a ∈ ns →
      ([∗list] n ∈ cmsD d, maintAddrAt (G := Gg) noFloor c n.client n.id) ∗
        remoteAddr (Gg := Gg) (kvRG (GF := GF) kvAll (kvSysNs (Gg := Gg) c.γk γr gstOfNs) kvEop) a ⊢
      wlNodeShare (Gg := Gg) (ρ := ρ) w (W64 i) a (d.members.map Member.client) := by
    intro i a _
    rw [wlNodeShare_kv hk]
    exact maintKVNodePre c d Hd hV hAs kvAll (W64 i) a γr
  have hnodes := nodes_of_sole (ρ := ρ) boot hj hns hoth
    iprop([∗list] n ∈ cmsD d, maintAddrAt (G := Gg) noFloor c n.client n.id)
    (fun a => remoteAddr (Gg := Gg) (kvRG (GF := GF) kvAll (kvSysNs (Gg := Gg) c.γk γr gstOfNs) kvEop) a) hX
  simp only [startShares_node] at hnodes
  iapply hnodes
  imodintro
  isplitl []
  · iexact Hcs
  · iexact Ha

end start

variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  etcdFsSemOk GooseGlobalGS.gooseInvGS

/-- The two shares above boot the Go dispatcher at any non-backup index, even if another index runs backup. -/
theorem maintKVBoot [GoGlobalContext] [GoLocalContext] [go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions]
    [client.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions]
    (d : Deployment) (Hfips : crypto.fips140.GodebugFips140Off) (i : Nat) (hi : i < 2 ^ 63)
    (hn : ∀ w, d.workloads[i]? = some w → w.kind ≠ W64 24)
    (σ : state) (Hbl : (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] (ρ : RemoteGS) :
    Net.DistBootWpSLT etcdThreads 0 etcdSteps (clientProg d i) σ
      (orchAt (GF := etcdDistGF) (ρ := ρ) d i) ∧
    Net.DistBootWpSLT etcdThreads 0 etcdSteps (nodeProg d i) σ
      (nodeAt (GF := etcdDistGF) (ρ := ρ) d i) := by
  rw [← orchShareF_at d i hi, ← nodeShareF_at d i hi]
  refine ⟨orchBootOther d Hfips i σ Hbl ρ ?_, nodeBoot d Hfips i σ Hbl ρ⟩
  intro _ x _ hx
  rw [(W64_nat_bounds i hi).2] at hx
  exact hn x hx

end Perennial.EtcdGrove.etcd_dist
end
