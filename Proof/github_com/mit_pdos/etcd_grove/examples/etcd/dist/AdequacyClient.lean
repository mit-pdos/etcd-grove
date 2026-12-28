/- Lean-first (no Rocq counterpart).

# `etcd/dist`: the orchestrators' and the client machines' boots over the full dispatch (F8, `notes/etcd-dist-plan.md` §27.4)

The two client-side machine kinds of a deployment, safe from their boot shares at `EtcdBootNC`'s bounds
(`Net.DistBootWpSLT etcdThreads 0 etcdSteps`), for every workload kind (M1's `kvremote/AdequacyClient.lean`
`kvOrchBoot`/`kvNodeBoot`, over the full dispatch):
- `orchBootWith`: workload `j`'s orchestrator machine (`clientProg d j`), from `orchShareF d j` (`client/Shares.lean`: the
  start's `wlShare` of workload `j`, if `d` is well formed) and the backup rule in `backup/BootEndpointLinked.lean`;
- `nodeBoot`: the `n`-th client machine (`nodeProg d n`), from `nodeShareF d n` (its `wlNodeShare`).

Each is the machine's initialization (the registration rights, `client`'s package initialization, as M1's), the
deployment's literal, then the linked dispatch (`wp_OrchestratorFull`, `wp_NodeDeploymentFull`,
`client/DispatchLinked.lean`), whose machine-level pure premises are discharged here: a watch environment
(`wenv_nonempty`), the thread bound from `etcdThreads`, the receipt bound from `etcdSteps`, `EtcdError` an
`errors.As` target (`rpctypesEtcdError_asTarget`); the client machine's level token from its thread token
(`threadTok_level0`). The deployment-level ones (bounds, plain endpoints) the dispatch derives from `WellFormed`
itself, so neither boot takes `d.WellFormed` nor `d.cfg.auth = false` (with auth on, a well-formed deployment's
only workload is `auth` or `authLease`, whose shares `authShare`/`authLeaseShare` the auth starts give).

The backup client also uses its private disk and snapshot service address.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.BootBad
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.DispatchLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.putget.Defs

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic go_etcd_io.raft.v3 Net
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open github_com.mit_pdos.etcd_grove.examples.lib.remote

variable [ExtSemantics clockExt] [ClockSemOk]  -- the clock's semantics (lease-timing S3)
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue etcdNetExtsC_hasReflect etcdNetExtsC_hasClock
  etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall etcdFsSemOk GooseGlobalGS.gooseInvGS

/-- **Workload `j`'s orchestrator machine** (see the file header), from its share and a local startup rule for the backup arm. -/
theorem orchBootWith [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions]
    [cl_sem : client.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions]
    (d : Deployment) (Hfips : crypto.fips140.GodebugFips140Off) (j : Nat) (σ : state)
    (Hbl : (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] (ρ : RemoteGS)
    (Q : IProp etcdDistGF)
    (hlocal : ∀ L : GooseLocalGS etcdDistGF,
      letI hG : HeapGS .hasLC etcdDistGF := ⟨G, { L with goose_go_local_context := lctx }⟩
      ∀ [ThreadBoundLe etcdDistGF (2 ^ 29)] [ReceiptBoundLe etcdDistGF (2 ^ 60)],
        Q ∗ extsLocalStart (L := hG.goose_localGS) σ.world ⊢
        |={⊤}=> (⌜d.WellFormed⌝ -∗ backupAt (hG := hG) d (W64 j))) :
    Net.DistBootWpSLT etcdThreads 0 etcdSteps (clientProg d j) σ
      iprop(orchShareF (GF := etcdDistGF) (ρ := ρ) d (W64 j) ∗ Q) := by
  intro hG hGG hL hlo hrb hT
  obtain ⟨G', ⟨fl, lc, nh, gs, th, cr⟩⟩ := hG
  simp only at hGG hL
  subst hGG hL
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G', ⟨fl, lc, nh, gs, th, cr⟩⟩
  have hm : orchMachinePure (GF := etcdDistGF) :=
    ⟨etcd_putget_dist.wenv_nonempty mvcc.api.mvccApi_names_nonempty_law_holds,
      by rw [hT]; unfold etcdThreads; omega, by unfold etcdSteps at hrb; omega,
      EtcdGrove.rpctypesEtcdError_asTarget⟩
  haveI : ThreadBoundLe etcdDistGF (2 ^ 29) := ⟨by rw [hT]; unfold etcdThreads; omega⟩
  haveI : ReceiptBoundLe etcdDistGF (2 ^ 60) := ⟨by unfold etcdSteps at hrb; omega⟩
  iintro ⟨Hshare, HQ⟩ Hls Hgs Htok
  icases Net.localStart_fsEnv σ.world $$ Hls with ⟨%hE, Hls⟩
  imod hlocal hG.goose_localGS $$ [$HQ $Hls] with Hbackup
  imod (prometheus.regKeys_alloc (GF := etcdDistGF) client.regQs client_regQsOk) with ⟨%γreg, Hregs⟩
  letI : prometheus.PromRegGS etcdDistGF := ⟨γreg⟩
  ihave Hns := prometheus.idToks_regsFree (GF := etcdDistGF) client.regQs $$ Hregs
  ihave Hown := ownInitializing_of_empty (client.getIsPkgInit (GF := etcdDistGF)) $$ Hgs
  imodintro
  unfold clientProg
  wp_apply (client.wp_initialize' Hfips ((congrFun hE _).trans Hbl) _ client.getIsPkgInit_wf) $$ [Hown Hns] as ⟨-, #Hpkg⟩
  · iframe
  wp_bind (deploymentLit d)
  iapply wp_deploymentLit
  iintro %v #Hrepr
  wp_apply (wp_OrchestratorFull (GF := etcdDistGF) (hG := hG) (ρ := ρ) v d (W64 j)) $$ [Hshare Htok Hbackup]
  · (try iframe #)
    isplitr [Hshare Htok Hbackup]
    · ipureintro
      exact ⟨Hfips, hm⟩
    isplitl [Htok]
    · iexact Htok
    · iintro %hw
      iframe Hshare
      iapply Hbackup $$ %hw
  all_goals first | done | (ipureintro; rfl) | itrivial

/-- **The `n`-th client machine** (see the file header), from its share `nodeShareF d n`. -/
theorem nodeBoot [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [cl_sem : client.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions]
    (d : Deployment) (Hfips : crypto.fips140.GodebugFips140Off) (n : Nat) (σ : state)
    (Hbl : (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] (ρ : RemoteGS) :
    Net.DistBootWpSLT etcdThreads 0 etcdSteps (nodeProg d n) σ
      (nodeShareF (GF := etcdDistGF) (ρ := ρ) d (W64 n)) := by
  intro hG hGG hL hlo hrb hT
  obtain ⟨G', ⟨fl, lc, nh, gs, th, cr⟩⟩ := hG
  simp only at hGG hL
  subst hGG hL
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G', ⟨fl, lc, nh, gs, th, cr⟩⟩
  haveI : ThreadBoundLe etcdDistGF (2 ^ 30) := ⟨by rw [hT]; unfold etcdThreads; omega⟩
  have hm : nodeMachinePure (GF := etcdDistGF) :=
    ⟨etcd_putget_dist.wenv_nonempty mvcc.api.mvccApi_names_nonempty_law_holds,
      by rw [hT]; unfold etcdThreads; omega, EtcdGrove.rpctypesEtcdError_asTarget⟩
  iintro Hshare Hls Hgs Htok
  icases Net.localStart_fsEnv σ.world $$ Hls with ⟨%hE, -⟩
  icases (threadTok_level0 (GF := etcdDistGF)).1 $$ Htok with ⟨Hlt, -⟩
  imod (prometheus.regKeys_alloc (GF := etcdDistGF) client.regQs client_regQsOk) with ⟨%γreg, Hregs⟩
  letI : prometheus.PromRegGS etcdDistGF := ⟨γreg⟩
  ihave Hns := prometheus.idToks_regsFree (GF := etcdDistGF) client.regQs $$ Hregs
  ihave Hown := ownInitializing_of_empty (client.getIsPkgInit (GF := etcdDistGF)) $$ Hgs
  imodintro
  unfold nodeProg
  wp_apply (client.wp_initialize' Hfips ((congrFun hE _).trans Hbl) _ client.getIsPkgInit_wf) $$ [Hown Hns] as ⟨-, #Hpkg⟩
  · iframe
  wp_bind (deploymentLit d)
  iapply wp_deploymentLit
  iintro %v #Hrepr
  wp_apply (wp_NodeDeploymentFull (GF := etcdDistGF) (hG := hG) (ρ := ρ) v d (W64 n)) $$ [Hshare Hlt]
  · (try iframe #)
    isplitr [Hshare Hlt]
    · ipureintro
      exact ⟨Hfips, hm⟩
    isplitl [Hlt]
    · iexact Hlt
    · iintro %_
      iexact Hshare
  all_goals first | done | (ipureintro; rfl) | itrivial

section
variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
variable [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
variable [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions]
variable [cl_sem : client.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions]

/-- For a non-backup index the ordinary workload share suffices. -/
theorem orchBootOther (d : Deployment) (hfips : crypto.fips140.GodebugFips140Off)
    (idx : Nat) (σ : state) (hbl : (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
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
    unfold backupAt backupCall
    iintro %w %hw %hk
    exact absurd hk (hn hd w hw.1 hw.2))
  intro hG hGG hL hlo hrb hT
  iintro H
  iapply (hb hG hGG hL hlo hrb hT) $$ [H]
  iframe

end

end etcd_dist
end EtcdGrove
end Perennial

end
