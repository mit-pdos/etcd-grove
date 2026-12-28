/- Lean-first (no Rocq counterpart).

# `etcd/dist/client`: the full dispatch, linked (F8, `notes/etcd-dist-plan.md` §27.3)

The orchestrator machine's and the client machine's entry points (`clientProg`, `nodeProg`) over every workload
kind, their callees' proofs linked:
- `wp_OrchestratorFull : Orchestrator.spec`: `Orchestrator`, `MainDeployment`, `MainReady` (F8's proofs) with the
  deployment's functions (`deployment`'s `Link`) and every arm's linked workload: kv M1's (`MainReady.wp_proofKv`,
  `RunKV`, `kvremote.wp_Orch`), watch `wp_RunWatch` (N10a, `WatchLinked`), cache `wp_RunCache` (F6, `CacheLinked`),
  compact `wp_RunCompact` (F5, `CompactLinked`), putget and durable `wp_RunPutGet`/`wp_RunDurable` (N9a,
  `KVWorkLinked`), the lease workloads `wp_RunLeaseRead`/`wp_RunLeaseCatchup`/`wp_RunLeaseExpiry` (F2/F7,
  `Results`), auth `wp_MainReadyAuth` (F7 S14, `RunAuthLinked`: `RunAuth` over the authd interim contracts and the
  `Auth_*` admin axioms), authLease `wp_RunAuthLease` (F7 fork, `RunAuthLeaseLinked`: `RunAuthLease` over the
  authd interim contracts, the `Lease_*On_dist` ones among them), authAdmin `wp_RunAuthAdmin` (#101 item 6,
  `RunAuthAdminLinked`: `RunAuthAdmin` over the admin calls' `.specO`), Maintenance
  `wp_RunMaint` at the shared member addresses, and health `wp_RunHealth` (#102 item 9, `HealthLinked`), and leasing `wp_RunLeasing`
  (#102 item 14, `RunLeasingLinked`).
  Locks uses `wp_RunLocks` with cleanup via the revocable service table.
- `wp_NodeDeploymentFull : NodeDeployment.spec`: `NodeDeployment`, `NodeMain` (F8's proofs) with the kv arm M1's
  (`NodeMain.wp_proofKv`, `kvremote.wp_NodeT`, at `kvAll` with no extension for kv and at `cacheG` with the change
  list `cacheT γc` for cache), the writer arm `wp_NodeMainWatch` (N10a, `WatchLinked`) and the auth
  arm `wp_NodeMainAuth` (F7 S13, `PrincipalsLinked`: the principal machines, over the authd interim contracts).

The workloads use the existing interim contracts.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.moveleader.Results
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.HealthLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunLeasingLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.downgrade.Results
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintStatusServe

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.Link
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Rotate
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunKV
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.MainReady
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.MainDeployment
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Orchestrator
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.NodeMain
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.NodeDeployment
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.WatchLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.CacheLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.CompactLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.MirrorLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.KubeLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.QuotaLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.StmLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.NamingLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.KVWorkLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Results
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.maint.Results
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintServiceLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.PrincipalsLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunAuthLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunAuthLeaseLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunAuthAdminLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunRecipesLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Link
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.KvLinked

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode Net client etcd_dist_client
open github_com.mit_pdos.etcd_grove.examples.lib.remote
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote

section links
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [etcdstart_sem : github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]
variable [rem_sem : github_com.mit_pdos.etcd_grove.examples.lib.remote.Assumptions]
variable [NaInvG GF]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.membership.Assumptions] [_root_.Perennial.sort.Assumptions]
  [_root_.Perennial.crypto.sha1.Assumptions] [encoding.binary.Assumptions]

/-- **Workload `j`'s orchestrator machine, of any workload** (`Orchestrator.spec`; see the file header). -/
theorem wp_OrchestratorFull [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    Orchestrator.spec (GF := GF) (hG := hG) :=
  Orchestrator.wp_proof
    (MainDeployment.wp_proof wp_WellFormed Deployment.wp_Endpoints Deployment.wp_HealthEndpoints Deployment.wp_Stops
      (MainReady.wp_proof wp_NodeCount
        (fun {π ρ} => MainReady.wp_proofKv _ wp_NodeCount (wp_RunKVNs (π := π) (ρ := ρ)))
        wp_RunWatch (wp_RunCache EtcdGrove.kvremote.wp_Codec) wp_RunCompact wp_RunMirror wp_RunKube wp_RunQuota wp_RunNaming wp_RunSTM wp_RunPutGet wp_RunDurable
        wp_RunLeaseRead (wp_RunLeaseCatchup (by
          intro γl γk req Φ
          unfold etcdLeaseGrantSpecLiveV
          iintro H
          iright
          iexact H)) wp_RunLocks wp_RunRecipes wp_RunLeasing wp_RunLeaseExpiry wp_MainReadyAuth wp_RunAuthLease
        wp_RunAuthAdmin
        (by
          intro π Γ H ha eps addrs loops rounds hV htb hne hok
          iintro %Φ ⟨#Hpkg, Hlt, #Heps, #Hmembers⟩ HΦ
          iapply (wp_RunMaint Γ.kv H eps addrs loops rounds hV htb hne hok) $$ [$Hpkg $Hlt $Heps] HΦ
          iapply (BigSepL.bigSepL_mono (fun {_ _} _ => ?_)) $$ Hmembers
          iintro ⟨#Hag, %mid, %fl, #Ha⟩
          iframe #
          iapply (maintService_of_addr _ Γ none mid H fl ha) $$ Ha)
        (by
          intro π Γ H ha eps addrs loops rounds hV htb hne hok
          iintro %Φ ⟨#Hpkg, Hlt, #Heps, #Hmembers⟩ HΦ
          iapply (wp_RunMoveLeader (fun _ a => iprop(⌜statusNoDowngrade a⌝)) pbStatusRequestT_reg pbStatusResponseT_reg eps addrs loops rounds hV htb hne hok)
            $$ [$Hpkg $Hlt $Heps] HΦ
          iapply (BigSepL.bigSepL_mono (fun {_ ep} _ => ?_)) $$ Hmembers
          iintro ⟨-, %mid, %fl, #Ha⟩
          iunfold moveLeaderMember
          isplitl []
          · iapply (statusRpcs_of_addr ep Γ none mid H fl ha) $$ Ha
          · iapply (moveLeaderService_of_addr _ Γ none mid H fl ha) $$ Ha)
        -- health (#102 item 9): `HealthLinked`
        wp_RunHealth
        -- downgrade (#102 item 10)
        (by
          intro π Γ H ha eps addrs rounds hV htb hne hok
          iintro %Φ ⟨#Hpkg, Hlt, #Heps, #Hmembers⟩ HΦ
          iapply (wp_RunDowngrade pbStatusRequestT_reg pbStatusResponseT_reg eps addrs rounds hV htb hne hok)
            $$ [$Hpkg $Hlt $Heps] HΦ
          iapply (BigSepL.bigSepL_mono (fun {_ ep} _ => ?_)) $$ Hmembers
          iintro ⟨-, %mid, %fl, #Ha⟩
          iapply (downgradeMember_of_addr ep Γ none mid H fl ha) $$ Ha)))

/-- **The `n`-th client machine, of any workload** (`NodeDeployment.spec`; see the file header). -/
theorem wp_NodeDeploymentFull [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] [ThreadBoundLe GF (2 ^ 30)] : NodeDeployment.spec (GF := GF) (hG := hG) :=
  NodeDeployment.wp_proof wp_WellFormed Deployment.wp_Endpoints Deployment.wp_Node
    (NodeMain.wp_proof wp_NodeCount
      (by
        intro π ρ G T hT
        exact NodeMain.wp_proofKv _ _ wp_NodeCount Rotate.wp_proof (EtcdGrove.kvremote.wp_NodeT (ρ := ρ) G T hT)
          (EtcdGrove.kvremote.wp_NodeNS (ρ := ρ)))
      wp_NodeMainWatch wp_NodeMainAuth)

end links

end etcd_dist
end EtcdGrove
end Perennial

end
