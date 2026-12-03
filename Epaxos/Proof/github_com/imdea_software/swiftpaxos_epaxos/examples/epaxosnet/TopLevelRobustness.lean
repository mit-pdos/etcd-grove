/- Lean-first (no Rocq counterpart).

epaxos's top-level result (`Epaxos/Spec/.../epaxosnet/TopLevelRobustness.lean`), proved as vr's and
swiftpaxos's: by cases on the deployment `d`.

* **Well formed** (`d.WF`): the replica count `epNOf d hD` and the deployment class `EpCfg := ⟨d, hD, _⟩`; the deployment bridge
  (`Net/Statement/DistBridgeLis.lean`, `robust_of_distProtoLisRBTT`, with each machine's thread bound
  and the main thread's token) at the exact addresses `epAddrs` (the replicas' peer and net/rpc
  addresses, the clients' serve addresses: distinct and valid by `WF`) and the master's wildcard
  listener `masterLis` (it takes none of them: `WF.alone`), the network's start from `Robust`'s own
  premises; the start (`ep_start`: the names, the rpc world, the store's state, the master's and the
  replicas' machine resources, `clientInvs`), remote's map of operations over the clients' serve
  addresses, their remote protocols and the pending library over the store `epR γ`; then each
  machine's program from its share (`ProgsLinked.lean`), its entry point's linked spec (`Link.lean`).
* **Malformed**: the bridge at no address and no listener; every machine's program returns after its
  `WellFormed` check (`wp_*Prog_bad`).
-/
module

public import Epaxos.Spec.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.TopLevelRobustness
public import Epaxos.Proof.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.Link
public import Epaxos.Proof.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.ProgsLinked
public import Epaxos.Proof.github_com.imdea_software.swiftpaxos_epaxos.Interface.RpcHttpAddrNet
public import Epaxos.Proof.github_com.imdea_software.swiftpaxos_epaxos.wire.State.KeyComparator
public import Proof.github_com.emirpasic.gods.maps.treemap.Results
public import Net.Statement.DistBridgeLis
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.counter.Shared

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

noncomputable section

namespace Perennial
variable [Perennial.github_com.imdea_software.swiftpaxos_epaxos.model.EpN]

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net Robustness

namespace github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet

open EtcdGrove EtcdGrove.linkv github_com.mit_pdos.etcd_grove.examples.lib.remote
  github_com.imdea_software.swiftpaxos_epaxos github_com.imdea_software.swiftpaxos_epaxos.kvs
  github_com.imdea_software.swiftpaxos_epaxos.model
open github_com.mit_pdos.etcd_grove.examples.lib.remote.counter (remoteGF)

attribute [local instance] netExts netExtsSemantics netExtsInterp netExts_hasNet netExts_hasReflect
  GooseGlobalGS.gooseInvGS

/-- **epaxos, over every deployment** (see the statement's file). -/
theorem epaxos_robust : epaxos_robust.spec := by
  intro gctx lctx sem s0 d σ g hfresh hg hl
  have hnetG : (extGlobal netExt g.globalWorld).init := hg.1
  have hnetL : ∀ m ∈ epaxos_dist.machines d σ, (extLocal netExt m.2.world).init :=
    fun m hm => (hl m (by simpa using hm)).1
  by_cases hD : d.WF
  · letI : model.EpN := epNOf d hD
    letI ecfg : EpCfg := ⟨d, hD, by rw [model.nR_unfold]; rfl⟩
    refine Net.robust_of_distProtoLisRBTT (GF := remoteGF) epAddrs epLas
      (epaxos_dist.machines d σ) g rpcThreadBound remoteStepBound epLas_pairwise epLas_disj ?_
      ⟨epAddrs_nodup, epAddrs_ok, hnetG, hnetL⟩ hfresh hg hl
    intro G π hrb
    letI := netRpcHttpAddr remoteGF (Gg := G)
    iintro #Hreg Hs Hl
    unfold epAddrs epClientAddrs
    icases BigSepL.bigSepL_append.1 $$ Hs with ⟨Hss, Hsc⟩
    unfold epLas
    icases BigSepL.bigSepL_cons.1 $$ Hl with ⟨Hml, -⟩
    imod ep_start (G := G) $$ Hreg Hss Hml with ⟨%γ, %W, %HW, Hown, Hmr, Hrr, #Hci⟩
    have hcnd : clientAddrs.Nodup :=
      List.Nodup.sublist (List.sublist_append_right epStartAddrs epClientAddrs) epAddrs_nodup
    imod mapCtx_alloc (Gg := G) (I := EIn) ⊤ clientAddrs 6 hcnd with ⟨%ρ, -, #Hmap, Hbud⟩
    imod addrs_set_proto (Gg := G) ⊤ (fun a => reqP (Gg := G) (RBase.svc (epR γ)) a)
      (fun _ => repP (Gg := G) (RBase.svc (epR γ))) clientAddrs $$ Hreg Hsc with #Hpc
    have hv : own_state (G := G) γ (kvScan w8).init ⊢
        (epR (Gg := G) γ).sysState (epR (Gg := G) γ).B.init := .rfl
    ihave Hown := hv $$ Hown
    imod pend_alloc (Gg := G) (epR γ) ⊤ (epS0 (GF := remoteGF)) rfl $$ Hown with ⟨%γp, #Hpend, Hlib⟩
    ihave #Hra : [∗list] a ∈ clientAddrs, remoteAddr (Gg := G) (epR γ) a $$ [Hpc]
    · unfold remoteAddr svcAddr; iexact Hpc
    imodintro
    iexists epPs (G := G) (ρ := ρ) γ γp W d.clients.length
    isplitr
    · ipureintro
      intro i m hm hG hGG hctx hT
      obtain ⟨G', ⟨Lexts, Llctx, Lenv, Lheap, Lgs, Lthr, Lcr⟩⟩ := hG
      dsimp only at hGG hctx hT
      subst hGG hctx
      letI hG : HeapGS .hasLC remoteGF := ⟨G', ⟨Lexts, Llctx, Lenv, Lheap, Lgs, Lthr, Lcr⟩⟩
      letI : StateTreemap remoteGF :=
        StateTreemap.ofGods github_com.emirpasic.gods.maps.treemap.hyps_true
          github_com.imdea_software.swiftpaxos_epaxos.state.keyComparator_cmpOk
      letI : RpcHttpHyp remoteGF := EtcdGrove.dsvepaxos.netRpcHttpHyp
      letI : RpcFirstInit (GF := remoteGF) := rpcFirstInit_of net.rpc.NewServer.wp_owned hT
      have hrb' : receiptBound remoteGF ≤ 2 ^ 63 := hrb
      have hb' : threadBound remoteGF ≤ 2 ^ 31 ∧ receiptBound remoteGF ≤ 2 ^ 64 := by
        have : threadBound remoteGF ≤ 2 ^ 30 := hT
        constructor <;> omega
      rcases epaxos_dist.machines_getElem? d σ i m hm with ⟨rfl, rfl⟩ | ⟨c, hc, rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩
      · simp only [epPs, ↓reduceIte]
        iintro HP Hgs Htok
        iapply (wp_orchProg (ρ := ρ) EtcdGrove.dsvepaxos.wp_Orch γ γp hrb') $$ HP Hgs Htok
      · simp only [epPs]
        rw [if_neg (by omega), if_pos (by omega)]
        iintro HP Hgs Htok
        iapply (wp_clientProg (ρ := ρ) EtcdGrove.dsvepaxos.wp_Client γ c hc) $$ HP Hgs Htok
      · simp only [epPs]
        rw [if_neg (by omega), if_neg (by omega),
          show 1 + d.clients.length - d.clients.length = 1 by omega]
        iintro HP Hgs Htok
        iapply (wp_masterProg EtcdGrove.dsvepaxos.wp_Master γ W hb') $$ HP Hgs Htok
      · simp only [epPs]
        have hk5 : k < model.nR := by rw [model.nR_unfold]; exact hk
        rw [if_neg (by omega), if_neg (by omega),
          show 2 + d.clients.length + k - d.clients.length = k + 2 by omega]
        iintro HP Hgs Htok
        iapply (wp_replicaProg EtcdGrove.dsvepaxos.wp_Replica γ W k hk5 hb') $$ HP Hgs Htok
    · iapply epPs_split (G := G) (ρ := ρ) γ γp W σ HW
      isplitl [Hlib Hbud]
      · iunfold orchMach
        iframe Hlib Hbud
        iframe #
      isplitr [Hmr Hrr]
      · iunfold clientPers
        iframe #
      iframe Hmr Hrr
  · refine Net.robust_of_distProtoLisRBTT (GF := remoteGF) [] []
      (epaxos_dist.machines d σ) g rpcThreadBound remoteStepBound List.Pairwise.nil
      (by simp) ?_ ⟨List.nodup_nil, by simp, hnetG, hnetL⟩ hfresh hg hl
    intro G π hrb
    iintro - - -
    imodintro
    iexists fun _ => (iprop(True) : IProp remoteGF)
    isplitr
    · ipureintro
      intro i m hm hG hGG hctx hT
      obtain ⟨G', ⟨Lexts, Llctx, Lenv, Lheap, Lgs, Lthr, Lcr⟩⟩ := hG
      dsimp only at hGG hctx hT
      subst hGG hctx
      letI hG : HeapGS .hasLC remoteGF := ⟨G', ⟨Lexts, Llctx, Lenv, Lheap, Lgs, Lthr, Lcr⟩⟩
      letI : RpcFirstInit (GF := remoteGF) := rpcFirstInit_of net.rpc.NewServer.wp_owned hT
      rcases epaxos_dist.machines_getElem? d σ i m hm with ⟨rfl, rfl⟩ | ⟨c, hc, rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩
      · iintro - Hgs Htok
        iapply (wp_orchProg_bad EtcdGrove.dsvepaxos.wp_Orch_bad d hD) $$ Hgs Htok
      · iintro - Hgs Htok
        iapply (wp_clientProg_bad EtcdGrove.dsvepaxos.wp_Client_bad d hD c) $$ Hgs Htok
      · iintro - Hgs Htok
        iapply (wp_masterProg_bad EtcdGrove.dsvepaxos.wp_Master_bad d hD) $$ Hgs Htok
      · iintro - Hgs Htok
        iapply (wp_replicaProg_bad EtcdGrove.dsvepaxos.wp_Replica_bad d hD k) $$ Hgs Htok
    · iapply (BigSepL.bigSepL_intro (P := (iprop(emp) : IProp remoteGF))
        (fun _ _ _ => BI.true_intro))
      iempintro

#print axioms epaxos_robust

end github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet
end Perennial
