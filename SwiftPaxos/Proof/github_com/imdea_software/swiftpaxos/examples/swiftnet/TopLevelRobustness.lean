/- Lean-first (no Rocq counterpart).

swiftpaxos's top-level result (`SwiftPaxos/Spec/github_com/imdea_software/swiftpaxos/examples/swiftnet/
TopLevelRobustness.lean`), proved over every deployment `d`, as vr's (notes/swiftpaxos-plain-plan.md §8,
"B3c"):

* a well-formed `d` (`d.WF`, made the class `SwCfg`): the bridge over the two extensions
  (`Bridge.lean`, `robust_of_distProtoLisRBTT_sha`) at the deployment's exact addresses `swAddrs` and
  its wildcard listeners `swLas` (their distinctness and validity from `d.WF`: `swAddrs_nodup`,
  `swAddrs_ok`, `swLas_pairwise`, `swLas_disj`; the network's initial state from `Robust`'s own
  premises), then the start (`sw_start`: the names, the rpc world, remote's store's ghost variable,
  the machines' shares), remote's map of operations over the clients' serve addresses with their
  call budgets, those addresses' remote protocols, remote's pending library over the store `swRK γk`,
  and each machine's program from its share (`ProgsLinked.lean`: `swiftnet`'s first-run boot, the
  deployment's literal, the entry point's spec over the links, `Link.lean`);
* a malformed one: the same bridge at no address and no listener, every machine returning after its
  check (`wp_*Prog_bad`).
-/
module

public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.HypsHoldLinked
public import Proof.math.rand.RandsLinked
public import Proof.os.signal.Notify
public import SwiftPaxos.Spec.github_com.imdea_software.swiftpaxos.examples.swiftnet.TopLevelRobustness
public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.examples.swiftnet.Link
public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.examples.swiftnet.ProgsLinked
public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.examples.swiftnet.Bridge
public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.examples.swiftnet.Start
public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.lib.RpcHttpAddrNet
public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.lib.RpcBoot

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net Robustness Dsv

namespace github_com.imdea_software.swiftpaxos.examples.swiftnet

open EtcdGrove EtcdGrove.linkv github_com.mit_pdos.etcd_grove.examples.lib.remote
  github_com.imdea_software.swiftpaxos github_com.imdea_software.swiftpaxos.cnode

attribute [local instance] netShaExts netShaExtsSemantics netShaExtsInterp netShaExts_has
  netShaExts_hasSha256 netShaExts_hasReflect GooseGlobalGS.gooseInvGS

-- The hypotheses on swiftpaxos's callees, closed (`lib/LibDepsLinked.lean`,
-- `InternalDepsLinked.lean`; CLAUDE.md, "Import tiers").
attribute [local instance] swiftBufioDeps_holds swiftNetDeps_holds swiftKitDeps_holds

/-- `sw_start` at the libraries `libsAt l π`, its net resources at `π` itself. -/
theorem sw_start_at [GoGlobalContext] [G : GooseGlobalGS .hasLC netDistGF] [SwCfg]
    (l : SwiftNetPkgState netDistGF) (π : NetProtoGS)
    (RA : @RpcHttpAddr netDistGF G (libsAt l π)) :
    letI := libsAt l π; ⊢ regCtx (π := π) -∗ ([∗list] a ∈ swStartAddrs, addrUnset a) -∗
      ([∗list] la ∈ swLas, lisUnset la) ={⊤}=∗
      ∃ (γ : SwiftNames netDistGF) (γk : GName),
        common γ ∗ conf.writer γ ∗ cnode.linkInv γ γk ∗
        cnode.sysK γk (examples.swiftnet.swB.init) ∗
        ([∗list] c ∈ List.range nClients, clientNodeShare γ c) ∗
        ([∗list] i ∈ List.range (nReplicas + 1), serverShare γ i) :=
  @sw_start _ G (libsAt l π) _ RA

/-- **swiftpaxos, over every deployment** (see the statement's file). -/
theorem swiftpaxos_robust : swiftpaxos_robust.spec := by
  intro gctx lctx sem s0 d σ g Hfips hfresh hg hl
  have hnetG : (extGlobal netExt g.globalWorld).init := hg.1
  have hnetL : ∀ m ∈ swiftpaxos_dist.machines d σ, (extLocal netExt m.2.world).init :=
    fun m hm => (hl m (by simpa using hm)).1
  by_cases hD : d.WF
  · letI scfg : SwCfg := ⟨d, hD⟩
    refine robust_of_distProtoLisRBTT_sha (GF := netDistGF) swAddrs swLas
      (swiftpaxos_dist.machines d σ) g rpcThreadBound remoteStepBound swLas_pairwise swLas_disj ?_
      ⟨swAddrs_nodup, swAddrs_ok, hnetG, hnetL⟩ hfresh hg hl
    intro G π hrb
    let l : SwiftNetPkgState netDistGF := encoding.gob.swiftLibsOf π
    letI := libsAt l π
    letI := netRpcHttpAddr netDistGF (Gg := G)
    iintro #Hreg Hs Hl
    icases BigSepL.bigSepL_append.1 $$ Hs with ⟨Hss, Hsc⟩
    imod sw_start_at l π (netRpcHttpAddr netDistGF (Gg := G)) $$ Hreg Hss Hl
      with ⟨%γ, %γk, #Hcom, Hw, #Hli, Hsys, Hcs, Hsv⟩
    have hcnd : clientAddrs.Nodup :=
      List.Nodup.sublist (List.sublist_append_right swStartAddrs clientAddrs) swAddrs_nodup
    imod mapCtx_alloc (Gg := G) (I := KIn) ⊤ clientAddrs 24 hcnd with ⟨%ρ, -, #Hmap, Hbud⟩
    imod addrs_set_proto (Gg := G) ⊤ (fun a => reqP (Gg := G) (RBase.svc (swRK (G := G) γk)) a)
      (fun _ => repP (Gg := G) (RBase.svc (swRK (G := G) γk))) clientAddrs $$ Hreg Hsc with #Hpc
    haveI : ∀ st, Timeless ((swRK (G := G) γk).sysState st) := fun st => by
      unfold swRK swR; dsimp only; infer_instance
    have hv : cnode.sysK (G := G) γk swB.init ⊢
        (swRK (G := G) γk).sysState (swRK (G := G) γk).B.init := .rfl
    ihave Hsys := hv $$ Hsys
    imod pend_alloc (Gg := G) (swRK (G := G) γk) ⊤ (swS0 (GF := netDistGF)) rfl $$ Hsys
      with ⟨%γp, #Hpend, Hlib⟩
    ihave #Hra : [∗list] a ∈ clientAddrs, remoteAddr (Gg := G) (swRK (G := G) γk) a $$ [Hpc]
    · unfold remoteAddr svcAddr; iexact Hpc
    imodintro
    iexists swPs (G := G) (ρ := ρ) γ γk γp d.clients.length
    isplitr
    · ipureintro
      intro i m hm hG hGG hctx hT
      obtain ⟨G', ⟨Lexts, Llctx, Lenv, Lheap, Lgs, Lthr, Lcr⟩⟩ := hG
      dsimp only at hGG hctx hT
      subst hGG hctx
      letI hG : HeapGS .hasLC netDistGF := ⟨G', ⟨Lexts, Llctx, Lenv, Lheap, Lgs, Lthr, Lcr⟩⟩
      letI : SwiftHyps netDistGF := swiftHyps_holds π
      letI : math.rand.Hyps netDistGF := math.rand.rng.hyps_holds
      letI : os.signal.NoSignals usr1Sigs netDistGF := ⟨os.signal.Notify.wp_proofUsr1Sigs⟩
      letI : SwiftOsRandom netDistGF := swiftOsRandom_holds π
      letI : RpcHttpHyp netDistGF := EtcdGrove.dsvswiftpaxos.netRpcHttpHyp
      letI : RpcFirstInit (GF := netDistGF) := rpcFirstInit_of net.rpc.NewServer.wp_owned hT
      have hrb' : receiptBound netDistGF ≤ 2 ^ 63 := hrb
      have hb' : threadBound netDistGF ≤ 2 ^ 31 ∧ receiptBound netDistGF ≤ 2 ^ 64 := by
        have : threadBound netDistGF ≤ 2 ^ 30 := hT
        constructor <;> omega
      rcases swiftpaxos_dist.machines_getElem? d σ i m hm with ⟨rfl, rfl⟩ | ⟨c, hc, rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩
      · simp only [swPs, ↓reduceIte]
        iintro HP Hgs Htok
        iapply (wp_orchProg (Hfips := Hfips) (ρ := ρ) EtcdGrove.dsvswiftpaxos.wp_Orch γ γk γp hrb') $$ HP Hgs Htok
      · simp only [swPs]
        rw [if_neg (by omega), if_pos (by omega), show 1 + c - 1 = c by omega]
        iintro HP Hgs Htok
        iapply (wp_clientProg (Hfips := Hfips) (ρ := ρ) EtcdGrove.dsvswiftpaxos.wp_Client γ γk c hc hb'.2)
          $$ HP Hgs Htok
      · simp only [swPs]
        rw [if_neg (by omega), if_neg (by omega),
          show 1 + d.clients.length - 1 - d.clients.length = 0 by omega]
        iintro HP Hgs Htok
        iapply (wp_masterProg (Hfips := Hfips) EtcdGrove.dsvswiftpaxos.wp_Master γ hb') $$ HP Hgs Htok
      · simp only [swPs]
        rw [if_neg (by omega), if_neg (by omega),
          show 2 + d.clients.length + k - 1 - d.clients.length = k + 1 by omega]
        iintro HP Hgs Htok
        iapply (wp_replicaProg (Hfips := Hfips) EtcdGrove.dsvswiftpaxos.wp_Replica γ k hk hb') $$ HP Hgs Htok
    · iapply swPs_split (G := G) (ρ := ρ) γ γk γp σ
      isplitl [Hw Hlib Hbud]
      · iunfold orchMach
        iframe Hw Hlib Hbud
        iframe #
      isplitr [Hcs Hsv]
      · iunfold clientPers
        iframe #
      iframe Hcs Hsv
  · refine robust_of_distProtoLisRBTT_sha (GF := netDistGF) [] []
      (swiftpaxos_dist.machines d σ) g rpcThreadBound remoteStepBound List.Pairwise.nil
      (by simp) ?_ ⟨List.nodup_nil, by simp, hnetG, hnetL⟩ hfresh hg hl
    intro G π hrb
    let l : SwiftNetPkgState netDistGF := encoding.gob.swiftLibsOf π
    letI := libsAt l π
    letI := netRpcHttpAddr netDistGF (Gg := G)
    iintro - - -
    imodintro
    iexists fun _ => (iprop(True) : IProp netDistGF)
    isplitr
    · ipureintro
      intro i m hm hG hGG hctx hT
      obtain ⟨G', ⟨Lexts, Llctx, Lenv, Lheap, Lgs, Lthr, Lcr⟩⟩ := hG
      dsimp only at hGG hctx hT
      subst hGG hctx
      letI hG : HeapGS .hasLC netDistGF := ⟨G', ⟨Lexts, Llctx, Lenv, Lheap, Lgs, Lthr, Lcr⟩⟩
      letI : SwiftHyps netDistGF := swiftHyps_holds π
      letI : math.rand.Hyps netDistGF := math.rand.rng.hyps_holds
      letI : os.signal.NoSignals usr1Sigs netDistGF := ⟨os.signal.Notify.wp_proofUsr1Sigs⟩
      letI : SwiftOsRandom netDistGF := swiftOsRandom_holds π
      letI : RpcHttpHyp netDistGF := EtcdGrove.dsvswiftpaxos.netRpcHttpHyp
      -- the boot's statement names the client count (`RpcBoot.lean`'s section binds `SwCounts`);
      -- a malformed deployment has none, and the boot uses none: any will do
      letI : SwCounts := ⟨1, Nat.le_refl 1, by decide⟩
      letI : RpcFirstInit (GF := netDistGF) := rpcFirstInit_of net.rpc.NewServer.wp_owned hT
      rcases swiftpaxos_dist.machines_getElem? d σ i m hm with ⟨rfl, rfl⟩ | ⟨c, hc, rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩
      · iintro - Hgs Htok
        iapply (wp_orchProg_bad (Hfips := Hfips) EtcdGrove.dsvswiftpaxos.wp_Orch_bad d hD) $$ Hgs Htok
      · iintro - Hgs Htok
        iapply (wp_clientProg_bad (Hfips := Hfips) EtcdGrove.dsvswiftpaxos.wp_Client_bad d hD c) $$ Hgs Htok
      · iintro - Hgs Htok
        iapply (wp_masterProg_bad (Hfips := Hfips) EtcdGrove.dsvswiftpaxos.wp_Master_bad d hD) $$ Hgs Htok
      · iintro - Hgs Htok
        iapply (wp_replicaProg_bad (Hfips := Hfips) EtcdGrove.dsvswiftpaxos.wp_Replica_bad d hD k) $$ Hgs Htok
    · iapply (BigSepL.bigSepL_intro (P := (iprop(emp) : IProp netDistGF))
        (fun _ _ _ => BI.true_intro))
      iempintro

#print axioms swiftpaxos_robust

end github_com.imdea_software.swiftpaxos.examples.swiftnet
end Perennial
