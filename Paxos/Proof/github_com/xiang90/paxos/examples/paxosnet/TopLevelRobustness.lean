/- Lean-first (no Rocq counterpart).

paxos's top-level result (`Paxos/Spec/github_com/xiang90/paxos/examples/paxosnet/TopLevelRobustness.lean`),
proved over every deployment `d`, as vr's: a well-formed `d` (`d.WF`, made the class `PxCfg`) by the
bridge from the deployment's start (the registry, `d`'s addresses unset: `robust_of_distProtoRB`; the
network's initial state from `Robust`'s own premises, the addresses distinct and valid from `d.WF`),
paxos's start (`paxos_start`: the protocol's ghost state over `d`'s numbers of acceptors, learners and
clients, the addresses' protocols, remote's slot map with the serve addresses' call budgets, its
pending library over the register, every machine's share), and each machine's program from its share
(`ProgsLinked.lean`: `paxosnet`'s first-run boot, the deployment's literal, the entry point's spec over
the links, `Link.lean`); a malformed one by the same bridge at no address, every machine returning
after its check (`wp_*Prog_bad`).
-/
module

public import Paxos.Spec.github_com.xiang90.paxos.examples.paxosnet.TopLevelRobustness
public import Paxos.Proof.github_com.xiang90.paxos.examples.paxosnet.Link
public import Paxos.Proof.github_com.xiang90.paxos.examples.paxosnet.ProgsLinked
public import Net.Statement.DistBridge
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.counter.Shared

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net Robustness

namespace github_com.xiang90.paxos.examples.paxosnet

open EtcdGrove github_com.mit_pdos.etcd_grove.examples.lib.remote github_com.xiang90.paxos
open github_com.mit_pdos.etcd_grove.examples.lib.remote.counter (remoteGF)

attribute [local instance] netExts netExtsSemantics netExtsInterp netExts_hasNet netExts_hasReflect
  GooseGlobalGS.gooseInvGS

/-- **paxos, over every deployment** (see the statement's file). -/
theorem paxos_robust : paxos_robust.spec := by
  intro gctx lctx sem s0 d σ g threads hfresh hg hl
  have hnetG : (extGlobal netExt g.globalWorld).init := hg.1
  have hnetL : ∀ m ∈ paxos_dist.machines d σ, (extLocal netExt m.2.world).init :=
    fun m hm => (hl m (by simpa using hm)).1
  by_cases hD : d.WF
  · letI pcfg : PxCfg := ⟨d, hD⟩
    refine robust_of_distProtoRB (GF := remoteGF) d.addrs (paxos_dist.machines d σ) g threads
      remoteStepBound ?_ ⟨hD.nodup, hD.ok, hnetG, hnetL⟩ hfresh hg hl
    intro G π hrb
    iintro #Hreg Hs
    imod paxos_start (GF := remoteGF) (G := G) $$ Hreg Hs with ⟨%ρ, %Γ, %γp, Ho, Hcs, Has, Hls⟩
    imodintro
    iexists pxPs (G := G) (ρ := ρ) Γ γp d.clients.length d.acceptors.length
    isplitr
    · ipureintro
      intro i m hm hG hGG hctx _
      obtain ⟨G', ⟨Lexts, Llctx, Lenv, Lheap, Lgs, Lthr, Lcr⟩⟩ := hG
      dsimp only at hGG hctx
      subst hGG hctx
      letI hG : HeapGS .hasLC remoteGF := ⟨G', ⟨Lexts, Llctx, Lenv, Lheap, Lgs, Lthr, Lcr⟩⟩
      rcases paxos_dist.machines_getElem? d σ i m hm with ⟨rfl, rfl⟩ | ⟨c, hc, rfl, rfl⟩ |
        ⟨k, hk, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩
      · simp only [pxPs, ↓reduceIte]
        iintro HP Hgs
        iapply (wp_orchProg (ρ := ρ) EtcdGrove.paxosnet.wp_Orch Γ γp hrb) $$ HP Hgs
      · simp only [pxPs]
        rw [if_neg (by omega), if_pos (by omega), show 1 + c - 1 = c by omega]
        iintro HP Hgs
        iapply (wp_clientProg (ρ := ρ) EtcdGrove.paxosnet.wp_Client Γ c hc) $$ HP Hgs
      · simp only [pxPs]
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
          show 1 + d.clients.length + k - 1 - d.clients.length = k by omega]
        iintro HP Hgs
        iapply (wp_accProg EtcdGrove.paxosnet.wp_Acceptor Γ k hk) $$ HP Hgs
      · simp only [pxPs]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        iintro HP Hgs
        iapply (wp_lrnProg EtcdGrove.paxosnet.wp_Learner Γ j hj) $$ HP Hgs
    · iapply pxPs_split (G := G) (ρ := ρ) Γ γp σ
      iframe Ho Hcs Has Hls
  · refine robust_of_distProtoRB (GF := remoteGF) [] (paxos_dist.machines d σ) g threads
      remoteStepBound ?_ ⟨List.nodup_nil, by simp, hnetG, hnetL⟩ hfresh hg hl
    intro G π hrb
    iintro - -
    imodintro
    iexists fun _ => (iprop(True) : IProp remoteGF)
    isplitr
    · ipureintro
      intro i m hm hG hGG hctx _
      obtain ⟨G', ⟨Lexts, Llctx, Lenv, Lheap, Lgs, Lthr, Lcr⟩⟩ := hG
      dsimp only at hGG hctx
      subst hGG hctx
      letI hG : HeapGS .hasLC remoteGF := ⟨G', ⟨Lexts, Llctx, Lenv, Lheap, Lgs, Lthr, Lcr⟩⟩
      rcases paxos_dist.machines_getElem? d σ i m hm with ⟨rfl, rfl⟩ | ⟨c, hc, rfl, rfl⟩ |
        ⟨k, hk, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩
      · iintro - Hgs
        iapply (wp_orchProg_bad EtcdGrove.paxosnet.wp_OrchBad d hD) $$ Hgs
      · iintro - Hgs
        iapply (wp_clientProg_bad EtcdGrove.paxosnet.wp_ClientBad d hD c) $$ Hgs
      · iintro - Hgs
        iapply (wp_accProg_bad EtcdGrove.paxosnet.wp_AcceptorBad d hD k) $$ Hgs
      · iintro - Hgs
        iapply (wp_lrnProg_bad EtcdGrove.paxosnet.wp_LearnerBad d hD j) $$ Hgs
    · iapply (BigSepL.bigSepL_intro (P := (iprop(emp) : IProp remoteGF)) (fun _ _ _ => BI.true_intro))
      iempintro

#print axioms paxos_robust

end github_com.xiang90.paxos.examples.paxosnet
end Perennial
