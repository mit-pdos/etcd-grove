/- Lean-first (no Rocq counterpart).

gryff's top-level result (`Gryff/Spec/gryff/examples/gryffnet/TopLevelRobustness.lean`), proved as
epaxos's and vr's: by cases on the deployment `d`.

* **Well formed** (`d.WF`): the replica count `model.GrN` (`d`'s number of replicas, 2 or 3 by `WF`)
  and the deployment class `GryffCfg := ⟨d, hD, rfl⟩`; the deployment bridge
  (`Net/Statement/DistBridgeLis.lean`, `robust_of_distProtoLisRBTT`, with each machine's thread bound
  and the main thread's token) at the client machines' serve addresses (distinct and valid by `WF`) and
  the servers' `2 nR + 1` wildcard listeners `gryffLas` (the master's net/rpc listener, the replicas' ports
  and net/rpc listeners: pairwise disjoint and taking no client address, by `WF.alone`), the network's
  start from `Robust`'s own premises; the start (`gryff_start`: the names, the rpc world, Gryff's ghost
  state and invariants, the listeners' protocols, the machines' shares, the register's half), remote's
  map of operations over the clients' serve addresses, their remote protocols and the pending library
  over the store `casR γ.proto`; then each machine's program from its share (`ProgsLinked.lean`), its
  entry point's linked spec (`Link.lean`).
* **Malformed**: the bridge at no address and no listener; every machine's program returns after its
  `WellFormed` check (`wp_*Prog_bad`).
-/
module

public import Gryff.Spec.gryff.examples.gryffnet.TopLevelRobustness
public import Gryff.Proof.gryff.examples.gryffnet.Link
public import Gryff.Proof.gryff.examples.gryffnet.ProgsLinked
public import Gryff.Proof.gryff.examples.gryffnet.StrIndexHolds
public import Proof.math.rand.Seed
public import Proof.math.Pow
public import Net.Statement.DistBridgeLis
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.counter.Shared

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net Robustness

namespace gryff.examples.gryffnet

open EtcdGrove github_com.mit_pdos.etcd_grove.examples.lib.remote Perennial.gryff
open github_com.mit_pdos.etcd_grove.examples.lib.remote.counter (remoteGF)

attribute [local instance] netExts netExtsSemantics netExtsInterp netExts_hasNet netExts_hasReflect
  GooseGlobalGS.gooseInvGS

/-- **gryff, over every deployment** (see the statement's file). -/
theorem gryff_robust : gryff_robust.spec := by
  intro gctx lctx sem s0 d σ g hfresh hg hl
  have hnetG : (extGlobal netExt g.globalWorld).init := hg.1
  have hnetL : ∀ m ∈ gryff_dist.machines d σ, (extLocal netExt m.2.world).init :=
    fun m hm => (hl m (by simpa using hm)).1
  by_cases hD : d.WF
  · letI grn : model.GrN := ⟨d.replicas.length, hD.nr_two, hD.nr_le⟩
    letI gcfg : GryffCfg := ⟨d, hD, rfl⟩
    refine Net.robust_of_distProtoLisRBTT (GF := remoteGF) clientAddrs gryffLas
      (gryff_dist.machines d σ) g rpcThreadBound remoteStepBound gryffLas_pairwise gryffLas_disj ?_
      ⟨clientAddrs_nodup, fun a ha => clientAddrs_ok ha, hnetG, hnetL⟩ hfresh hg hl
    intro G π hrb
    letI := netRpcHttpAddr remoteGF (Gg := G)
    iintro #Hreg Hs Hl
    imod gryff_start (G := G) $$ Hreg Hl with ⟨%γ, Hown, Hcl, Hsv⟩
    imod mapCtx_alloc (Gg := G) (I := In) ⊤ clientAddrs 12 clientAddrs_nodup with ⟨%ρ, -, #Hmap, Hbud⟩
    imod addrs_set_proto (Gg := G) ⊤ (fun a => reqP (Gg := G) (RBase.svc (casR γ.proto)) a)
      (fun _ => repP (Gg := G) (RBase.svc (casR γ.proto))) clientAddrs $$ Hreg Hs with #Hpc
    have hv : regHalf (GF := remoteGF) γ.proto (W64 0) ⊢
        (casR (GF := remoteGF) γ.proto).sysState (casR (GF := remoteGF) γ.proto).B.init := .rfl
    ihave Hown := hv $$ Hown
    imod pend_alloc (Gg := G) (casR γ.proto) ⊤ (casS0 (GF := remoteGF)) rfl $$ Hown
      with ⟨%γp, #Hpend, Hlib⟩
    ihave #Hra : [∗list] a ∈ clientAddrs, remoteAddr (Gg := G) (casR γ.proto) a $$ [Hpc]
    · unfold remoteAddr svcAddr; iexact Hpc
    imodintro
    iexists gryffPs (G := G) (ρ := ρ) γ γp d.clients.length
    isplitr
    · ipureintro
      intro i m hm hG hGG hctx hT
      obtain ⟨G', ⟨Lexts, Llctx, Lenv, Lheap, Lgs, Lthr, Lcr⟩⟩ := hG
      dsimp only at hGG hctx hT
      subst hGG hctx
      letI hG : HeapGS .hasLC remoteGF := ⟨G', ⟨Lexts, Llctx, Lenv, Lheap, Lgs, Lthr, Lcr⟩⟩
      letI : wire.BinaryVarintHyps remoteGF := EtcdGrove.gryff.binaryVarintHyps
      letI : netN.StringsIndexHyp remoteGF := instances.stringsIndexHyp_holds
      letI : lib.MathPowHyp remoteGF := ⟨EtcdGrove.math.Pow.wp_proof⟩
      letI : lib.RandSeedHyp remoteGF := ⟨math.rand.Seed.wp_proof⟩
      have hrb' : receiptBound remoteGF ≤ 2 ^ 63 := hrb
      have hT' : threadBound remoteGF ≤ 2 ^ 30 := hT
      have hb' : threadBound remoteGF ≤ 2 ^ 31 ∧ receiptBound remoteGF ≤ 2 ^ 64 := by
        constructor <;> omega
      rcases gryff_dist.machines_getElem? d σ i m hm with ⟨rfl, rfl⟩ | ⟨c, hc, rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩
      · simp only [gryffPs, ↓reduceIte]
        iintro HP Hgs Htok
        iapply (wp_orchProg (ρ := ρ) hT' EtcdGrove.gryff.wp_Orch γ.proto γp hrb') $$ HP Hgs Htok
      · simp only [gryffPs]
        rw [if_neg (by omega), if_pos (by omega), show 1 + c - 1 = c by omega]
        iintro HP Hgs Htok
        iapply (wp_clientProg (ρ := ρ) hT' EtcdGrove.gryff.wp_Client γ c hc) $$ HP Hgs Htok
      · simp only [gryffPs]
        rw [if_neg (by omega), if_neg (by omega),
          show 1 + d.clients.length - d.clients.length - 1 = 0 by omega]
        iintro HP Hgs Htok
        iapply (wp_masterProg hT' EtcdGrove.gryff.wp_Master γ hb') $$ HP Hgs Htok
      · simp only [gryffPs]
        have hk3 : k < model.nR := hk
        rw [if_neg (by omega), if_neg (by omega),
          show 2 + d.clients.length + k - d.clients.length - 1 = k + 1 by omega]
        iintro HP Hgs Htok
        iapply (wp_replicaProg hT' EtcdGrove.gryff.wp_Replica γ k hk3 hb') $$ HP Hgs Htok
    · iapply gryffPs_split (G := G) (ρ := ρ) γ γp σ
      iframe Hcl Hsv
      isplitl [Hlib Hbud]
      · iunfold orchMach
        iframe Hlib Hbud
        iframe #
      iframe #
  · refine Net.robust_of_distProtoLisRBTT (GF := remoteGF) [] []
      (gryff_dist.machines d σ) g rpcThreadBound remoteStepBound List.Pairwise.nil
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
      have hT' : threadBound remoteGF ≤ 2 ^ 30 := hT
      rcases gryff_dist.machines_getElem? d σ i m hm with ⟨rfl, rfl⟩ | ⟨c, hc, rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩
      · iintro - Hgs Htok
        iapply (wp_orchProg_bad hT' EtcdGrove.gryff.wp_Orch_bad d hD) $$ Hgs Htok
      · iintro - Hgs Htok
        iapply (wp_clientProg_bad hT' EtcdGrove.gryff.wp_Client_bad d hD c) $$ Hgs Htok
      · iintro - Hgs Htok
        iapply (wp_masterProg_bad hT' EtcdGrove.gryff.wp_Master_bad d hD) $$ Hgs Htok
      · iintro - Hgs Htok
        iapply (wp_replicaProg_bad hT' EtcdGrove.gryff.wp_Replica_bad d hD k) $$ Hgs Htok
    · iapply (BigSepL.bigSepL_intro (P := (iprop(emp) : IProp remoteGF))
        (fun _ _ _ => BI.true_intro))
      iempintro

#print axioms gryff_robust

end gryff.examples.gryffnet
end Perennial
