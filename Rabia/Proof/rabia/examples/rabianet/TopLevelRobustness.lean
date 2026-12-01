/- Lean-first (no Rocq counterpart).

rabia's top-level result (`Rabia/Spec/rabia/examples/rabianet/TopLevelRobustness.lean`), proved over
every deployment `d`, as vr's and swiftpaxos's (notes/rabia-plain-plan.md §8, "B3c"):

* a well-formed `d` (`d.WF`, made the class `RbCfg`): the bridge from the deployment's start
  (`robust_of_distProtoRB` at `d.addrs`, distinct and valid from `d.WF`; the network's initial state
  from `Robust`'s own premises), rabia's start (`Core/Start.lean`'s `start`, at its order of the
  addresses `startAddrs`, a permutation of `d.addrs`: the shares, the key-value state, the client
  machines' serve addresses still unset), remote's map of operations over the serve addresses with
  their call budgets (24 each), those addresses' remote protocols, remote's pending library over the
  key-value state, and each machine's program from its share (`ProgsLinked.lean`: `rabianet`'s
  first-run boot, the deployment's literal, the entry point's spec over the links, `Link.lean`);
* a malformed one: the same bridge at no address, every machine returning after its check
  (`wp_*Prog_bad`).

**Not closed yet: go-redis's initializer** (notes/rabia-plain-plan.md §7 Q1). The machines' boot
takes it as the class `github_com.go_redis.redis.v8.InitHyp` (the generated `Init`'s, `BootLinked`),
so the theorem here is `rabia_robust_of`, which takes exactly that hypothesis (at every machine's
heap) and proves `rabia_robust.spec`; `rabia_robust` itself waits on the decision of Q1.
-/
module

public import Rabia.Spec.rabia.examples.rabianet.TopLevelRobustness
public import Rabia.Proof.rabia.examples.rabianet.Link
public import Rabia.Proof.rabia.examples.rabianet.ProgsLinked
public import Rabia.Proof.github_com.gogo.protobuf.proto.HypsHoldLinked
public import Rabia.Proof.github_com.rs.zerolog.HypsHoldLinked
public import Proof.math.rand.RandsLinked
public import Proof.os.signal.Notify
public import Net.Statement.DistBridge
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.counter.Shared

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net Robustness

namespace rabia.examples.rabianet

open EtcdGrove github_com.mit_pdos.etcd_grove.examples.lib.remote Perennial.rabia
open github_com.mit_pdos.etcd_grove.examples.lib.remote.counter (remoteGF)

attribute [local instance] netExts netExtsSemantics netExtsInterp netExts_hasNet netExts_hasReflect
  GooseGlobalGS.gooseInvGS

/-- **rabia, over every deployment** (see the statement's file), from go-redis's initializer's
hypothesis (`InitHyp`, at every machine's heap; notes/rabia-plain-plan.md §7 Q1). -/
theorem rabia_robust_of
    (hri : ∀ [GoGlobalContext] [HeapGS .hasLC remoteGF] [go.Semantics],
      github_com.go_redis.redis.v8.InitHyp remoteGF) :
    rabia_robust.spec := by
  intro gctx lctx sem s0 d σ g threads hfresh hg hl
  have hnetG : (extGlobal netExt g.globalWorld).init := hg.1
  have hnetL : ∀ m ∈ rabia_dist.machines d σ, (extLocal netExt m.2.world).init :=
    fun m hm => (hl m (by simpa using hm)).1
  by_cases hD : d.WF
  · letI rcfg : RbCfg := ⟨d, hD⟩
    refine robust_of_distProtoRB (GF := remoteGF) d.addrs (rabia_dist.machines d σ) g threads
      remoteStepBound ?_ ⟨hD.nodup, hD.ok, hnetG, hnetL⟩ hfresh hg hl
    intro G π hrb
    iintro #Hreg Hs
    ihave Hs : [∗list] a ∈ startAddrs, addrUnset (Gg := G) a $$ [Hs]
    · iapply (BigSepL.bigSepL_perm startAddrs_perm).2
      iexact Hs
    imod start (G := G) $$ Hreg Hs with ⟨%γ, Hoc, Hcs, Hss, Hkv, Hun⟩
    imod mapCtx_alloc (Gg := G) (I := KIn) ⊤ RbCfg.cfgD.serveAddrs 24 serveAddrs_nodup
      with ⟨%ρ, %hbud, #Hmap, Hbud⟩
    imod addrs_set_proto (Gg := G) ⊤
      (fun a => github_com.mit_pdos.etcd_grove.examples.lib.remote.reqP (Gg := G)
        (RBase.svc (kvR γ)) a)
      (fun _ => github_com.mit_pdos.etcd_grove.examples.lib.remote.repP (Gg := G)
        (RBase.svc (kvR γ))) RbCfg.cfgD.serveAddrs $$ Hreg Hun with #Hpc
    have hv : kvState (G := G) γ.rab (model.kv GoString GoString).init ⊢
        (kvR (Gg := G) γ).sysState (kvR (Gg := G) γ).B.init := .rfl
    ihave Hkv := hv $$ Hkv
    imod pend_alloc (Gg := G) (kvR γ) ⊤ (kvS0 (GF := remoteGF)) rfl $$ Hkv
      with ⟨%γp, #Hpend, Hlib⟩
    ihave #Hra : [∗list] a ∈ RbCfg.cfgD.serveAddrs, remoteAddr (Gg := G) (kvR γ) a $$ [Hpc]
    · unfold remoteAddr svcAddr; iexact Hpc
    imodintro
    iexists rbPs (G := G) (ρ := ρ) γ γp d.clients.length
    isplitr
    · ipureintro
      intro i m hm hG hGG hctx
      obtain ⟨G', ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩ := hG
      dsimp only at hGG hctx
      subst hGG hctx
      letI hG : HeapGS .hasLC remoteGF := ⟨G', ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩
      haveI : github_com.go_redis.redis.v8.InitHyp remoteGF := hri
      haveI : github_com.gogo.protobuf.proto.Hyps remoteGF := github_com.gogo.protobuf.proto.hyps_holds
      haveI : github_com.rs.zerolog.Hyps remoteGF := github_com.rs.zerolog.hyps_holds
      haveI : math.rand.Hyps remoteGF := math.rand.rng.hyps_holds
      haveI : os.signal.NoSignals os.signal.quietSigs remoteGF := ⟨os.signal.Notify.wp_proofQuietSigs⟩
      rcases rabia_dist.machines_getElem? d σ i m hm with ⟨rfl, rfl⟩ | ⟨c, hc, rfl, rfl⟩ |
        ⟨k, hk, rfl, rfl⟩
      · simp only [rbPs, ↓reduceIte]
        iintro HP Hgs
        iapply (wp_orchProg (ρ := ρ) EtcdGrove.rabia.wp_Orch γ γp hrb) $$ HP Hgs
      · simp only [rbPs]
        rw [if_neg (by omega), if_pos (by omega), show 1 + c - 1 = c by omega]
        have hc' : c < nC := hc
        have hb : ρ.bud (cliAddr c) = some 24 := by
          rw [hbud, if_pos (cliAddr_mem hc')]
        iintro HP Hgs
        iapply (wp_clientProg (ρ := ρ) EtcdGrove.rabia.wp_Client γ c hc' hb) $$ HP Hgs
      · simp only [rbPs]
        rw [if_neg (by omega), if_neg (by omega),
          show 1 + d.clients.length + k - 1 - d.clients.length = k by omega]
        iintro HP Hgs
        iapply (wp_serverProg EtcdGrove.rabia.wp_Server γ k hk) $$ HP Hgs
    · iapply rbPs_split (G := G) (ρ := ρ) γ γp σ
      isplitl [Hoc Hlib Hbud]
      · iunfold orchShare
        iframe Hoc Hlib Hbud
        iframe #
      isplitr [Hcs Hss]
      · iunfold clientPers
        iframe #
      iframe Hcs Hss
  · refine robust_of_distProtoRB (GF := remoteGF) [] (rabia_dist.machines d σ) g threads
      remoteStepBound ?_ ⟨List.nodup_nil, by simp, hnetG, hnetL⟩ hfresh hg hl
    intro G π hrb
    iintro - -
    imodintro
    iexists fun _ => (iprop(True) : IProp remoteGF)
    isplitr
    · ipureintro
      intro i m hm hG hGG hctx
      obtain ⟨G', ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩ := hG
      dsimp only at hGG hctx
      subst hGG hctx
      letI hG : HeapGS .hasLC remoteGF := ⟨G', ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩
      haveI : github_com.go_redis.redis.v8.InitHyp remoteGF := hri
      haveI : github_com.gogo.protobuf.proto.Hyps remoteGF := github_com.gogo.protobuf.proto.hyps_holds
      rcases rabia_dist.machines_getElem? d σ i m hm with ⟨rfl, rfl⟩ | ⟨c, hc, rfl, rfl⟩ |
        ⟨k, hk, rfl, rfl⟩
      · iintro - Hgs
        iapply (wp_orchProg_bad EtcdGrove.rabia.wp_Orch_bad d hD) $$ Hgs
      · iintro - Hgs
        iapply (wp_clientProg_bad EtcdGrove.rabia.wp_Client_bad d hD c) $$ Hgs
      · iintro - Hgs
        iapply (wp_serverProg_bad EtcdGrove.rabia.wp_Server_bad d hD k) $$ Hgs
    · iapply (BigSepL.bigSepL_intro (P := (iprop(emp) : IProp remoteGF)) (fun _ _ _ => BI.true_intro))
      iempintro

#print axioms rabia_robust_of

end rabia.examples.rabianet
end Perennial
