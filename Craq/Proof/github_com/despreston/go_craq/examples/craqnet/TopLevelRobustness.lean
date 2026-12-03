/- Lean-first (no Rocq counterpart).

craq's top-level result (`Craq/Spec/github_com/despreston/go_craq/examples/craqnet/TopLevelRobustness.lean`,
`craq_robust`), proved (vr's and swiftpaxos's form): over every deployment `d`. On a well-formed one
(`DeployCfg`), from the deployment's start (the registry, `d`'s addresses unset): the protocol's ghost
start over `d`'s chain (`craq_alloc`), the net/rpc world at the coordinator's and the chain's
addresses, served over HTTP (`craq_rpc_alloc`), remote's map of operations at the clients' serve
addresses, their remote protocols, the configuration addresses' `confProto`, remote's pending library
over the key-value state, and each machine's program from its share (`ProgsLinked.lean`), through
`Net.robust_of_distProtoLisRBTT` (no wildcard listener; the machine's thread token, which
`http.ListenAndServe` takes; each machine's thread bound `threadBound ≤ 2 ^ 30` from `Robust`'s
`rpcThreadBound`; runs of fewer than `2 ^ 63` steps). The bridge's `DistDeploy d.addrs` is `WF`'s
distinctness and validity and `Robust`'s initial states. On a malformed one, the bridge at no address
and every program's `_bad` variant.
-/
module

public import Craq.Spec.github_com.despreston.go_craq.examples.craqnet.TopLevelRobustness
public import Craq.Proof.github_com.despreston.go_craq.examples.craqnet.Link
public import Craq.Proof.github_com.despreston.go_craq.examples.craqnet.ProgsLinked
public import Craq.Proof.github_com.despreston.go_craq.Craq.LogAx
public import Net.Statement.DistBridge
public import Net.Statement.DistBridgeLis
public import GooseLang.Ext.Net.Deploy
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.counter.Shared

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net Robustness

namespace github_com.despreston.go_craq.examples.craqnet

open EtcdGrove github_com.mit_pdos.etcd_grove.examples.lib.remote github_com.despreston.go_craq
open github_com.mit_pdos.etcd_grove.examples.lib.remote.counter (remoteGF)

attribute [local instance] netExts netExtsSemantics netExtsInterp netExts_hasNet netExts_hasReflect
  GooseGlobalGS.gooseInvGS

section alloc
variable [GoGlobalContext] [G : GooseGlobalGS HasLC.hasLC remoteGF] [NetProtoGS]

/-- The addresses' protocols in world `W` give their `httpRpcAddr`, if `W`'s handshake is HTTP's
everywhere. -/
theorem craq_rpcAddrs (W : net.rpc.RpcWorld remoteGF)
    (hW : ∀ a, W.hs a = net.rpc.connectReq net.rpc.defaultRPCPath ∧
      W.hsAns a = net.rpc.connectAns) :
    ∀ addrs : List GoString,
    ⊢ inv net.rpc.regN' (net.rpc.regInv (Gg := G) W) -∗
      ([∗list] a ∈ addrs, addrProto (Gg := G) a (net.rpc.reqProto W a) (net.rpc.respProto W a)) -∗
      [∗list] a ∈ addrs, httpRpcAddr (Gg := G) W a
  | [] => by
    iintro - -
    iapply BigSepL.bigSepL_nil.2; iempintro
  | a :: addrs => by
    iintro #Hr Hs
    icases BigSepL.bigSepL_cons.1 $$ Hs with ⟨#Ha, Hs⟩
    iapply BigSepL.bigSepL_cons.2
    isplitr
    · unfold httpRpcAddr net.rpc.rpcAddrP
      iframe Ha Hr
      ipureintro; exact hW a
    · iapply craq_rpcAddrs W hW addrs $$ Hr Hs

/-- **The net/rpc world's allocation** (proved; it was the premise `rpcAlloc`): from the start's
registry and the addresses unset, a world with the given method specs and HTTP's handshake at
every address (models-rpc-http's `RpcWorld` fields), every address serving it over HTTP. -/
theorem craq_rpc_alloc (SS : GoString → GoString → Option (net.rpc.MethodSpec remoteGF))
    (addrs : List GoString) :
    ⊢ regCtx (Gg := G) -∗ ([∗list] a ∈ addrs, addrUnset (Gg := G) a) ={⊤}=∗
      ∃ W : net.rpc.RpcWorld remoteGF, ⌜W.SS = SS⌝ ∗ [∗list] a ∈ addrs, httpRpcAddr (Gg := G) W a := by
  iintro #Hreg Hs
  imod ghost_map_alloc_empty (GF := remoteGF) (K := Nat) (V := net.rpc.RpcConnNames) with ⟨%γw, Hw⟩
  let W : net.rpc.RpcWorld remoteGF :=
    { SS := SS, reg := γw, hs := fun _ => net.rpc.connectReq net.rpc.defaultRPCPath,
      hsAns := fun _ => net.rpc.connectAns }
  imod inv_alloc net.rpc.regN' ⊤ (net.rpc.regInv (Gg := G) W) $$ [Hw] with #HregW
  · inext
    unfold net.rpc.regInv
    iexists ∅
    have hreg : W.reg = γw := rfl
    rw [hreg]
    iframe Hw
    iapply BigSepM.bigSepM_empty.2; iempintro
  imod addrs_set_proto (Gg := G) ⊤ (fun a => net.rpc.reqProto W a) (fun a => net.rpc.respProto W a)
    addrs $$ Hreg Hs with Hp
  imodintro
  iexists W
  isplitr
  · ipureintro; rfl
  iapply craq_rpcAddrs W (fun _ => ⟨rfl, rfl⟩) addrs $$ HregW Hp

end alloc

section helpers
variable {GF : BundledGFunctors}

/-- A persistent proposition shared by every element of a big separating conjunction. -/
theorem bigSepL_pers_sep {A : Type _} (P : IProp GF) [Persistent P] (Φ Ψ : A → IProp GF)
    (h : ∀ a, P ∗ Φ a ⊢ Ψ a) : ∀ l : List A, P ∗ ([∗list] a ∈ l, Φ a) ⊢ [∗list] a ∈ l, Ψ a
  | [] => by
    iintro ⟨-, -⟩
    iapply BigSepL.bigSepL_nil.2
    iempintro
  | a :: l => by
    iintro ⟨#HP, H⟩
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨H0, Hr⟩
    iapply BigSepL.bigSepL_cons.2
    isplitl [H0]
    · iapply h; iframe HP H0
    · iapply bigSepL_pers_sep P Φ Ψ h l; iframe HP Hr

end helpers

/-- **craq, over every deployment** (see the statement's file). -/
theorem craq_robust : craq_robust.spec := by
  intro gctx lctx sem s0 d σ g hfresh hg hl
  have hnetG : (extGlobal netExt g.globalWorld).init := hg.1
  have hnetL : ∀ m ∈ craq_dist.machines d σ, (extLocal netExt m.2.world).init :=
    fun m hm => (hl m (by simpa using hm)).1
  by_cases hD : d.WF
  · letI dcfg : craq_dist.DeployCfg := ⟨d, hD⟩
    have hcd : craq_dist.DeployCfg.cfgD = d := rfl
    refine Net.robust_of_distProtoLisRBTT (GF := remoteGF) d.addrs [] (craq_dist.machines d σ) g
      rpcThreadBound remoteStepBound List.Pairwise.nil (fun _ _ _ h => by simp at h) ?_
      ⟨hD.nodup, hD.ok, hnetG, hnetL⟩ hfresh hg hl
    intro G π hrb
    iintro #Hreg Hs -
    rw [show d.addrs = (d.coordinator :: d.chain) ++ d.nodes.map craq_dist.NodeAddrs.conf ++
      d.serveAddrs ++ d.clients.map craq_dist.ClientAddrs.conf from rfl]
    icases BigSepL.bigSepL_append.1 $$ Hs with ⟨Hs, Hcc⟩
    icases BigSepL.bigSepL_append.1 $$ Hs with ⟨Hs, Hsv⟩
    icases BigSepL.bigSepL_append.1 $$ Hs with ⟨Hrpc, Hnc⟩
    imod craq_alloc.holds (G := G) d.chain hD.chain_nodup with
      ⟨%γ, #Hcraq, Hown, Htail, Hnext, Hnodes⟩
    imod craq_rpc_alloc (G := G) (craqSS γ d.coordinator d.chain) (d.coordinator :: d.chain)
      $$ Hreg Hrpc with ⟨%W, %HW, #Hra⟩
    imod mapCtx_alloc (Gg := G) (I := KIn) ⊤ d.serveAddrs 18 hD.serve_nodup with
      ⟨%ρ, %Hbud, #Hmap, Hunits⟩
    imod addrs_set_proto (Gg := G) ⊤ (fun a => reqP (Gg := G) (RBase.svc (kvR γ)) a)
      (fun _ => repP (Gg := G) (RBase.svc (kvR γ))) d.serveAddrs $$ Hreg Hsv with #Hpc
    imod addrs_set_proto (Gg := G) ⊤ (fun _ => confProto) (fun _ => confProto)
      (d.clients.map craq_dist.ClientAddrs.conf) $$ Hreg Hcc with #Hpf1
    imod addrs_set_proto (Gg := G) ⊤ (fun _ => confProto) (fun _ => confProto)
      (d.nodes.map craq_dist.NodeAddrs.conf) $$ Hreg Hnc with #Hpf2
    ihave #Hpf : [∗list] a ∈ d.cfgAddrs, addrProto (Gg := G) a confProto confProto $$ []
    · unfold craq_dist.Deployment.cfgAddrs
      iapply BigSepL.bigSepL_append.2
      iframe Hpf1 Hpf2
    have hv : ownState (G := G) γ KvM.init ⊢ (kvR (Gg := G) γ).sysState (kvR (Gg := G) γ).B.init := .rfl
    ihave Hown := hv $$ Hown
    imod pend_alloc (Gg := G) (kvR γ) ⊤ (kvS0 (GF := remoteGF)) rfl $$ Hown with ⟨%γp, #Hpend, Hlib⟩
    let cfg : Cfg remoteGF := ⟨γ, W, d.coordinator, d.chain⟩
    have hcfg : cfgOf cfg := ⟨rfl, rfl⟩
    have hempty : go!"" ∉ d.chain := fun h =>
      absurd (hD.ok _ (d.chain_sub _ h)) (by decide)
    have hshort : ∀ b ∈ d.chain, b.length < 256 := fun b hb => by
      have := Net.addrOk_length (hD.ok _ (d.chain_sub _ hb)); omega
    ihave #Hctx : craqCtx (G := G) cfg $$ []
    · unfold craqCtx
      iframe Hcraq
      isplitr
      · ipureintro
        exact ⟨HW, hD.chain_nodup, hD.coord_not_chain, hempty, hshort⟩
      · iexact Hra
    icases (BigSepL.bigSepL_sep_eqv).1 $$ Hnodes with ⟨Hr, Hnodes⟩
    ihave #Hra' : [∗list] a ∈ d.serveAddrs, remoteAddr (Gg := G) (kvR γ) a $$ [Hpc]
    · unfold remoteAddr svcAddr; iexact Hpc
    ihave Hns : [∗list] a ∈ d.chain, nodeShare (G := G) cfg a $$ [Hnodes]
    · iapply (bigSepL_pers_sep iprop(craqCtx (G := G) cfg ∗
          [∗list] x ∈ d.cfgAddrs, addrProto (Gg := G) x confProto confProto)
          (fun a => iprop(roleHalf (G := G) γ a ((false, go!"") : Role) ∗ nlogAuth (G := G) γ a [] ∗
            joinTicket (G := G) γ a))
          (fun a => nodeShare (G := G) cfg a)
          (fun a => by
            iintro ⟨⟨#Hc, #Hp⟩, ⟨Hq, Hn, Ht⟩⟩
            unfold nodeShare nodeRes
            iframe Hc Hp Hq Hn Ht) d.chain)
      iframe Hctx Hpf Hnodes
    imodintro
    iexists craqPs (G := G) (ρ := ρ) cfg γp
    isplitr
    · ipureintro
      intro i m hm hG hGG hctx hT
      obtain ⟨G', ⟨Lexts, Llctx, Lenv, Lheap, Lgs, Lthr, Lcr⟩⟩ := hG
      dsimp only at hGG hctx hT
      subst hGG hctx
      letI hG : HeapGS .hasLC remoteGF := ⟨G', ⟨Lexts, Llctx, Lenv, Lheap, Lgs, Lthr, Lcr⟩⟩
      letI : LogSpecs remoteGF := logSpecs_holds
      letI : Threads30 (GF := remoteGF) := ⟨by simpa using hT⟩
      have hrb' : receiptBound remoteGF ≤ 2 ^ 63 := hrb
      have hrb64 : receiptBound remoteGF ≤ 2 ^ 64 := by have : receiptBound remoteGF ≤ 2 ^ 63 := hrb; omega
      have htb : threadBound remoteGF ≤ 2 ^ 31 := by have : threadBound remoteGF ≤ 2 ^ 30 := hT; omega
      rcases craq_dist.machines_getElem? d σ i m hm with ⟨rfl, rfl⟩ | ⟨c, hc, rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩
      · simp only [craqPs, ↓reduceIte]
        iintro HP Hgs Htok
        iapply (wp_orchProg (ρ := ρ) EtcdGrove.craq.wp_Orch γ γp hrb') $$ HP Hgs Htok
      · unfold craqPs
        rw [if_neg (by omega), if_pos (by simp only [hcd, craq_dist.Deployment.nc] <;> omega)]
        iintro HP Hgs Htok
        iapply (wp_clientProg (ρ := ρ) EtcdGrove.craq.wp_Client cfg hcfg hrb64 c hc) $$ HP Hgs Htok
      · unfold craqPs
        rw [if_neg (by omega), if_neg (by simp only [hcd, craq_dist.Deployment.nc] <;> omega),
          if_pos (by simp only [hcd, craq_dist.Deployment.nc] <;> omega)]
        iintro HP Hgs Htok
        iapply (wp_coordProg EtcdGrove.craq.wp_Coordinator cfg hcfg hrb64 htb) $$ HP Hgs Htok
      · unfold craqPs
        rw [if_neg (by omega), if_neg (by simp only [hcd, craq_dist.Deployment.nc] <;> omega),
          if_neg (by simp only [hcd, craq_dist.Deployment.nc] <;> omega),
          show 2 + d.clients.length + k - 2 - craq_dist.DeployCfg.cfgD.nc = k by
            simp only [hcd, craq_dist.Deployment.nc] <;> omega]
        iintro HP Hgs Htok
        iapply (wp_nodeProg EtcdGrove.craq.wp_Node cfg hcfg hrb64 htb k hk) $$ HP Hgs Htok
    · iapply craqPs_split (G := G) (ρ := ρ) cfg γp σ
      isplitl [Hlib Hunits]
      · iunfold orchShare
        iframe Hlib Hunits
        iframe #
      isplitr [Htail Hnext Hr Hns]
      · iunfold clientShare
        iframe #
      isplitl [Htail Hnext Hr]
      · iunfold coordShare
        iframe Hctx
        unfold coordRes
        iframe Htail Hnext Hr
      · iexact Hns
  · refine Net.robust_of_distProtoLisRBTT (GF := remoteGF) [] [] (craq_dist.machines d σ) g
      rpcThreadBound remoteStepBound List.Pairwise.nil (by simp) ?_
      ⟨List.nodup_nil, by simp, hnetG, hnetL⟩ hfresh hg hl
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
      letI : Threads30 (GF := remoteGF) := ⟨by simpa using hT⟩
      rcases craq_dist.machines_getElem? d σ i m hm with ⟨rfl, rfl⟩ | ⟨c, hc, rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩
      · iintro - Hgs Htok
        iapply (wp_orchProg_bad EtcdGrove.craq.wp_Orch_bad d hD) $$ Hgs Htok
      · iintro - Hgs Htok
        iapply (wp_clientProg_bad EtcdGrove.craq.wp_Client_bad d hD c) $$ Hgs Htok
      · iintro - Hgs Htok
        iapply (wp_coordProg_bad EtcdGrove.craq.wp_Coordinator_bad d hD) $$ Hgs Htok
      · iintro - Hgs Htok
        iapply (wp_nodeProg_bad EtcdGrove.craq.wp_Node_bad d hD k) $$ Hgs Htok
    · iapply (BigSepL.bigSepL_intro (P := (iprop(emp) : IProp remoteGF))
        (fun _ _ _ => BI.true_intro))
      iempintro

#print axioms craq_robust

end github_com.despreston.go_craq.examples.craqnet
end Perennial
