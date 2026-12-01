/- Lean-first (no Rocq counterpart).

vr's deployment start: from the protocol library's registry and the deployment's addresses unset (what
`robust_of_distProtoRB`'s start gets, at `d.addrs`), the ghost layer (`ghost_alloc` at `d`'s numbers of
servers and clients), the addresses' protocols (go-vsr's `VsrWire.protoOf γ` both ways at the go-vsr
addresses, the configuration addresses' `confProto γ`/`ackProto`, the clients' serve addresses'
remote's `reqP`/`repP` of the far side's store `kvR γ.gn`), remote's slot map and the serve addresses'
call budgets, 24 each (`mapCtx_alloc`), its pending library (`pend_alloc` over the abstract state
`absOwn γ`), and each machine's share: the orchestrator's (`orchShare`), client `c`'s (`clientShare`,
with its request counter `nextReq γ (c + 1) 1`), server `i`'s (`srvShare`, `ServerProofDefs.lean`).
-/
module

public import Vr.Proof.github_com.tangledbytes.go_vsr.examples.vsrnet.ServerProofDefs
public import Vr.Proof.github_com.tangledbytes.go_vsr.examples.vsrnet.ClientProofDefs
public import Vr.Proof.github_com.tangledbytes.go_vsr.examples.vsrnet.OrchProofDefs

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open VsrModel VsrGhost

namespace github_com.tangledbytes.go_vsr.examples.vsrnet

open EtcdGrove github_com.mit_pdos.etcd_grove.examples.lib.remote

attribute [local instance] GooseGlobalGS.gooseInvGS

section start
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext]
variable [vsrCfg : VsrWire.Cfg]
variable {GF : BundledGFunctors} [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS]

/-- The orchestrator's share: `Orch.spec`'s precondition but its package's fact and the
deployment's value. -/
def orchShare [ρ : RemoteGS] (γ : Names) (γp : PendNames) : IProp GF :=
  iprop(sysInv γ ∗ sizeTok γ ∗ confProtos γ ∗
    ([∗list] a ∈ VsrWire.Cfg.cfgD.serveAddrs, remoteAddr (Gg := G) (kvR γ.gn) a) ∗
    mapCtx (Gg := G) (I := KIn) ∗ pendCtx (Gg := G) (kvR γ.gn) (kvS0 (GF := GF)) γp ∗
    pendLib (Gg := G) (kvS0 (GF := GF)) γp (kvS0 (GF := GF)).M.init ∗
    [∗list] a ∈ VsrWire.Cfg.cfgD.serveAddrs, budUnits (Gg := G) a 24)

/-- Client `c`'s share: `Client.spec`'s precondition but its package's fact, the deployment's value
and the machine's boot resource. -/
def clientShare [ρ : RemoteGS] (γ : Names) (c : Nat) : IProp GF :=
  iprop(confProtos γ ∗ VsrWire.protos γ ∗ sysInv γ ∗ regInv γ ∗ nextReq γ (c + 1) 1 ∗
    remoteAddr (Gg := G) (kvR γ.gn) (VsrWire.Cfg.cfgD.serveAddrs.getD c []) ∗
    ⌜ρ.bud (VsrWire.Cfg.cfgD.serveAddrs.getD c []) = some 24⌝)

/-- **The start**: the ghost layer, the addresses' protocols, remote's slot map and pending
library, and every machine's share. -/
theorem vr_start :
    ⊢ regCtx (Gg := G) -∗ ([∗list] a ∈ VsrWire.Cfg.cfgD.addrs, addrUnset (Gg := G) a) ={⊤}=∗
      ∃ (ρ : RemoteGS) (γ : Names) (γp : PendNames), orchShare γ γp ∗
        ([∗list] c ∈ List.range VsrWire.Cfg.cfgD.nc, clientShare γ c) ∗
        ([∗list] s ∈ List.range VsrWire.Cfg.cfgD.ns, srvShare γ s) := by
  iintro #Hreg Hs
  have hwf := VsrWire.Cfg.cfgWF
  unfold vr_dist.Deployment.addrs
  icases BigSepL.bigSepL_append.1 $$ Hs with ⟨Hs, Hcv⟩
  icases BigSepL.bigSepL_append.1 $$ Hs with ⟨Hs, Hcc⟩
  icases BigSepL.bigSepL_append.1 $$ Hs with ⟨Hs, Hsv⟩
  icases BigSepL.bigSepL_append.1 $$ Hs with ⟨Hm, Hsc⟩
  imod mapCtx_alloc (Gg := G) (I := KIn) ⊤ VsrWire.Cfg.cfgD.serveAddrs 24 hwf.serve_nodup
    with ⟨%ρ, %Hρ, #Hmap, Hunits⟩
  imod ghost_alloc (GF := GF) VsrWire.Cfg.cfgD.ns VsrWire.Cfg.cfgD.nc
    with ⟨%γ, #Hsys, #HregI, Habs, Hsize, Hreps, Hnexts⟩
  imod addrs_set_proto (Gg := G) ⊤ (fun _ => VsrWire.protoOf γ) (fun _ => VsrWire.protoOf γ)
    _ $$ Hreg Hm with #Hpm
  imod addrs_set_proto (Gg := G) ⊤ (fun _ => VsrWire.protoOf γ) (fun _ => VsrWire.protoOf γ)
    _ $$ Hreg Hcv with #Hpcv
  imod addrs_set_proto (Gg := G) ⊤ (fun _ => confProto γ) (fun _ => ackProto)
    _ $$ Hreg Hsc with #Hpsc
  imod addrs_set_proto (Gg := G) ⊤ (fun _ => confProto γ) (fun _ => ackProto)
    _ $$ Hreg Hcc with #Hpcc
  imod addrs_set_proto (Gg := G) ⊤ (fun a => reqP (Gg := G) (RBase.svc (kvR γ.gn)) a)
    (fun _ => repP (Gg := G) (RBase.svc (kvR γ.gn))) _ $$ Hreg Hsv with #Hpc
  have hv : absOwn (G := G) γ (fun _ => none) ⊢
      (kvR (Gg := G) γ.gn).sysState (kvR (Gg := G) γ.gn).B.init := .rfl
  ihave Habs := hv $$ Habs
  imod pend_alloc (Gg := G) (kvR γ.gn) ⊤ (kvS0 (GF := GF)) rfl $$ Habs with ⟨%γp, #Hpend, Hlib⟩
  ihave #Hvp : VsrWire.protos (G := G) γ $$ [Hpm Hpcv]
  · unfold VsrWire.protos VsrWire.addrs vr_dist.Deployment.vsrAddrs
    iapply BigSepL.bigSepL_append.2
    iframe #
  ihave #Hcp : confProtos (G := G) γ $$ [Hpsc Hpcc]
  · unfold confProtos vr_dist.Deployment.cfgAddrs
    iapply BigSepL.bigSepL_append.2
    iframe #
  ihave #Hra : [∗list] a ∈ VsrWire.Cfg.cfgD.serveAddrs, remoteAddr (Gg := G) (kvR γ.gn) a $$ [Hpc]
  · unfold remoteAddr svcAddr; iexact Hpc
  imodintro
  iexists ρ, γ, γp
  isplitl [Hsize Hlib Hunits]
  · unfold orchShare
    iframe #
    iframe
  isplitl [Hnexts]
  · iapply (BigSepL.bigSepL_impl (Φ := fun _ c => nextReq (G := G) γ (c + 1) 1)) $$ Hnexts
    imodintro
    iintro %k %c %hk Hn
    have hc : c < VsrWire.Cfg.cfgD.nc := by
      have := List.mem_of_getElem? hk
      simpa using this
    unfold clientShare
    iframe #
    iframe Hn
    isplitl []
    · iapply BigSepL.bigSepL_lookup (vr_dist.Deployment.serveAddrs_getD c hc) $$ Hra
    ipureintro
    rw [Hρ, if_pos (List.mem_of_getElem? (vr_dist.Deployment.serveAddrs_getD c hc))]
  · -- the replicas' states, each at its server's replica ID (`VsrWire.rid_perm`)
    ihave Hreps := (BigSepL.bigSepL_perm (Φ := fun r => repOwn (G := G) γ r VsrModel.initRep)
      VsrWire.rid_perm).2 $$ Hreps
    ieval (simp only [BigSepL.bigSepL_map]) at Hreps
    iapply (BigSepL.bigSepL_impl (Φ := fun _ s => repOwn (G := G) γ (VsrWire.rid s) VsrModel.initRep)) $$ Hreps
    imodintro
    iintro %k %s %hk Hr
    unfold srvShare
    iframe #
    iframe Hr

end start

end github_com.tangledbytes.go_vsr.examples.vsrnet
end Perennial
