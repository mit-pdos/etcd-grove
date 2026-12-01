/- Lean-first (no Rocq counterpart).

paxos's deployment start: from the protocol library's registry and the deployment's addresses unset
(what `robust_of_distProtoRB`'s start gets, at `d.addrs`), the protocol's ghost state (`paxos_alloc`:
the invariant, the register's client half, each acceptor's initial state, each client's tokens),
remote's slot map and the serve addresses' call budgets, 3 each (`mapCtx_alloc`), the addresses'
protocols (the paxos node addresses' the transport's over `msgOK Γ`, the serve addresses' remote's
`reqP`/`repP` of the far side's store `woR Γ`), remote's pending library over the register
(`pend_alloc`), and each machine's share: the orchestrator's (`orchShare`), client `c`'s
(`clientShare`), acceptor `i`'s (`accShare`), a learner's (`lrnShare`): the entry points' specs'
preconditions but the package's fact and the deployment's value.
-/
module

public import Paxos.Proof.github_com.xiang90.paxos.examples.paxosnet.Specs

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace github_com.xiang90.paxos.examples.paxosnet

open EtcdGrove github_com.mit_pdos.etcd_grove.examples.lib.remote github_com.xiang90.paxos PxCfg

attribute [local instance] GooseGlobalGS.gooseInvGS

section start
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext]
variable [PxCfg]
variable {GF : BundledGFunctors} [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS]

/-- The orchestrator's share. -/
def orchShare [ρ : RemoteGS] (Γ : Names) (γp : PendNames) : IProp GF :=
  iprop(([∗list] a ∈ cfgD.serveAddrs, remoteAddr (Gg := G) (woR Γ) a) ∗
    mapCtx (Gg := G) (I := BStr) ∗ pendCtx (Gg := G) (woR Γ) (woS0 (GF := GF)) γp ∗
    pendLib (Gg := G) (woS0 (GF := GF)) γp (woS0 (GF := GF)).M.init ∗
    [∗list] a ∈ cfgD.serveAddrs, budUnits (Gg := G) a 3)

/-- Client `c`'s share. -/
def clientShare [ρ : RemoteGS] (Γ : Names) (c : Nat) : IProp GF :=
  iprop(isPaxos Γ ∗ allProtos Γ pxAddrs ∗ clientTok Γ (W64 c) ∗
    remoteAddr (Gg := G) (woR Γ) (serveAddr c) ∗ mapCtx (Gg := G) (I := BStr))

/-- Acceptor `i`'s share (paxos acceptor `i + 1`'s initial state). -/
def accShare (Γ : Names) (i : Nat) : IProp GF :=
  iprop(isPaxos Γ ∗ allProtos Γ pxAddrs ∗ stOwn Γ (W64 ((i + 1 : Nat) : Int)) AccState.init)

/-- A learner's share (persistent). -/
def lrnShare (Γ : Names) : IProp GF := iprop(isPaxos Γ ∗ allProtos Γ pxAddrs)

instance lrnShare_persistent (Γ : Names) : Persistent (lrnShare (G := G) Γ) := by
  unfold lrnShare; infer_instance

/-- **The start**: the ghost state, the addresses' protocols, remote's slot map and pending
library, and every machine's share. -/
theorem paxos_start :
    ⊢ regCtx (Gg := G) -∗ ([∗list] a ∈ cfgD.addrs, addrUnset (Gg := G) a) ={⊤}=∗
      ∃ (ρ : RemoteGS) (Γ : Names) (γp : PendNames), orchShare Γ γp ∗
        ([∗list] c ∈ List.range cfgD.nc, clientShare Γ c) ∗
        ([∗list] i ∈ List.range cfgD.na, accShare Γ i) ∗
        ([∗list] _j ∈ List.range cfgD.nl, lrnShare Γ) := by
  iintro #Hreg Hs
  have hnd := addrs_nodup
  unfold paxos_dist.Deployment.addrs at hnd
  have hsnd : cfgD.serveAddrs.Nodup := (List.nodup_append.1 hnd).2.1
  unfold paxos_dist.Deployment.addrs
  icases BigSepL.bigSepL_append.1 $$ Hs with ⟨Hsp, Hsc⟩
  imod mapCtx_alloc (Gg := G) (I := BStr) ⊤ cfgD.serveAddrs 3 hsnd with ⟨%ρ, -, #Hmap, Hbud⟩
  imod paxos_alloc (GF := GF) ⊤ with ⟨%Γ, #Hpx, Hown, Hsts, Htoks⟩
  imod addrs_set_proto (Gg := G) ⊤ (fun _ => wireProto (msgOK Γ)) (fun _ => noProto) _
    $$ Hreg Hsp with #Hpp
  imod addrs_set_proto (Gg := G) ⊤ (fun a => reqP (Gg := G) (RBase.svc (woR Γ)) a)
    (fun _ => repP (Gg := G) (RBase.svc (woR Γ))) _ $$ Hreg Hsc with #Hpc
  have hv : own_state (G := G) Γ none ⊢ (woR (Gg := G) Γ).sysState (woR (Gg := G) Γ).B.init := .rfl
  ihave Hown := hv $$ Hown
  imod pend_alloc (Gg := G) (woR Γ) ⊤ (woS0 (GF := GF)) rfl $$ Hown with ⟨%γp, #Hpend, Hlib⟩
  ihave #Hprotos : allProtos (G := G) Γ pxAddrs $$ [Hpp]
  · unfold allProtos; iexact Hpp
  ihave #Hra : [∗list] a ∈ cfgD.serveAddrs, remoteAddr (Gg := G) (woR Γ) a $$ [Hpc]
  · unfold remoteAddr svcAddr; iexact Hpc
  imodintro
  iexists ρ, Γ, γp
  isplitl [Hlib Hbud]
  · unfold orchShare
    iframe #
    iframe
  isplitl [Htoks]
  · unfold cliIds idRange
    ieval (simp only [BigSepL.bigSepL_map]) at Htoks
    iapply (BigSepL.bigSepL_impl (Φ := fun _ c => iprop(rtok (G := G) Γ (W64 ((0 + c : Nat) : Int)) ∗
      ptok Γ (W64 1001 + W64 ((0 + c : Nat) : Int)) ∗ dtok Γ (W64 ((0 + c : Nat) : Int))))) $$ Htoks
    imodintro
    iintro %k %c %hk Ht
    have hc : c < cfgD.nc := by
      have := List.mem_of_getElem? hk
      simp only [List.mem_range] at this
      exact this
    rw [show 0 + c = c by omega]
    unfold clientShare clientTok
    iframe #
    iframe Ht
    iapply BigSepL.bigSepL_lookup (i := c) (by
      simp only [serveAddr, paxos_dist.Deployment.serveAddrs, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_getElem (by simpa using hc)]
      simp) $$ Hra
  isplitl [Hsts]
  · unfold accIds idRange
    ieval (simp only [BigSepL.bigSepL_map]) at Hsts
    iapply (BigSepL.bigSepL_impl (Φ := fun _ i =>
      stOwn (G := G) Γ (W64 ((1 + i : Nat) : Int)) AccState.init)) $$ Hsts
    imodintro
    iintro %k %i %hk Hst
    rw [show 1 + i = i + 1 by omega]
    unfold accShare
    iframe #
    iframe Hst
  · iapply BI.BigSepL.bigSepL_forall_elim
    iintro %k %x %hk
    unfold lrnShare
    iframe #

end start

end github_com.xiang90.paxos.examples.paxosnet
end Perennial
