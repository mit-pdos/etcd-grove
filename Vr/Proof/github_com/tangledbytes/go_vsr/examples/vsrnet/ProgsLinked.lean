/- Lean-first (no Rocq counterpart).

# vr's machines' programs, from their shares

Every machine runs `vsrnet.initialize' #() ;; f(deploymentLit d, …)` (the statement file: `orchProg`,
`clientProg`, `serverProg`): `vsrnet`'s first initialization (`BootLinked.lean`, `boot_vsrnet`, at
`vsrnet`'s own package table `getIsPkgInit`, which returns encoding/json's fresh registry), the
deployment's literal (`wp_deploymentLit`: a Go value holding `d`), then the entry point.

* On a well-formed deployment (`d = VsrWire.Cfg.cfgD`), from the machine's share of the start
  (`Start.lean`): `wp_orchProg`, `wp_clientProg`, `wp_serverProg`, by the entry points' specs.
* On a malformed one (`¬ d.WF`), from nothing: `wp_orchProg_bad`, `wp_clientProg_bad`,
  `wp_serverProg_bad`: each entry point calls `WellFormed` first (its spec: `false`) and returns.

A linking module (it uses `boot_vsrnet`). The machine indexes (`machines_getElem?`) and the shares'
list (`vrPs`, `vrPs_split`) are here too.
-/
module

public import Vr.Proof.github_com.tangledbytes.go_vsr.examples.vsrnet.BootLinked
public import Vr.Proof.github_com.tangledbytes.go_vsr.examples.vsrnet.PkgTable
public import Vr.Proof.github_com.tangledbytes.go_vsr.examples.vsrnet.Start
public import Vr.Proof.github_com.tangledbytes.go_vsr.examples.vsrnet.DeploymentLit

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open VsrModel VsrGhost

namespace vr_dist

section machines
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

open github_com.tangledbytes.go_vsr.examples in
/-- The orchestrator's program (`machines`' first). -/
abbrev orchProg (d : Deployment) : Expr :=
  vsrnet.initialize' #() ;; (@! vsrnet.Orch) (deploymentLit d)

open github_com.tangledbytes.go_vsr.examples in
/-- Client `c`'s program (`machines`'). -/
abbrev clientProg (d : Deployment) (c : Nat) : Expr :=
  vsrnet.initialize' #() ;; (@! vsrnet.Client) (deploymentLit d) #(W64 c)

open github_com.tangledbytes.go_vsr.examples in
/-- Server `i`'s program (`machines`'). -/
abbrev serverProg (d : Deployment) (i : Nat) : Expr :=
  vsrnet.initialize' #() ;; (@! vsrnet.Server) (deploymentLit d) #(W64 i)

/-- `machines` in terms of the three programs (the definitions agree by `rfl`). -/
theorem machines_eq (d : Deployment) (σ : Nat → state) :
    machines d σ = (orchProg d, σ 0) ::
      ((List.range d.clients.length).map (fun c => (clientProg d c, σ (1 + c))) ++
       (List.range d.servers.length).map (fun i => (serverProg d i, σ (1 + d.clients.length + i)))) :=
  rfl

theorem getElem?_map_range {α : Type _} (n i : Nat) (f : Nat → α) (a : α)
    (h : ((List.range n).map f)[i]? = some a) : i < n ∧ a = f i := by
  rw [List.getElem?_map] at h
  by_cases hi : i < n
  · rw [List.getElem?_range hi] at h
    exact ⟨hi, (Option.some.inj h).symm⟩
  · rw [List.getElem?_eq_none (by simpa using hi)] at h
    cases h

/-- **Machine `i`**: the orchestrator, a client's or a server's. -/
theorem machines_getElem? (d : Deployment) (σ : Nat → state) (i : Nat) (m : Expr × state)
    (h : (machines d σ)[i]? = some m) :
    (i = 0 ∧ m = (orchProg d, σ 0)) ∨
    (∃ c, c < d.clients.length ∧ i = 1 + c ∧ m = (clientProg d c, σ (1 + c))) ∨
    (∃ k, k < d.servers.length ∧ i = 1 + d.clients.length + k ∧
      m = (serverProg d k, σ (1 + d.clients.length + k))) := by
  rw [machines_eq] at h
  cases i with
  | zero =>
    left
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    exact ⟨rfl, h.symm⟩
  | succ i =>
    right
    simp only [List.getElem?_cons_succ] at h
    rw [List.getElem?_append] at h
    split at h
    · rename_i hi
      obtain ⟨hc, rfl⟩ := getElem?_map_range _ _ _ _ h
      exact .inl ⟨i, hc, by omega, rfl⟩
    · rename_i hi
      simp only [List.length_map, List.length_range] at hi h
      obtain ⟨hk, rfl⟩ := getElem?_map_range _ _ _ _ h
      refine .inr ⟨i - d.clients.length, hk, by omega, ?_⟩
      congr 2 <;> omega

end machines

end vr_dist

namespace github_com.tangledbytes.go_vsr.examples.vsrnet

open EtcdGrove github_com.mit_pdos.etcd_grove.examples.lib.remote

attribute [local instance] GooseGlobalGS.gooseInvGS

section shares
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext]
variable [vsrCfg : VsrWire.Cfg]
variable {GF : BundledGFunctors} [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS]

/-- Machine `i`'s share (`vr_dist.machines`' order: the orchestrator, the clients, the servers). -/
def vrPs [ρ : RemoteGS] (γ : Names) (γp : PendNames) (nc : Nat) : Nat → IProp GF := fun i =>
  if i = 0 then orchShare γ γp else if i ≤ nc then clientShare γ (i - 1) else srvShare γ (i - 1 - nc)

theorem bigSepL_range_map {A : Type _} (n : Nat) (f : Nat → A) (Φ : Nat → IProp GF)
    (Ψ : Nat → A → IProp GF) (h : ∀ k, k < n → Φ k ⊢ Ψ k (f k)) :
    ([∗list] k ∈ List.range n, Φ k) ⊢ [∗list] k ↦ x ∈ (List.range n).map f, Ψ k x := by
  rw [BigSepL.bigSepL_map]
  refine BigSepL.bigSepL_mono (fun {k x} hk => ?_)
  have hk' : k < n ∧ x = k := by
    rcases Nat.lt_or_ge k n with hl | hl
    · rw [List.getElem?_range hl] at hk; exact ⟨hl, (Option.some.inj hk).symm⟩
    · rw [List.getElem?_eq_none (by simpa using hl)] at hk; cases hk
  obtain ⟨hl, rfl⟩ := hk'
  exact h x hl

/-- **The shares' list, by machine.** -/
theorem vrPs_split [ρ : RemoteGS] [GoSemanticsFunctions] (γ : Names) (γp : PendNames)
    (σ : Nat → state) :
    orchShare (G := G) γ γp ∗ ([∗list] c ∈ List.range VsrWire.Cfg.cfgD.clients.length, clientShare (G := G) γ c) ∗
      ([∗list] s ∈ List.range VsrWire.Cfg.cfgD.servers.length, srvShare (G := G) γ s) ⊢
      [∗list] i ↦ _m ∈ vr_dist.machines VsrWire.Cfg.cfgD σ, vrPs (G := G) γ γp VsrWire.Cfg.cfgD.clients.length i := by
  iintro ⟨Ho, Hcs, Hss⟩
  rw [vr_dist.machines_eq]
  iapply BigSepL.bigSepL_cons.2
  isplitl [Ho]
  · simp only [vrPs, ↓reduceIte]; iexact Ho
  iapply BigSepL.bigSepL_append.2
  isplitl [Hcs]
  · iapply (bigSepL_range_map VsrWire.Cfg.cfgD.clients.length _ (fun c => clientShare γ c)
      (fun k _ => vrPs γ γp VsrWire.Cfg.cfgD.clients.length (k + 1)) (fun k hk => by
        show clientShare γ k ⊢ vrPs γ γp VsrWire.Cfg.cfgD.clients.length (k + 1)
        unfold vrPs
        rw [if_neg (by omega), if_pos (by omega), show k + 1 - 1 = k by omega])) $$ Hcs
  · rw [List.length_map, List.length_range]
    iapply (bigSepL_range_map VsrWire.Cfg.cfgD.servers.length _ (fun k => srvShare γ k)
      (fun k _ => vrPs γ γp VsrWire.Cfg.cfgD.clients.length (k + VsrWire.Cfg.cfgD.clients.length + 1))
      (fun k hk => by
        show srvShare γ k ⊢ vrPs γ γp VsrWire.Cfg.cfgD.clients.length (k + VsrWire.Cfg.cfgD.clients.length + 1)
        unfold vrPs
        rw [if_neg (by omega), if_neg (by omega),
          show k + VsrWire.Cfg.cfgD.clients.length + 1 - 1 - VsrWire.Cfg.cfgD.clients.length = k by omega]))
      $$ Hss

end shares

section progs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem' : github_com.tangledbytes.go_vsr.examples.vsrnet.Assumptions]

theorem bootG_own : BootG (getIsPkgInit (GF := GF)) := by
  constructor <;> rfl

-- Finish a program after the deployment's check returned `false`.
set_option hygiene false in
local macro "bad_finish" : tactic => `(tactic|
  repeat' (first
    | (ipureintro; rfl)
    | (iapply HΦ; itrivial)
    | wp_auto))

section good
variable [vsrCfg : VsrWire.Cfg] [π : NetProtoGS] [encoding.json.DecoderRep GF]

/-- **The orchestrator's machine** (see the file header). -/
theorem wp_orchProg [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [ρ : RemoteGS] (wp_Orch : Orch.spec (GF := GF) (hG := hG)) (γ : Names)
    (γp : PendNames) (hrb : receiptBound GF ≤ 2 ^ 63) :
    ⊢ orchShare (G := hG.goose_globalGS) γ γp -∗ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗
      WP (vr_dist.orchProg VsrWire.Cfg.cfgD) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hsh Hgs
  unfold vr_dist.orchProg
  ihave Hown := ownInitializing_of_empty (gOff bootS1 (getIsPkgInit (GF := GF))) $$ Hgs
  wp_apply (boot_vsrnet bootG_own) $$ Hown as ⟨-, #Hkp, -⟩
  wp_pures
  wp_bind (vr_dist.deploymentLit VsrWire.Cfg.cfgD)
  iapply vr_dist.wp_deploymentLit
  iintro %v #Hrepr
  iunfold orchShare at Hsh
  icases Hsh with ⟨#Hsys, Hsize, #Hcp, #Hra, #Hmap, #Hpend, Hlib, Hbud⟩
  wp_apply wp_Orch γ γp v hrb $$ [Hsize Hlib Hbud]
  · iframe #
    iframe
  ipureintro; rfl

/-- **Client `c`'s machine** (see the file header). -/
theorem wp_clientProg [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [ρ : RemoteGS] (wp_Client : Client.spec (GF := GF) (hG := hG)) (γ : Names)
    (c : Nat) (hc : c < VsrWire.Cfg.cfgD.nc) :
    ⊢ clientShare (G := hG.goose_globalGS) γ c -∗ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗
      WP (vr_dist.clientProg VsrWire.Cfg.cfgD c) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hsh Hgs
  unfold vr_dist.clientProg
  ihave Hown := ownInitializing_of_empty (gOff bootS1 (getIsPkgInit (GF := GF))) $$ Hgs
  wp_apply (boot_vsrnet bootG_own) $$ Hown as ⟨-, #Hkp, Hfr⟩
  wp_pures
  wp_bind (vr_dist.deploymentLit VsrWire.Cfg.cfgD)
  iapply vr_dist.wp_deploymentLit
  iintro %v #Hrepr
  iunfold clientShare at Hsh
  icases Hsh with ⟨#Hc, #Hv, #Hs, #Hr, Hn, #Ha, #Hb⟩
  ihave #HnP : pkg.network.netProtos (GF := GF) γ $$ [Hv]
  · unfold pkg.network.netProtos; iexact Hv
  wp_apply wp_Client γ c v hc $$ [Hn Hfr] as %hF
  · iframe #
    iframe
  exact hF.elim

/-- **Server `i`'s machine** (see the file header). -/
theorem wp_serverProg [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (wp_Server : Server.spec (GF := GF) (hG := hG)) (γ : Names) (i : Nat)
    (hi : i < VsrWire.Cfg.cfgD.ns) :
    ⊢ srvShare (G := hG.goose_globalGS) γ i -∗ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗
      WP (vr_dist.serverProg VsrWire.Cfg.cfgD i) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hsh Hgs
  unfold vr_dist.serverProg
  ihave Hown := ownInitializing_of_empty (gOff bootS1 (getIsPkgInit (GF := GF))) $$ Hgs
  wp_apply (boot_vsrnet bootG_own) $$ Hown as ⟨-, #Hkp, Hfr⟩
  wp_pures
  wp_bind (vr_dist.deploymentLit VsrWire.Cfg.cfgD)
  iapply vr_dist.wp_deploymentLit
  iintro %v #Hrepr
  wp_apply wp_Server γ i v hi $$ [Hsh Hfr] as %hF
  · iframe #
    iframe
  exact hF.elim

end good

/-- **The orchestrator's machine on a malformed deployment** (see the file header). -/
theorem wp_orchProg_bad [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (wp_WellFormed : WellFormed.spec (GF := GF) (hG := hG))
    (d : vr_dist.Deployment) (hd : ¬ d.WF) :
    ⊢ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗
      WP (vr_dist.orchProg d) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hgs
  unfold vr_dist.orchProg
  ihave Hown := ownInitializing_of_empty (gOff bootS1 (getIsPkgInit (GF := GF))) $$ Hgs
  wp_apply (boot_vsrnet bootG_own) $$ Hown as ⟨-, #Hkp, -⟩
  wp_pures
  wp_bind (vr_dist.deploymentLit d)
  iapply vr_dist.wp_deploymentLit
  iintro %v #Hrepr
  wp_func_call
  wp_call
  try wp_auto
  wp_apply wp_WellFormed v d $$ [Hrepr]
  · iframe #
  rw [decide_eq_false hd]
  bad_finish

/-- **Client `c`'s machine on a malformed deployment** (see the file header). -/
theorem wp_clientProg_bad [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (wp_WellFormed : WellFormed.spec (GF := GF) (hG := hG))
    (d : vr_dist.Deployment) (hd : ¬ d.WF) (c : Nat) :
    ⊢ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗
      WP (vr_dist.clientProg d c) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hgs
  unfold vr_dist.clientProg
  ihave Hown := ownInitializing_of_empty (gOff bootS1 (getIsPkgInit (GF := GF))) $$ Hgs
  wp_apply (boot_vsrnet bootG_own) $$ Hown as ⟨-, #Hkp, -⟩
  wp_pures
  wp_bind (vr_dist.deploymentLit d)
  iapply vr_dist.wp_deploymentLit
  iintro %v #Hrepr
  wp_func_call
  wp_call
  try wp_auto
  wp_apply wp_WellFormed v d $$ [Hrepr]
  · iframe #
  rw [decide_eq_false hd]
  bad_finish

/-- **Server `i`'s machine on a malformed deployment** (see the file header). -/
theorem wp_serverProg_bad [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (wp_WellFormed : WellFormed.spec (GF := GF) (hG := hG))
    (d : vr_dist.Deployment) (hd : ¬ d.WF) (i : Nat) :
    ⊢ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗
      WP (vr_dist.serverProg d i) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hgs
  unfold vr_dist.serverProg
  ihave Hown := ownInitializing_of_empty (gOff bootS1 (getIsPkgInit (GF := GF))) $$ Hgs
  wp_apply (boot_vsrnet bootG_own) $$ Hown as ⟨-, #Hkp, -⟩
  wp_pures
  wp_bind (vr_dist.deploymentLit d)
  iapply vr_dist.wp_deploymentLit
  iintro %v #Hrepr
  wp_func_call
  wp_call
  try wp_auto
  wp_apply wp_WellFormed v d $$ [Hrepr]
  · iframe #
  rw [decide_eq_false hd]
  bad_finish

end progs

end github_com.tangledbytes.go_vsr.examples.vsrnet
end Perennial
