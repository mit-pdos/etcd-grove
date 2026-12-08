/- Lean-first (no Rocq counterpart).

# rabia's machines' programs, from their shares

Every machine runs `rabianet.initialize' #() ;; f(deploymentLit d, …)` (the statement file:
`orchProg`, `clientProg`, `serverProg`): `rabianet`'s first initialization (`BootLinked.lean`,
`wp_boot`, at `rabianet`'s own package table `getIsPkgInit`, which returns the machine's package
state after it), the deployment's literal (`wp_deploymentLit`: a Go value holding `d`), then the
entry point.

* On a well-formed deployment (`d = RbCfg.cfgD`), from the machine's share of the start
  (`orchShare`, `clientShare`, `serverShare`): `wp_orchProg`, `wp_clientProg`, `wp_serverProg`, by
  the entry points' specs (`Rabia/Spec/rabia/examples/rabianet/{Orch,Client,Server}.lean`, taken as
  hypotheses: the top level passes their linked forms, `Link.lean`).
* On a malformed one (`¬ d.WF`), from nothing: `wp_orchProg_bad`, `wp_clientProg_bad`,
  `wp_serverProg_bad`, by the entry points' `specBad`s (each calls `WellFormed` first and returns).

The boot takes the statement's condition on the `fips140` GODEBUG setting (`hfips`, the first explicit
argument of every theorem here: go-redis's initializer's axiom takes it; notes/rabia-plain-plan.md §7
Q1) and gogo `proto`'s `Hyps` (an instance argument).

A linking module (it uses `wp_boot`). The machine indexes (`machines_getElem?`) and the shares'
list (`rbPs`, `rbPs_split`) are here too: vr's `ProgsLinked.lean` (notes/vr-plain-plan.md),
swiftpaxos's for the clients' persistent part (notes/rabia-plain-plan.md §8, "B3c").
-/
module

public import Rabia.Proof.rabia.examples.rabianet.BootLinked
public import Rabia.Proof.rabia.examples.rabianet.PkgTable
public import Rabia.Proof.rabia.examples.rabianet.DeploymentLit
public import Rabia.Proof.rabia.Core.Start
public import Rabia.Spec.rabia.examples.rabianet.TopLevelRobustness
public import Rabia.Spec.rabia.examples.rabianet.Orch
public import Rabia.Spec.rabia.examples.rabianet.Client
public import Rabia.Spec.rabia.examples.rabianet.Server

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace rabia_dist

section machines
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

/-- The orchestrator's program (`machines`' first). -/
abbrev orchProg (d : Deployment) : Expr :=
  rabia.examples.rabianet.initialize' #() ;; (@! rabia.examples.rabianet.Orch) (deploymentLit d)

/-- Client `c`'s program (`machines`'). -/
abbrev clientProg (d : Deployment) (c : Nat) : Expr :=
  rabia.examples.rabianet.initialize' #() ;;
    (@! rabia.examples.rabianet.Client) (deploymentLit d) #(W64 c)

/-- Server `i`'s program (`machines`'). -/
abbrev serverProg (d : Deployment) (i : Nat) : Expr :=
  rabia.examples.rabianet.initialize' #() ;;
    (@! rabia.examples.rabianet.Server) (deploymentLit d) #(W64 i)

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
      congr 2

end machines

end rabia_dist

namespace rabia.examples.rabianet

open EtcdGrove github_com.mit_pdos.etcd_grove.examples.lib.remote Perennial.rabia

attribute [local instance] GooseGlobalGS.gooseInvGS

/-! ## The machines' shares -/

section shares
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS]
variable [RbCfg] [ρ : RemoteGS]

/-- The orchestrator's share: `Orch.spec`'s precondition but its package's fact and the
deployment's value. -/
def orchShare (γ : Names) (γp : PendNames) : IProp GF :=
  iprop(orchCore (G := G) γ ∗
    ([∗list] a ∈ RbCfg.cfgD.serveAddrs, remoteAddr (Gg := G) (kvR γ) a) ∗
    mapCtx (Gg := G) (I := KIn) ∗
    pendCtx (Gg := G) (kvR γ) (kvS0 (GF := GF)) γp ∗
    pendLib (Gg := G) (kvS0 (GF := GF)) γp (kvS0 (GF := GF)).M.init ∗
    [∗list] a ∈ RbCfg.cfgD.serveAddrs, budUnits (Gg := G) a 24)

/-- What every client machine shares (persistent): remote's protocols of the serve addresses and
remote's map of operations. -/
def clientPers (γ : Names) : IProp GF :=
  iprop(([∗list] a ∈ RbCfg.cfgD.serveAddrs, remoteAddr (Gg := G) (kvR γ) a) ∗
    mapCtx (Gg := G) (I := KIn))

instance clientPers_persistent (γ : Names) : Persistent (clientPers (G := G) γ) := by
  unfold clientPers; infer_instance

/-- Client machine `c`'s share: its part of the start (`cliCore`) and `clientPers`. -/
def clientShare (γ : Names) (c : Nat) : IProp GF :=
  iprop(cliCore (G := G) γ c ∗ clientPers (G := G) γ)

/-- Machine `i`'s share (`rabia_dist.machines`' order: the orchestrator, the clients, the
servers). -/
def rbPs (γ : Names) (γp : PendNames) (nc : Nat) : Nat → IProp GF := fun i =>
  if i = 0 then orchShare (G := G) γ γp
  else if i ≤ nc then clientShare (G := G) γ (i - 1)
  else serverShare (G := G) γ (i - 1 - nc)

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

/-- A persistent `P` joins every element of a big separating conjunction. -/
theorem bigSepL_sep_pers {A : Type _} (l : List A) (Φ : Nat → A → IProp GF)
    (P : IProp GF) [Persistent P] :
    P ∗ ([∗list] k ↦ x ∈ l, Φ k x) ⊢ [∗list] k ↦ x ∈ l, (Φ k x ∗ P) := by
  iintro ⟨#HP, H⟩
  iapply BigSepL.bigSepL_sep_eqv.2
  iframe H
  iapply (BigSepL.bigSepL_intro (P := iprop(□ P)) (fun _ _ _ => intuitionistically_elim))
  iexact HP

/-- **The shares' list, by machine.** -/
theorem rbPs_split [GoSemanticsFunctions] (γ : Names) (γp : PendNames) (σ : Nat → state) :
    orchShare (G := G) γ γp ∗ clientPers (G := G) γ ∗
      ([∗list] c ∈ List.range RbCfg.cfgD.clients.length, cliCore (G := G) γ c) ∗
      ([∗list] s ∈ List.range RbCfg.cfgD.servers.length, serverShare (G := G) γ s) ⊢
      [∗list] i ↦ _m ∈ rabia_dist.machines RbCfg.cfgD σ,
        rbPs (G := G) γ γp RbCfg.cfgD.clients.length i := by
  iintro ⟨Ho, #Hcp, Hcs, Hss⟩
  rw [rabia_dist.machines_eq]
  iapply BigSepL.bigSepL_cons.2
  isplitl [Ho]
  · simp only [rbPs, ↓reduceIte]; iexact Ho
  iapply BigSepL.bigSepL_append.2
  ihave Hcs := bigSepL_sep_pers _ (fun _ c => cliCore (G := G) γ c) (clientPers (G := G) γ)
    $$ [$Hcp $Hcs]
  isplitl [Hcs]
  · iapply (bigSepL_range_map RbCfg.cfgD.clients.length _
      (fun c => iprop(cliCore (G := G) γ c ∗ clientPers (G := G) γ))
      (fun k _ => rbPs (G := G) γ γp RbCfg.cfgD.clients.length (k + 1)) (fun k hk => by
        show iprop(cliCore (G := G) γ k ∗ clientPers (G := G) γ) ⊢
          rbPs (G := G) γ γp RbCfg.cfgD.clients.length (k + 1)
        unfold rbPs
        rw [if_neg (by omega), if_pos (by omega), show k + 1 - 1 = k by omega]
        exact .rfl)) $$ Hcs
  · rw [List.length_map, List.length_range]
    iapply (bigSepL_range_map RbCfg.cfgD.servers.length _ (fun k => serverShare (G := G) γ k)
      (fun k _ => rbPs (G := G) γ γp RbCfg.cfgD.clients.length (k + RbCfg.cfgD.clients.length + 1))
      (fun k hk => by
        show serverShare (G := G) γ k ⊢
          rbPs (G := G) γ γp RbCfg.cfgD.clients.length (k + RbCfg.cfgD.clients.length + 1)
        unfold rbPs
        rw [if_neg (by omega), if_neg (by omega),
          show k + RbCfg.cfgD.clients.length + 1 - 1 - RbCfg.cfgD.clients.length = k by omega]))
      $$ Hss

end shares

/-! ## The programs -/

section progs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : rabia.examples.rabianet.Assumptions]
variable [github_com.gogo.protobuf.proto.Hyps GF]
variable (hfips : crypto.fips140.godebugFips140 = go!"" ∨ crypto.fips140.godebugFips140 = go!"off")
include hfips

section good
variable [RbCfg] [π : NetProtoGS]

/-- **The orchestrator's machine** (see the file header). -/
theorem wp_orchProg [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [ρ : RemoteGS] (wp_Orch : Orch.spec (GF := GF) (hG := hG)) (γ : Names)
    (γp : PendNames) (hrb : receiptBound GF ≤ 2 ^ 63) :
    ⊢ orchShare (G := hG.goose_globalGS) γ γp -∗
      ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗
      WP (rabia_dist.orchProg RbCfg.cfgD) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hsh Hgs
  unfold rabia_dist.orchProg
  wp_apply (wp_boot hfips) $$ Hgs as ⟨#Hkp, -⟩
  wp_pures
  wp_bind (rabia_dist.deploymentLit RbCfg.cfgD)
  iapply rabia_dist.wp_deploymentLit
  iintro %v #Hrepr
  iunfold orchShare at Hsh
  icases Hsh with ⟨Hc, #Hra, #Hmap, #Hpend, Hlib, Hbud⟩
  wp_apply wp_Orch γ γp v hrb $$ [Hc Hlib Hbud]
  · iframe #
    iframe Hc Hlib Hbud
  ipureintro; rfl

/-- **Client `c`'s machine** (see the file header). -/
theorem wp_clientProg [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [ρ : RemoteGS] (wp_Client : Client.spec (GF := GF) (hG := hG)) (γ : Names)
    (c : Nat) (hc : c < nC) (hbud : ρ.bud (cliAddr c) = some 24) :
    ⊢ clientShare (G := hG.goose_globalGS) γ c -∗
      ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗
      WP (rabia_dist.clientProg RbCfg.cfgD c) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hsh Hgs
  unfold rabia_dist.clientProg
  wp_apply (wp_boot hfips) $$ Hgs as ⟨#Hkp, %σ, Hσ⟩
  wp_pures
  wp_bind (rabia_dist.deploymentLit RbCfg.cfgD)
  iapply rabia_dist.wp_deploymentLit
  iintro %v #Hrepr
  iunfold clientShare at Hsh
  iunfold clientPers at Hsh
  icases Hsh with ⟨Hcc, #Hra, #Hmap⟩
  ihave #Hrc : remoteAddr (Gg := hG.goose_globalGS) (kvR γ) (cliAddr c) $$ []
  · have hlen : c < RbCfg.cfgD.serveAddrs.length := by
      rw [rabia_dist.Deployment.length_serveAddrs]; exact hc
    iapply BigSepL.bigSepL_lookup (i := c)
      (by unfold cliAddr; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]; rfl)
      $$ Hra
  wp_apply wp_Client γ c σ v hc hbud $$ [Hcc Hσ] as %hF
  · iframe #
    iframe Hcc Hσ
  exact hF.elim

/-- **Server `i`'s machine** (see the file header). -/
theorem wp_serverProg [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (wp_Server : Server.spec (GF := GF) (hG := hG)) (γ : Names) (i : Nat)
    (hi : i < maxS) :
    ⊢ serverShare (G := hG.goose_globalGS) γ i -∗
      ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗
      WP (rabia_dist.serverProg RbCfg.cfgD i) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hsh Hgs
  unfold rabia_dist.serverProg
  wp_apply (wp_boot hfips) $$ Hgs as ⟨#Hkp, %σ, Hσ⟩
  wp_pures
  wp_bind (rabia_dist.deploymentLit RbCfg.cfgD)
  iapply rabia_dist.wp_deploymentLit
  iintro %v #Hrepr
  wp_apply wp_Server γ i σ v hi $$ [Hsh Hσ] as %hF
  · iframe #
    iframe Hsh Hσ
  exact hF.elim

end good

/-- **The orchestrator's machine on a malformed deployment** (see the file header). -/
theorem wp_orchProg_bad [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (wp_Orch : Orch.specBad (GF := GF) (hG := hG))
    (d : rabia_dist.Deployment) (hd : ¬ d.WF) :
    ⊢ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗
      WP (rabia_dist.orchProg d) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hgs
  unfold rabia_dist.orchProg
  wp_apply (wp_boot hfips) $$ Hgs as ⟨#Hkp, -⟩
  wp_pures
  wp_bind (rabia_dist.deploymentLit d)
  iapply rabia_dist.wp_deploymentLit
  iintro %v #Hrepr
  wp_apply wp_Orch v d hd $$ [Hrepr]
  · iframe #
  ipureintro; rfl

/-- **Client `c`'s machine on a malformed deployment** (see the file header). -/
theorem wp_clientProg_bad [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (wp_Client : Client.specBad (GF := GF) (hG := hG))
    (d : rabia_dist.Deployment) (hd : ¬ d.WF) (c : Nat) :
    ⊢ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗
      WP (rabia_dist.clientProg d c) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hgs
  unfold rabia_dist.clientProg
  wp_apply (wp_boot hfips) $$ Hgs as ⟨#Hkp, -⟩
  wp_pures
  wp_bind (rabia_dist.deploymentLit d)
  iapply rabia_dist.wp_deploymentLit
  iintro %v #Hrepr
  wp_apply wp_Client v d (W64 c) (.inl hd) $$ [Hrepr]
  · iframe #
  ipureintro; rfl

/-- **Server `i`'s machine on a malformed deployment** (see the file header). -/
theorem wp_serverProg_bad [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (wp_Server : Server.specBad (GF := GF) (hG := hG))
    (d : rabia_dist.Deployment) (hd : ¬ d.WF) (i : Nat) :
    ⊢ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗
      WP (rabia_dist.serverProg d i) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hgs
  unfold rabia_dist.serverProg
  wp_apply (wp_boot hfips) $$ Hgs as ⟨#Hkp, -⟩
  wp_pures
  wp_bind (rabia_dist.deploymentLit d)
  iapply rabia_dist.wp_deploymentLit
  iintro %v #Hrepr
  wp_apply wp_Server v d (W64 i) (.inl hd) $$ [Hrepr]
  · iframe #
  ipureintro; rfl

end progs

end rabia.examples.rabianet
end Perennial
