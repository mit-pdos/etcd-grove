/- Lean-first (no Rocq counterpart).

# quepaxa's machines' programs, from their shares

Every machine runs `quepaxanet.initialize' #() ;; f(deploymentLit d, …)` (the statement file:
`orchProg`, `clientProg`, `serverProg`): `quepaxanet`'s first initialization (`BootLinked.lean`,
`wp_boot`, at `quepaxanet`'s own package table `getIsPkgInit`), the deployment's literal
(`wp_deploymentLit`: a Go value holding `d`), then the entry point.

* On a well-formed deployment (`d = QpCfg.cfgD`), from the machine's share of the start
  (`orchShare`, `clientShare`, `serverShare`): `wp_orchProg`, `wp_clientProg`, `wp_serverProg`, by
  the entry points' specs (`ClientSpec.lean`, taken as hypotheses: the top level passes their linked
  forms, `Link.lean`).
* On a malformed one (`¬ d.WF`), from nothing: `wp_orchProg_bad`, `wp_clientProg_bad`,
  `wp_serverProg_bad`, by the entry points' `specBad`s (each calls `WellFormed` first and returns).

The boot takes the statement's condition on the `fips140` GODEBUG setting (`hfips`, the first explicit
argument of every theorem here: go-redis's initializer's axiom takes it).

A linking module (it uses `wp_boot`). The machine indexes (`machines_getElem?`) and the shares'
list (`qpPs`, `qpPs_split`) are here too (rabia's `ProgsLinked.lean`).
-/
module

public import QuePaxa.Proof.raxos.examples.quepaxanet.BootLinked
public import QuePaxa.Proof.raxos.examples.quepaxanet.PkgTable
public import QuePaxa.Proof.raxos.examples.quepaxanet.DeploymentLit
public import QuePaxa.Spec.raxos.examples.quepaxanet.TopLevelRobustness
public import QuePaxa.Proof.raxos.examples.quepaxanet.Start

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace quepaxa_dist

section machines
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

/-- The orchestrator's program (`machines`' first). -/
abbrev orchProg (d : Deployment) : Expr :=
  raxos.examples.quepaxanet.initialize' #() ;; (@! raxos.examples.quepaxanet.Orch) (deploymentLit d)

/-- Client `c`'s program (`machines`'). -/
abbrev clientProg (d : Deployment) (c : Nat) : Expr :=
  raxos.examples.quepaxanet.initialize' #() ;;
    (@! raxos.examples.quepaxanet.Client) (deploymentLit d) #(W64 c)

/-- Server `i`'s program (`machines`'). -/
abbrev serverProg (d : Deployment) (i : Nat) : Expr :=
  raxos.examples.quepaxanet.initialize' #() ;;
    (@! raxos.examples.quepaxanet.Server) (deploymentLit d) #(W64 i)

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

end quepaxa_dist

namespace raxos.examples.quepaxanet

open EtcdGrove github_com.mit_pdos.etcd_grove.examples.lib.remote Perennial.raxos Perennial.raxos.pure

attribute [local instance] GooseGlobalGS.gooseInvGS

/-! ## The machines' shares -/

section shares
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS]
variable [QpCfg] [ρ : RemoteGS]

/-- The orchestrator's share: `Orch.spec`'s precondition but its package's fact and the
deployment's value. -/
def orchShare (γ : QNames) (γp : PendNames) : IProp GF :=
  iprop(orchRes (Gg := G) γ ∗
    ([∗list] a ∈ QpCfg.cfgD.serveAddrs, remoteAddr (Gg := G) (qR γ) a) ∗
    mapCtx (Gg := G) (I := QIn) ∗
    pendCtx (Gg := G) (qR γ) (qS0 (GF := GF)) γp ∗
    pendLib (Gg := G) (qS0 (GF := GF)) γp (qS0 (GF := GF)).M.init ∗
    [∗list] a ∈ QpCfg.cfgD.serveAddrs, budUnits (Gg := G) a 60)

/-- What every client machine shares (persistent): remote's protocols of the serve addresses and
remote's map of operations. -/
def clientPers (γ : QNames) : IProp GF :=
  iprop(([∗list] a ∈ QpCfg.cfgD.serveAddrs, remoteAddr (Gg := G) (qR γ) a) ∗
    mapCtx (Gg := G) (I := QIn))

instance clientPers_persistent (γ : QNames) : Persistent (clientPers (G := G) γ) := by
  unfold clientPers; infer_instance

/-- Client machine `c`'s share: its part of the start (`clientRes`) and `clientPers`. -/
def clientShare (γ : QNames) (c : Nat) : IProp GF :=
  iprop(clientRes (Gg := G) γ c ∗ clientPers (G := G) γ)

/-- Server machine `i`'s share: replica `i + 1`'s part of the start. -/
def serverShare (γ : QNames) (i : Nat) : IProp GF := serverRes (Gg := G) γ (i + 1)

/-- Machine `i`'s share (`quepaxa_dist.machines`' order: the orchestrator, the clients, the
servers). -/
def qpPs (γ : QNames) (γp : PendNames) (nc : Nat) : Nat → IProp GF := fun i =>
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
theorem qpPs_split [GoSemanticsFunctions] (γ : QNames) (γp : PendNames) (σ : Nat → state) :
    orchShare (G := G) γ γp ∗ clientPers (G := G) γ ∗
      ([∗list] c ∈ List.range QpCfg.cfgD.clients.length, clientRes (Gg := G) γ c) ∗
      ([∗list] s ∈ List.range QpCfg.cfgD.servers.length, serverShare (G := G) γ s) ⊢
      [∗list] i ↦ _m ∈ quepaxa_dist.machines QpCfg.cfgD σ,
        qpPs (G := G) γ γp QpCfg.cfgD.clients.length i := by
  iintro ⟨Ho, #Hcp, Hcs, Hss⟩
  rw [quepaxa_dist.machines_eq]
  iapply BigSepL.bigSepL_cons.2
  isplitl [Ho]
  · simp only [qpPs, ↓reduceIte]; iexact Ho
  iapply BigSepL.bigSepL_append.2
  ihave Hcs := bigSepL_sep_pers _ (fun _ c => clientRes (Gg := G) γ c) (clientPers (G := G) γ)
    $$ [$Hcp $Hcs]
  isplitl [Hcs]
  · iapply (bigSepL_range_map QpCfg.cfgD.clients.length _
      (fun c => iprop(clientRes (Gg := G) γ c ∗ clientPers (G := G) γ))
      (fun k _ => qpPs (G := G) γ γp QpCfg.cfgD.clients.length (k + 1)) (fun k hk => by
        show iprop(clientRes (Gg := G) γ k ∗ clientPers (G := G) γ) ⊢
          qpPs (G := G) γ γp QpCfg.cfgD.clients.length (k + 1)
        unfold qpPs
        rw [if_neg (by omega), if_pos (by omega), show k + 1 - 1 = k by omega]
        exact .rfl)) $$ Hcs
  · rw [List.length_map, List.length_range]
    iapply (bigSepL_range_map QpCfg.cfgD.servers.length _ (fun k => serverShare (G := G) γ k)
      (fun k _ => qpPs (G := G) γ γp QpCfg.cfgD.clients.length (k + QpCfg.cfgD.clients.length + 1))
      (fun k hk => by
        show serverShare (G := G) γ k ⊢
          qpPs (G := G) γ γp QpCfg.cfgD.clients.length (k + QpCfg.cfgD.clients.length + 1)
        unfold qpPs
        rw [if_neg (by omega), if_neg (by omega),
          show k + QpCfg.cfgD.clients.length + 1 - 1 - QpCfg.cfgD.clients.length = k by omega]))
      $$ Hss

end shares

/-! ## The programs -/

section progs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [HasExt reflectExt]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : raxos.examples.quepaxanet.Assumptions]
variable (hfips : crypto.fips140.godebugFips140 = go!"" ∨ crypto.fips140.godebugFips140 = go!"off")
include hfips
variable (hbinlog : Fs.fsEnv (L := hG.goose_localGS) go!"GRPC_BINARY_LOG_FILTER" = go!"")
include hbinlog

section good
variable [QpCfg] [π : NetProtoGS]

/-- **The orchestrator's machine** (see the file header). -/
theorem wp_orchProg [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [ρ : RemoteGS] (wp_Orch : Orch.spec (GF := GF) (hG := hG)) (γ : QNames)
    (γp : PendNames) (hrb : receiptBound GF ≤ 2 ^ 63) :
    ⊢ orchShare (G := hG.goose_globalGS) γ γp -∗
      ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗
      WP (quepaxa_dist.orchProg QpCfg.cfgD) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hsh Hgs
  unfold quepaxa_dist.orchProg
  wp_apply (wp_boot hfips hbinlog) $$ Hgs as ⟨#Hkp, -⟩
  wp_pures
  wp_bind (quepaxa_dist.deploymentLit QpCfg.cfgD)
  iapply quepaxa_dist.wp_deploymentLit
  iintro %v #Hrepr
  iunfold orchShare at Hsh
  icases Hsh with ⟨Hc, #Hra, #Hmap, #Hpend, Hlib, Hbud⟩
  wp_apply wp_Orch γ γp v hrb $$ [Hc Hlib Hbud]
  · iframe #
    iframe Hc Hlib Hbud
  ipureintro; rfl

/-- **Client `c`'s machine** (see the file header). -/
theorem wp_clientProg [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [ρ : RemoteGS] (wp_Client : Client.spec (GF := GF) (hG := hG)) (γ : QNames)
    (c : Nat) (hc : c < nC) :
    ⊢ clientShare (G := hG.goose_globalGS) γ c -∗
      ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗
      WP (quepaxa_dist.clientProg QpCfg.cfgD c) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  have hlt := nC_lt
  have hcw : uint.nat (W64 (c : Int)) = c := by word
  iintro Hsh Hgs
  unfold quepaxa_dist.clientProg
  wp_apply (wp_boot hfips hbinlog) $$ Hgs as ⟨#Hkp, -⟩
  wp_pures
  wp_bind (quepaxa_dist.deploymentLit QpCfg.cfgD)
  iapply quepaxa_dist.wp_deploymentLit
  iintro %v #Hrepr
  iunfold clientShare at Hsh
  iunfold clientPers at Hsh
  icases Hsh with ⟨Hcc, #Hra, #Hmap⟩
  ihave #Hrc : remoteAddr (Gg := hG.goose_globalGS) (qR γ) (serveAddr c) $$ []
  · have hlen : c < QpCfg.cfgD.serveAddrs.length := by
      rw [quepaxa_dist.Deployment.length_serveAddrs]; exact hc
    iapply BigSepL.bigSepL_lookup (i := c)
      (by unfold serveAddr; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]; rfl)
      $$ Hra
  have hc' : uint.nat (W64 (c : Int)) < nC := by rw [hcw]; exact hc
  wp_apply wp_Client γ v (W64 (c : Int)) hc' $$ [Hcc] as %hF
  · rw [hcw]
    iframe #
    iframe Hcc
  exact hF.elim

/-- **Server `i`'s machine** (see the file header). -/
theorem wp_serverProg [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (wp_Server : Server.spec (GF := GF) (hG := hG)) (γ : QNames) (i : Nat)
    (hi : i < nS) :
    ⊢ serverShare (G := hG.goose_globalGS) γ i -∗
      ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗
      WP (quepaxa_dist.serverProg QpCfg.cfgD i) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  have hns := nS_le
  have hiw : uint.nat (W64 (i : Int)) = i := by word
  iintro Hsh Hgs
  unfold quepaxa_dist.serverProg
  wp_apply (wp_boot hfips hbinlog) $$ Hgs as ⟨#Hkp, -⟩
  wp_pures
  wp_bind (quepaxa_dist.deploymentLit QpCfg.cfgD)
  iapply quepaxa_dist.wp_deploymentLit
  iintro %v #Hrepr
  have hi' : uint.nat (W64 (i : Int)) < nS := by rw [hiw]; exact hi
  wp_apply wp_Server γ v (W64 (i : Int)) hi' $$ [Hsh] as %hF
  · rw [hiw]
    iframe #
    iunfold serverShare at Hsh
    iframe Hsh
  exact hF.elim

end good

/-- **The orchestrator's machine on a malformed deployment** (see the file header). -/
theorem wp_orchProg_bad [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (wp_Orch : Orch.specBad (GF := GF) (hG := hG))
    (d : quepaxa_dist.Deployment) (hd : ¬ d.WF) :
    ⊢ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗
      WP (quepaxa_dist.orchProg d) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hgs
  unfold quepaxa_dist.orchProg
  wp_apply (wp_boot hfips hbinlog) $$ Hgs as ⟨#Hkp, -⟩
  wp_pures
  wp_bind (quepaxa_dist.deploymentLit d)
  iapply quepaxa_dist.wp_deploymentLit
  iintro %v #Hrepr
  wp_apply wp_Orch v d hd $$ [Hrepr]
  · iframe #
  ipureintro; rfl

/-- **Client `c`'s machine on a malformed deployment** (see the file header). -/
theorem wp_clientProg_bad [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (wp_Client : Client.specBad (GF := GF) (hG := hG))
    (d : quepaxa_dist.Deployment) (hd : ¬ d.WF) (c : Nat) :
    ⊢ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗
      WP (quepaxa_dist.clientProg d c) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hgs
  unfold quepaxa_dist.clientProg
  wp_apply (wp_boot hfips hbinlog) $$ Hgs as ⟨#Hkp, -⟩
  wp_pures
  wp_bind (quepaxa_dist.deploymentLit d)
  iapply quepaxa_dist.wp_deploymentLit
  iintro %v #Hrepr
  wp_apply wp_Client v d (W64 c) (.inl hd) $$ [Hrepr]
  · iframe #
  ipureintro; rfl

/-- **Server `i`'s machine on a malformed deployment** (see the file header). -/
theorem wp_serverProg_bad [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (wp_Server : Server.specBad (GF := GF) (hG := hG))
    (d : quepaxa_dist.Deployment) (hd : ¬ d.WF) (i : Nat) :
    ⊢ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗
      WP (quepaxa_dist.serverProg d i) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hgs
  unfold quepaxa_dist.serverProg
  wp_apply (wp_boot hfips hbinlog) $$ Hgs as ⟨#Hkp, -⟩
  wp_pures
  wp_bind (quepaxa_dist.deploymentLit d)
  iapply quepaxa_dist.wp_deploymentLit
  iintro %v #Hrepr
  wp_apply wp_Server v d (W64 i) (.inl hd) $$ [Hrepr]
  · iframe #
  ipureintro; rfl

end progs

end raxos.examples.quepaxanet
end Perennial
