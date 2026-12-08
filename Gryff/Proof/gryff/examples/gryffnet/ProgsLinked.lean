/- Lean-first (no Rocq counterpart).

The machines' programs (`gryff_dist.machines`, the statement's file) and their proofs, from the entry
points' specs (`WorkloadSpecs.lean`'s `Orch`/`Client`, `ServerSpec.lean`'s `Master`/`Replica`, hypotheses
here, the links' theorems at the top level), as epaxos's and vr's `ProgsLinked.lean`:

* the four programs (`orchProg`, `clientProg`, `masterProg`, `replicaProg`), `machines_eq` (`rfl`) and
  `machines_getElem?` (machine `i` is one of the four kinds);
* the machines' shares of the start (`orchMach`, `clientMach`, `serverShare`), `gryffPs` (machine
  `i`'s, in `machines`' order) and `gryffPs_split` (the start's resources give them all);
* each machine's boot (`Boot.lean`'s `wp_initialize'_own`: `gryffnet`'s first initialization, on a
  machine of at most `2 ^ 30` threads, keeping `gryff`'s variables and trace prophecy and net/rpc's and
  net/http's boot resources), then its entry point on the deployment's Go value (`wp_deploymentLit`): on
  the well-formed deployment (`GryffCfg`) from its share, on a malformed one from nothing
  (`wp_*Prog_bad`).
-/
module

public import Gryff.Proof.gryff.examples.gryffnet.Boot
public import Gryff.Proof.gryff.examples.gryffnet.DeploymentLit
public import Gryff.Proof.gryff.examples.gryffnet.WorkloadSpecs
public import Gryff.Proof.gryff.examples.gryffnet.ServerSpec
public import Gryff.Proof.gryff.Start
public import Net.Proof.net.rpc.Results

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace gryff_dist

section machines
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

open gryff.examples in
/-- The orchestrator's program (`machines`' first). -/
abbrev orchProg (d : Deployment) : Expr :=
  gryffnet.initialize' #() ;; (@! gryffnet.Orch) (deploymentLit d)

open gryff.examples in
/-- Client `c`'s program (`machines`'). -/
abbrev clientProg (d : Deployment) (c : Nat) : Expr :=
  gryffnet.initialize' #() ;; (@! gryffnet.Client) (deploymentLit d) #(W64 c)

open gryff.examples in
/-- The master's program (`machines`'). -/
abbrev masterProg (d : Deployment) : Expr :=
  gryffnet.initialize' #() ;; (@! gryffnet.Master) (deploymentLit d)

open gryff.examples in
/-- Replica `i`'s program (`machines`'). -/
abbrev replicaProg (d : Deployment) (i : Nat) : Expr :=
  gryffnet.initialize' #() ;; (@! gryffnet.Replica) (deploymentLit d) #(W64 i)

/-- `machines` in terms of the four programs (the definitions agree by `rfl`). -/
theorem machines_eq (d : Deployment) (σ : Nat → state) :
    machines d σ = (orchProg d, σ 0) ::
      ((List.range d.clients.length).map (fun c => (clientProg d c, σ (1 + c))) ++
       (masterProg d, σ (1 + d.clients.length)) ::
       (List.range d.replicas.length).map
         (fun i => (replicaProg d i, σ (2 + d.clients.length + i)))) :=
  rfl

theorem getElem?_map_range {α : Type _} (n i : Nat) (f : Nat → α) (a : α)
    (h : ((List.range n).map f)[i]? = some a) : i < n ∧ a = f i := by
  rw [List.getElem?_map] at h
  by_cases hi : i < n
  · rw [List.getElem?_range hi] at h
    exact ⟨hi, (Option.some.inj h).symm⟩
  · rw [List.getElem?_eq_none (by simpa using hi)] at h
    cases h

/-- **Machine `i`**: the orchestrator, a client's, the master's or a replica's. -/
theorem machines_getElem? (d : Deployment) (σ : Nat → state) (i : Nat) (m : Expr × state)
    (h : (machines d σ)[i]? = some m) :
    (i = 0 ∧ m = (orchProg d, σ 0)) ∨
    (∃ c, c < d.clients.length ∧ i = 1 + c ∧ m = (clientProg d c, σ (1 + c))) ∨
    (i = 1 + d.clients.length ∧ m = (masterProg d, σ (1 + d.clients.length))) ∨
    (∃ k, k < d.replicas.length ∧ i = 2 + d.clients.length + k ∧
      m = (replicaProg d k, σ (2 + d.clients.length + k))) := by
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
      right
      cases hj : i - d.clients.length with
      | zero =>
        rw [hj] at h
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        left
        refine ⟨by omega, ?_⟩
        rw [← h]
      | succ j =>
        rw [hj] at h
        simp only [List.getElem?_cons_succ] at h
        obtain ⟨hk, rfl⟩ := getElem?_map_range _ _ _ _ h
        right
        exact ⟨j, hk, by omega, rfl⟩

end machines

end gryff_dist

namespace gryff.examples.gryffnet

open EtcdGrove EtcdGrove.linkv github_com.mit_pdos.etcd_grove.examples.lib.remote Perennial.gryff
open gryff.boot (gryffGlobals bootProph)

attribute [local instance] netExts netExtsSemantics netExtsInterp netExts_hasNet netExts_hasReflect netExts_hasClock
  GooseGlobalGS.gooseInvGS

/-! ## The machines' shares -/

section shares
variable [GoGlobalContext] {GF : BundledGFunctors} [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS]
variable [RpcHttpAddr GF] [Perennial.gryff.model.GrN] [GryffCfg] [ρ : RemoteGS]

/-- The orchestrator's share: `Orch.spec`'s precondition but its package's fact and the deployment's
value. -/
def orchMach (γ : ProtoNames) (γp : PendNames) : IProp GF :=
  iprop(([∗list] a ∈ clientAddrs, remoteAddr (Gg := G) (casR γ) a) ∗
    mapCtx (Gg := G) (I := In) ∗
    pendCtx (Gg := G) (casR γ) (casS0 (GF := GF)) γp ∗
    pendLib (Gg := G) (casS0 (GF := GF)) γp (casS0 (GF := GF)).M.init ∗
    [∗list] a ∈ clientAddrs, budUnits (Gg := G) a 12)

/-- Client `c`'s machine's share. -/
def clientMach (γ : GryffNames GF) (c : Nat) : IProp GF :=
  iprop(clientNodeShare γ c ∗ remoteAddr (Gg := G) (casR γ.proto) (clientAddrs.getD c []) ∗
    mapCtx (Gg := G) (I := In))

/-- Machine `i`'s share (`gryff_dist.machines`' order: the orchestrator, the `nc` clients, then server
`j` at `nc + 1 + j`: the master (`j = 0`) and the replicas `j = 1 .. nR`). -/
def gryffPs (γ : GryffNames GF) (γp : PendNames) (nc : Nat) : Nat → IProp GF :=
  fun i =>
    if i = 0 then orchMach (G := G) γ.proto γp
    else if i ≤ nc then clientMach (G := G) γ (i - 1)
    else serverShare γ (i - nc - 1)

end shares

section split
variable [GoGlobalContext] {GF : BundledGFunctors} [G : GooseGlobalGS .hasLC GF]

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

variable [π : NetProtoGS] [RpcHttpAddr GF] [Perennial.gryff.model.GrN] [GryffCfg] [ρ : RemoteGS]

theorem gryffPs_server (γ : GryffNames GF) (γp : PendNames) (j nc i : Nat) (h : i = nc + 1 + j) :
    serverShare γ j ⊢ gryffPs (G := G) γ γp nc i := by
  subst h
  unfold gryffPs
  rw [if_neg (by omega), if_neg (by omega), show nc + 1 + j - nc - 1 = j by omega]

/-- **The shares' list, by machine.** -/
theorem gryffPs_split [GoSemanticsFunctions] (γ : GryffNames GF) (γp : PendNames) (σ : Nat → state) :
    orchMach (G := G) γ.proto γp ∗
      □ ([∗list] a ∈ clientAddrs, remoteAddr (Gg := G) (casR γ.proto) a) ∗ □ mapCtx (Gg := G) (I := In) ∗
      ([∗list] c ∈ List.range nClients, clientNodeShare γ c) ∗
      ([∗list] i ∈ List.range (model.nR + 1), serverShare γ i) ⊢
      [∗list] i ↦ _m ∈ gryff_dist.machines GryffCfg.cfgD σ,
        gryffPs (G := G) γ γp GryffCfg.cfgD.clients.length i := by
  iintro ⟨Ho, #Hra, #Hmap, Hcs, Hss⟩
  rw [gryff_dist.machines_eq, cfg_nr]
  iapply BigSepL.bigSepL_cons.2
  isplitl [Ho]
  · simp only [gryffPs, ↓reduceIte]; iexact Ho
  iapply BigSepL.bigSepL_append.2
  ihave Hcs' : [∗list] c ∈ List.range GryffCfg.cfgD.clients.length, clientNodeShare γ c $$ [Hcs]
  · unfold nClients; iexact Hcs
  ihave Hcm : [∗list] c ∈ List.range GryffCfg.cfgD.clients.length, clientMach (G := G) γ c $$ [Hcs']
  · iapply BigSepL.bigSepL_impl $$ Hcs'
    iintro !> %k %c %Hk Hc
    have hc : c < clientAddrs.length := by
      have := List.mem_range.1 (List.mem_of_getElem? Hk); exact this
    iunfold clientMach
    iframe Hc
    isplitr
    · iapply (BigSepL.bigSepL_lookup (i := c) (x := clientAddrs.getD c [])
        (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]; rfl)) $$ Hra
    · iexact Hmap
  isplitl [Hcm]
  · iapply (bigSepL_range_map GryffCfg.cfgD.clients.length _ (fun c => clientMach (G := G) γ c)
      (fun k _ => gryffPs (G := G) γ γp GryffCfg.cfgD.clients.length (k + 1)) (fun k hk => by
        show clientMach (G := G) γ k ⊢ gryffPs (G := G) γ γp GryffCfg.cfgD.clients.length (k + 1)
        unfold gryffPs
        rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel])) $$ Hcm
  · simp only [List.length_map, List.length_range]
    iapply (Perennial.gryff.bigSepL_mono_len (List.range (model.nR + 1)) _
      (fun _ j => serverShare γ j) _ (by simp) (fun k x y hx _ => by
        rw [List.getElem?_range (by have := (List.getElem?_eq_some_iff.1 hx).1; simpa using this)]
          at hx
        cases hx
        exact gryffPs_server (G := G) γ γp k _ _ (by omega))) $$ Hss

end split

/-! ## The programs -/

section progs
variable [go_gctx : GoGlobalContext] {GF : BundledGFunctors}
variable [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics] [π : NetProtoGS]
variable [examples.gryffnet.Assumptions] [net.rpc.Assumptions] [net.http.Assumptions]
variable (hT : threadBound GF ≤ 2 ^ 30)

local notation "gnetPkg" => pkg_id.gryff.examples.gryffnet

include hT in
/-- The machine's boot (`Boot.lean`'s `wp_initialize'_own`, with Net's proof of
`net.rpc.NewServer`), from its empty package state. -/
theorem wp_boot [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    {{ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ }}
      (App (Val examples.gryffnet.initialize') (Val #()))
    {{ RET #(); isPkgInit (PROP := IProp GF) gnetPkg ∗ gryffGlobals ∗ bootProph ∗ serverBoot (GF := GF) }} := by
  iintro %Φ Hgs HΦ
  iapply (wp_initialize'_own hT net.rpc.NewServer.wp_owned) $$ Hgs
  inext
  iintro ⟨-, #Hkp, HR⟩
  iapply HΦ
  iframe Hkp HR

section good
variable [Perennial.gryff.model.GrN] [GryffCfg]

include hT in
/-- **The orchestrator's machine** (see the file header). -/
theorem wp_orchProg [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [ρ : RemoteGS] (wp_Orch : Orch.spec (GF := GF) (hG := hG))
    (γ : ProtoNames) (γp : PendNames) (hrb : receiptBound GF ≤ 2 ^ 63) :
    ⊢ orchMach (G := hG.goose_globalGS) γ γp -∗
      ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗ threadTok -∗
      WP (gryff_dist.orchProg GryffCfg.cfgD) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hsh Hgs -
  unfold gryff_dist.orchProg
  wp_apply (wp_boot hT) $$ Hgs as ⟨#Hkp, -⟩
  wp_pures
  wp_bind (gryff_dist.deploymentLit GryffCfg.cfgD)
  iapply gryff_dist.wp_deploymentLit
  iintro %v #Hrepr
  wp_apply wp_Orch γ γp v hrb $$ [Hsh]
  · iframe Hrepr
    iunfold orchMach at Hsh
    iexact Hsh
  ipureintro; rfl

include hT in
/-- **Client `c`'s machine** (see the file header). -/
theorem wp_clientProg [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [ρ : RemoteGS] [RpcHttpAddr GF]
    (wp_Client : Client.spec (GF := GF) (hG := hG))
    (γ : GryffNames GF) (c : Nat) (hc : c < GryffCfg.cfgD.clients.length) :
    ⊢ clientMach (G := hG.goose_globalGS) γ c -∗
      ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗ threadTok -∗
      WP (gryff_dist.clientProg GryffCfg.cfgD c) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hsh Hgs -
  unfold gryff_dist.clientProg
  wp_apply (wp_boot hT) $$ Hgs as ⟨#Hkp, -⟩
  wp_pures
  wp_bind (gryff_dist.deploymentLit GryffCfg.cfgD)
  iapply gryff_dist.wp_deploymentLit
  iintro %v #Hrepr
  iunfold clientMach at Hsh
  icases Hsh with ⟨Hsh, #Hr, #Hm⟩
  unfold clientNodeShare netShare
  icases Hsh with ⟨⟨#Hrl, -⟩, #Hsi, Hst⟩
  ihave #Hpi := sharedInvs_proto γ $$ Hsi
  wp_apply wp_Client γ c v hc $$ [Hst] as %hF
  · unfold replicaLises
    iframe #
    iframe Hst
  exact hF.elim

include hT in
/-- **The master's machine** (see the file header). -/
theorem wp_masterProg [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [RpcHttpAddr GF] (wp_Master : Master.spec (GF := GF) (hG := hG))
    (γ : GryffNames GF) (hb : threadBound GF ≤ 2 ^ 31 ∧ receiptBound GF ≤ 2 ^ 64) :
    ⊢ serverShare γ 0 -∗
      ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗ threadTok -∗
      WP (gryff_dist.masterProg GryffCfg.cfgD) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hsh Hgs Htok
  unfold gryff_dist.masterProg
  wp_apply (wp_boot hT) $$ Hgs as ⟨#Hkp, -, -, HR⟩
  wp_pures
  wp_bind (gryff_dist.deploymentLit GryffCfg.cfgD)
  iapply gryff_dist.wp_deploymentLit
  iintro %v #Hrepr
  wp_apply wp_Master γ v $$ [Hsh HR Htok]
  · iframe Hrepr Hsh HR Htok
    ipureintro; exact hb
  ipureintro; rfl

include hT in
/-- **Replica `i`'s machine** (see the file header). -/
theorem wp_replicaProg [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [RpcHttpAddr GF] (wp_Replica : Replica.spec (GF := GF) (hG := hG))
    (γ : GryffNames GF) (i : Nat) (hi : i < model.nR)
    (hb : threadBound GF ≤ 2 ^ 31 ∧ receiptBound GF ≤ 2 ^ 64) :
    ⊢ serverShare γ (i + 1) -∗
      ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗ threadTok -∗
      WP (gryff_dist.replicaProg GryffCfg.cfgD i) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hsh Hgs Htok
  unfold gryff_dist.replicaProg
  wp_apply (wp_boot hT) $$ Hgs as ⟨#Hkp, Hglob, Hbp, HR⟩
  wp_pures
  wp_bind (gryff_dist.deploymentLit GryffCfg.cfgD)
  iapply gryff_dist.wp_deploymentLit
  iintro %v #Hrepr
  wp_apply wp_Replica γ i v hi $$ [Hsh Hglob Hbp HR Htok]
  · iframe Hrepr Hsh Hglob Hbp HR Htok
    ipureintro; exact hb
  ipureintro; rfl

end good

include hT in
/-- **The orchestrator's machine on a malformed deployment** (see the file header). -/
theorem wp_orchProg_bad [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (wp_Orch : Orch.specBad (GF := GF) (hG := hG))
    (d : gryff_dist.Deployment) (hd : ¬ d.WF) :
    ⊢ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗ threadTok -∗
      WP (gryff_dist.orchProg d) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hgs -
  unfold gryff_dist.orchProg
  wp_apply (wp_boot hT) $$ Hgs as ⟨#Hkp, -⟩
  wp_pures
  wp_bind (gryff_dist.deploymentLit d)
  iapply gryff_dist.wp_deploymentLit
  iintro %v #Hrepr
  wp_apply wp_Orch v d hd $$ [Hrepr]
  · iframe #
  ipureintro; rfl

include hT in
/-- **Client `c`'s machine on a malformed deployment** (see the file header). -/
theorem wp_clientProg_bad [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (wp_Client : Client.specBad (GF := GF) (hG := hG))
    (d : gryff_dist.Deployment) (hd : ¬ d.WF) (c : Nat) :
    ⊢ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗ threadTok -∗
      WP (gryff_dist.clientProg d c) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hgs -
  unfold gryff_dist.clientProg
  wp_apply (wp_boot hT) $$ Hgs as ⟨#Hkp, -⟩
  wp_pures
  wp_bind (gryff_dist.deploymentLit d)
  iapply gryff_dist.wp_deploymentLit
  iintro %v #Hrepr
  wp_apply wp_Client v d (W64 c) (.inl hd) $$ [Hrepr]
  · iframe #
  ipureintro; rfl

include hT in
/-- **The master's machine on a malformed deployment** (see the file header). -/
theorem wp_masterProg_bad [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (wp_Master : Master.specBad (GF := GF) (hG := hG))
    (d : gryff_dist.Deployment) (hd : ¬ d.WF) :
    ⊢ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗ threadTok -∗
      WP (gryff_dist.masterProg d) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hgs -
  unfold gryff_dist.masterProg
  wp_apply (wp_boot hT) $$ Hgs as ⟨#Hkp, -⟩
  wp_pures
  wp_bind (gryff_dist.deploymentLit d)
  iapply gryff_dist.wp_deploymentLit
  iintro %v #Hrepr
  wp_apply wp_Master v d hd $$ [Hrepr]
  · iframe #
  ipureintro; rfl

include hT in
/-- **Replica `i`'s machine on a malformed deployment** (see the file header). -/
theorem wp_replicaProg_bad [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (wp_Replica : Replica.specBad (GF := GF) (hG := hG))
    (d : gryff_dist.Deployment) (hd : ¬ d.WF) (i : Nat) :
    ⊢ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗ threadTok -∗
      WP (gryff_dist.replicaProg d i) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hgs -
  unfold gryff_dist.replicaProg
  wp_apply (wp_boot hT) $$ Hgs as ⟨#Hkp, -⟩
  wp_pures
  wp_bind (gryff_dist.deploymentLit d)
  iapply gryff_dist.wp_deploymentLit
  iintro %v #Hrepr
  wp_apply wp_Replica v d (W64 i) (.inl hd) $$ [Hrepr]
  · iframe #
  ipureintro; rfl

end progs

end gryff.examples.gryffnet
end Perennial
