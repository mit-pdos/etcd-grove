/- Lean-first (no Rocq counterpart).

# swiftpaxos's machines' programs, from their shares

Every machine runs `swiftnet.initialize' #() ;; f(deploymentLit d, …)` (the statement file:
`orchProg`, `clientProg`, `masterProg`, `replicaProg`): `swiftnet`'s first initialization
(`BootLinked.lean`, `boot_swiftnet`, at `swiftnet`'s own package table `getIsPkgInit`, which returns
the machine's boot resources `bootRes`), the deployment's literal (`wp_deploymentLit`: a Go value
holding `d`), then the entry point.

* On a well-formed deployment (`d = SwCfg.cfgD`), from the machine's share of the start
  (`orchMach`, `clientMach`, `serverShare`) and its boot resources: `wp_orchProg`, `wp_clientProg`,
  `wp_masterProg`, `wp_replicaProg`, by the entry points' specs (`Spec/.../swiftnet/{Orch,Client,
  Master,Replica}.lean`, taken as hypotheses: the top level passes their linked forms).
* On a malformed one (`¬ d.WF`), from nothing: `wp_orchProg_bad`, `wp_clientProg_bad`,
  `wp_masterProg_bad`, `wp_replicaProg_bad`, by the entry points' `specBad`s (each calls `WellFormed`
  first and returns).

A linking module (it uses `boot_swiftnet`). The machine indexes (`machines_getElem?`) and the shares'
list (`swPs`, `swPs_split`) are here too: vr's `ProgsLinked.lean` (notes/vr-plain-plan.md) with
four machine kinds (notes/swiftpaxos-plain-plan.md §8, "B3c").
-/
module

public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.examples.swiftnet.BootLinked
public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.examples.swiftnet.PkgTable
public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.examples.swiftnet.DeploymentLit
public import SwiftPaxos.Spec.github_com.imdea_software.swiftpaxos.examples.swiftnet.TopLevelRobustness
public import SwiftPaxos.Spec.github_com.imdea_software.swiftpaxos.examples.swiftnet.Orch
public import SwiftPaxos.Spec.github_com.imdea_software.swiftpaxos.examples.swiftnet.Client
public import SwiftPaxos.Spec.github_com.imdea_software.swiftpaxos.examples.swiftnet.Master
public import SwiftPaxos.Spec.github_com.imdea_software.swiftpaxos.examples.swiftnet.Replica

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net Dsv

namespace swiftpaxos_dist

section machines
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

open github_com.imdea_software.swiftpaxos.examples in
/-- The orchestrator's program (`machines`' first). -/
abbrev orchProg (d : Deployment) : Expr :=
  swiftnet.initialize' #() ;; (@! swiftnet.Orch) (deploymentLit d)

open github_com.imdea_software.swiftpaxos.examples in
/-- Client `c`'s program (`machines`'). -/
abbrev clientProg (d : Deployment) (c : Nat) : Expr :=
  swiftnet.initialize' #() ;; (@! swiftnet.Client) (deploymentLit d) #(W64 c)

open github_com.imdea_software.swiftpaxos.examples in
/-- The master's program (`machines`'). -/
abbrev masterProg (d : Deployment) : Expr :=
  swiftnet.initialize' #() ;; (@! swiftnet.Master) (deploymentLit d)

open github_com.imdea_software.swiftpaxos.examples in
/-- Replica `i`'s program (`machines`'). -/
abbrev replicaProg (d : Deployment) (i : Nat) : Expr :=
  swiftnet.initialize' #() ;; (@! swiftnet.Replica) (deploymentLit d) #(W64 i)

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

end swiftpaxos_dist

namespace github_com.imdea_software.swiftpaxos.examples.swiftnet

open EtcdGrove github_com.mit_pdos.etcd_grove.examples.lib.remote github_com.imdea_software.swiftpaxos

attribute [local instance] netShaExts netShaExtsSemantics netShaExtsInterp netShaExts_hasReflect netShaExts_hasClock
  GooseGlobalGS.gooseInvGS netShaExts_has netShaExts_hasSha256

/-! ## The machines' shares -/

section shares
variable [GoGlobalContext] [G : GooseGlobalGS .hasLC netDistGF]
variable [SwiftNetPkgState netDistGF] [RpcHttpAddr netDistGF] [SwCfg] [ρ : RemoteGS]

/-- The orchestrator's share: `Orch.spec`'s precondition but its package's fact and the
deployment's value. -/
def orchMach (γ : SwiftNames netDistGF) (γk : GName) (γp : PendNames) : IProp netDistGF :=
  iprop(conf.writer γ ∗ common γ ∗
    ([∗list] a ∈ clientAddrs, remoteAddr (Gg := G) (cnode.swRK (G := G) γk) a) ∗
    mapCtx (Gg := G) (I := KIn) ∗
    pendCtx (Gg := G) (cnode.swRK (G := G) γk) (swS0 (GF := netDistGF)) γp ∗
    pendLib (Gg := G) (swS0 (GF := netDistGF)) γp (swS0 (GF := netDistGF)).M.init ∗
    [∗list] a ∈ clientAddrs, budUnits (Gg := G) a 24)

/-- What every client machine shares (persistent): the link invariant, remote's protocols of the
serve addresses and remote's map of operations. -/
def clientPers (γ : SwiftNames netDistGF) (γk : GName) : IProp netDistGF :=
  iprop(cnode.linkInv (G := G) γ γk ∗
    ([∗list] a ∈ clientAddrs, remoteAddr (Gg := G) (cnode.swRK (G := G) γk) a) ∗
    mapCtx (Gg := G) (I := KIn))

instance clientPers_persistent (γ : SwiftNames netDistGF) (γk : GName) :
    Persistent (clientPers (G := G) γ γk) := by
  unfold clientPers; infer_instance

/-- Client machine `c`'s share: its node share and `clientPers`. -/
def clientMach (γ : SwiftNames netDistGF) (γk : GName) (c : Nat) : IProp netDistGF :=
  iprop(clientNodeShare γ c ∗ clientPers (G := G) γ γk)

/-- Machine `i`'s share (`swiftpaxos_dist.machines`' order: the orchestrator, the clients, then
server `k` at `1 + nc + k`, the master (`k = 0`) and the replicas). -/
def swPs (γ : SwiftNames netDistGF) (γk : GName) (γp : PendNames) (nc : Nat) :
    Nat → IProp netDistGF := fun i =>
  if i = 0 then orchMach (G := G) γ γk γp
  else if i ≤ nc then clientMach (G := G) γ γk (i - 1)
  else serverShare γ (i - 1 - nc)

end shares

section split
variable [GoGlobalContext] [G : GooseGlobalGS .hasLC netDistGF]

theorem bigSepL_range_map {A : Type _} (n : Nat) (f : Nat → A) (Φ : Nat → IProp netDistGF)
    (Ψ : Nat → A → IProp netDistGF) (h : ∀ k, k < n → Φ k ⊢ Ψ k (f k)) :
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
theorem bigSepL_sep_pers {A : Type _} (l : List A) (Φ : Nat → A → IProp netDistGF)
    (P : IProp netDistGF) [Persistent P] :
    P ∗ ([∗list] k ↦ x ∈ l, Φ k x) ⊢ [∗list] k ↦ x ∈ l, (Φ k x ∗ P) := by
  iintro ⟨#HP, H⟩
  iapply BigSepL.bigSepL_sep_eqv.2
  iframe H
  iapply (BigSepL.bigSepL_intro (P := iprop(□ P)) (fun _ _ _ => intuitionistically_elim))
  iexact HP

variable [SwiftNetPkgState netDistGF] [RpcHttpAddr netDistGF] [SwCfg] [ρ : RemoteGS]

/-- **The shares' list, by machine.** -/
theorem swPs_split [GoSemanticsFunctions] (γ : SwiftNames netDistGF) (γk : GName)
    (γp : PendNames) (σ : Nat → state) :
    orchMach (G := G) γ γk γp ∗ clientPers (G := G) γ γk ∗
      ([∗list] c ∈ List.range nClients, clientNodeShare γ c) ∗
      ([∗list] s ∈ List.range (nReplicas + 1), serverShare γ s) ⊢
      [∗list] i ↦ _m ∈ swiftpaxos_dist.machines SwCfg.cfgD σ,
        swPs (G := G) γ γk γp SwCfg.cfgD.clients.length i := by
  iintro ⟨Ho, #Hcp, Hcs, Hss⟩
  rw [swiftpaxos_dist.machines_eq, List.range_succ_eq_map]
  iapply BigSepL.bigSepL_cons.2
  isplitl [Ho]
  · simp only [swPs, ↓reduceIte]; iexact Ho
  iapply BigSepL.bigSepL_append.2
  ihave Hcs := bigSepL_sep_pers _ (fun _ c => clientNodeShare γ c) (clientPers (G := G) γ γk)
    $$ [$Hcp $Hcs]
  isplitl [Hcs]
  · iapply (bigSepL_range_map SwCfg.cfgD.clients.length _
      (fun c => iprop(clientNodeShare γ c ∗ clientPers (G := G) γ γk))
      (fun k _ => swPs (G := G) γ γk γp SwCfg.cfgD.clients.length (k + 1)) (fun k hk => by
        show iprop(clientNodeShare γ k ∗ clientPers (G := G) γ γk) ⊢
          swPs (G := G) γ γk γp SwCfg.cfgD.clients.length (k + 1)
        unfold swPs
        rw [if_neg (by omega), if_pos (by omega), show k + 1 - 1 = k by omega]
        exact .rfl)) $$ Hcs
  · rw [List.length_map, List.length_range]
    icases BigSepL.bigSepL_cons.1 $$ Hss with ⟨Hm, Hrs⟩
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hm]
    · unfold swPs
      rw [if_neg (by omega), if_neg (by omega),
        show 0 + SwCfg.cfgD.clients.length + 1 - 1 - SwCfg.cfgD.clients.length = 0 by omega]
      iexact Hm
    · rw [BigSepL.bigSepL_map]
      iapply (bigSepL_range_map SwCfg.cfgD.replicas.length _ (fun k => serverShare γ (k + 1))
        (fun k _ => swPs (G := G) γ γk γp SwCfg.cfgD.clients.length
          (k + 1 + SwCfg.cfgD.clients.length + 1))
        (fun k hk => by
          show serverShare γ (k + 1) ⊢
            swPs (G := G) γ γk γp SwCfg.cfgD.clients.length (k + 1 + SwCfg.cfgD.clients.length + 1)
          unfold swPs
          rw [if_neg (by omega), if_neg (by omega),
            show k + 1 + SwCfg.cfgD.clients.length + 1 - 1 - SwCfg.cfgD.clients.length = k + 1
              by omega])) $$ Hrs

end split

/-! ## The programs -/

section progs
variable [go_gctx : GoGlobalContext]
variable [hG : HeapGS HasLC.hasLC netDistGF] [sem : go.Semantics] [SwiftNetPkgState netDistGF]
variable [examples.swiftnet.Assumptions] [net.Assumptions] [net.rpc.Assumptions] [log.Assumptions]
  [net.http.Assumptions] [client.Assumptions]
variable [RpcHttpAddr netDistGF] [H : RpcHttpHyp netDistGF] [RpcFirstInit (GF := netDistGF)]

local notation "swiftnetPkg" => pkg_id.github_com.imdea_software.swiftpaxos.examples.swiftnet

theorem bootG_own : BootG (getIsPkgInit (GF := netDistGF)) := by
  constructor <;> rfl

/-- The machine's boot (`boot_swiftnet` at `swiftnet`'s package table), from its empty package
state. -/
theorem wp_boot [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (Hfips : crypto.fips140.godebugFips140 = go!"" ∨ crypto.fips140.godebugFips140 = go!"off") :
    {{ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ }}
      (App (Val examples.swiftnet.initialize') (Val #()))
    {{ RET #(); isPkgInit (PROP := IProp netDistGF) swiftnetPkg ∗ bootRes }} := by
  iintro %Φ Hgs HΦ
  ihave Hown := ownInitializing_of_empty (gOff bootS1 (getIsPkgInit (GF := netDistGF))) $$ Hgs
  iapply (boot_swiftnet bootG_own Hfips) $$ Hown
  inext
  iintro ⟨-, #Hkp, HR⟩
  iapply HΦ
  iframe Hkp HR

/-- A client machine's boot resources, from its boot. -/
theorem bootRes_client (hrb : receiptBound netDistGF ≤ 2 ^ 64) :
    bootRes ⊢ client.ghostFresh ∗ cnode.codecFresh ∗ cnode.cliBoot ∗
      globalAddr swift.useFastAckPool ↦ false := by
  unfold bootRes rpcBootRes
  iintro ⟨Hfr, Hmg, Hmu, Hcu, #Hse, -, -, #Hde, -⟩
  unfold swift.mutGlobalsInit
  icases Hmg with ⟨-, Hp, -⟩
  iframe Hfr Hp
  unfold cnode.codecFresh cnode.cliBoot
  iframe Hmu Hcu Hde
  iunfold net.rpc.srvEnv at Hse
  icases Hse with ⟨#Hce, -⟩
  iframe Hce
  ipureintro; exact hrb

/-- Server `i`'s boot resources, from its boot and its main thread's token. -/
theorem bootRes_server (i : Nat)
    (hb : threadBound netDistGF ≤ 2 ^ 31 ∧ receiptBound netDistGF ≤ 2 ^ 64) :
    bootRes ∗ threadTok ⊢ srvBoot i := by
  unfold bootRes rpcBootRes srvBoot
  iintro ⟨⟨Hfr, Hmg, Hmu, Hcu, #Hse, Hmux, Hds, #Hde, -⟩, Htok⟩
  iframe Hmux Hds Hse Htok
  unfold cnode.codecFresh cnode.cliBoot
  iframe Hmu Hcu Hde
  iunfold net.rpc.srvEnv at Hse
  icases Hse with ⟨#Hce, -⟩
  iframe Hce
  isplitr
  · ipureintro; exact hb.2
  isplitr
  · ipureintro; exact hb.1
  split
  · itrivial
  · iframe Hfr
    iapply swift.mutGlobalsInit_mutGlobals $$ Hmg

section good
variable [SwCfg]

/-- **The orchestrator's machine** (see the file header). -/
theorem wp_orchProg [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [ρ : RemoteGS] (Hfips : crypto.fips140.godebugFips140 = go!"" ∨ crypto.fips140.godebugFips140 = go!"off")
    (wp_Orch : examples.swiftnet.Orch.spec (hG := hG))
    (γ : SwiftNames netDistGF) (γk : GName) (γp : PendNames)
    (hrb : receiptBound netDistGF ≤ 2 ^ 63) :
    ⊢ orchMach (G := hG.goose_globalGS) γ γk γp -∗
      ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗ threadTok -∗
      WP (swiftpaxos_dist.orchProg SwCfg.cfgD) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hsh Hgs -
  unfold swiftpaxos_dist.orchProg
  wp_apply (wp_boot Hfips) $$ Hgs as ⟨#Hkp, -⟩
  wp_pures
  wp_bind (swiftpaxos_dist.deploymentLit SwCfg.cfgD)
  iapply swiftpaxos_dist.wp_deploymentLit
  iintro %v #Hrepr
  wp_apply wp_Orch γ γk γp v hrb $$ [Hsh]
  · iframe Hrepr
    iunfold orchMach at Hsh
    iexact Hsh
  ipureintro; rfl

/-- **Client `c`'s machine** (see the file header). -/
theorem wp_clientProg [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [ρ : RemoteGS] (Hfips : crypto.fips140.godebugFips140 = go!"" ∨ crypto.fips140.godebugFips140 = go!"off")
    (wp_Client : examples.swiftnet.Client.spec (hG := hG))
    (γ : SwiftNames netDistGF) (γk : GName) (c : Nat) (hc : c < nClients)
    (hrb : receiptBound netDistGF ≤ 2 ^ 64) :
    ⊢ clientMach (G := hG.goose_globalGS) γ γk c -∗
      ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗ threadTok -∗
      WP (swiftpaxos_dist.clientProg SwCfg.cfgD c) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hsh Hgs -
  unfold swiftpaxos_dist.clientProg
  wp_apply (wp_boot Hfips) $$ Hgs as ⟨#Hkp, HR⟩
  ihave ⟨Hfr, Hcf, #Hcb, Hpool⟩ := bootRes_client hrb $$ HR
  ipersist Hpool
  wp_pures
  wp_bind (swiftpaxos_dist.deploymentLit SwCfg.cfgD)
  iapply swiftpaxos_dist.wp_deploymentLit
  iintro %v #Hrepr
  iunfold clientMach at Hsh
  iunfold clientPers at Hsh
  icases Hsh with ⟨Hns, #Hli, #Hra, #Hmap⟩
  ihave #Hrc : remoteAddr (Gg := hG.goose_globalGS) (cnode.swRK (G := hG.goose_globalGS) γk)
      (clientAddrs.getD c go!"") $$ []
  · have hlen : c < clientAddrs.length := by
      simpa [clientAddrs, swiftpaxos_dist.Deployment.serveAddrs] using hc
    iapply BigSepL.bigSepL_lookup (i := c)
      (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]; rfl) $$ Hra
  wp_apply wp_Client γ γk c v hc $$ [Hns Hfr Hcf] as %hF
  · iframe Hrepr
    unfold cnode.clientRes
    iframe Hns Hfr Hcf
    iframe #
  exact hF.elim

/-- **The master's machine** (see the file header). -/
theorem wp_masterProg [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (Hfips : crypto.fips140.godebugFips140 = go!"" ∨ crypto.fips140.godebugFips140 = go!"off")
    (wp_Master : examples.swiftnet.Master.spec (hG := hG))
    (γ : SwiftNames netDistGF)
    (hb : threadBound netDistGF ≤ 2 ^ 31 ∧ receiptBound netDistGF ≤ 2 ^ 64) :
    ⊢ serverShare (G := hG.goose_globalGS) γ 0 -∗
      ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗ threadTok -∗
      WP (swiftpaxos_dist.masterProg SwCfg.cfgD) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hsh Hgs Htok
  unfold swiftpaxos_dist.masterProg
  wp_apply (wp_boot Hfips) $$ Hgs as ⟨#Hkp, HR⟩
  ihave HB := bootRes_server 0 hb $$ [$HR $Htok]
  wp_pures
  wp_bind (swiftpaxos_dist.deploymentLit SwCfg.cfgD)
  iapply swiftpaxos_dist.wp_deploymentLit
  iintro %v #Hrepr
  wp_apply wp_Master γ v $$ [Hsh HB]
  · iframe Hrepr
    unfold serverRes
    iframe Hsh HB
  ipureintro; rfl

/-- **Replica `i`'s machine** (see the file header). -/
theorem wp_replicaProg [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (Hfips : crypto.fips140.godebugFips140 = go!"" ∨ crypto.fips140.godebugFips140 = go!"off")
    (wp_Replica : examples.swiftnet.Replica.spec (hG := hG))
    (γ : SwiftNames netDistGF) (i : Nat) (hi : i < nReplicas)
    (hb : threadBound netDistGF ≤ 2 ^ 31 ∧ receiptBound netDistGF ≤ 2 ^ 64) :
    ⊢ serverShare (G := hG.goose_globalGS) γ (i + 1) -∗
      ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗ threadTok -∗
      WP (swiftpaxos_dist.replicaProg SwCfg.cfgD i) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hsh Hgs Htok
  unfold swiftpaxos_dist.replicaProg
  wp_apply (wp_boot Hfips) $$ Hgs as ⟨#Hkp, HR⟩
  ihave HB := bootRes_server (i + 1) hb $$ [$HR $Htok]
  wp_pures
  wp_bind (swiftpaxos_dist.deploymentLit SwCfg.cfgD)
  iapply swiftpaxos_dist.wp_deploymentLit
  iintro %v #Hrepr
  wp_apply wp_Replica γ i v hi $$ [Hsh HB] as %hF
  · iframe Hrepr
    unfold serverRes
    iframe Hsh HB
  exact hF.elim

end good

/-- **The orchestrator's machine on a malformed deployment** (see the file header). -/
theorem wp_orchProg_bad [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (Hfips : crypto.fips140.godebugFips140 = go!"" ∨ crypto.fips140.godebugFips140 = go!"off")
    (wp_Orch : examples.swiftnet.Orch.specBad (hG := hG))
    (d : swiftpaxos_dist.Deployment) (hd : ¬ d.WF) :
    ⊢ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗ threadTok -∗
      WP (swiftpaxos_dist.orchProg d) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hgs -
  unfold swiftpaxos_dist.orchProg
  wp_apply (wp_boot Hfips) $$ Hgs as ⟨#Hkp, -⟩
  wp_pures
  wp_bind (swiftpaxos_dist.deploymentLit d)
  iapply swiftpaxos_dist.wp_deploymentLit
  iintro %v #Hrepr
  wp_apply wp_Orch v d hd $$ [Hrepr]
  · iframe #
  ipureintro; rfl

/-- **Client `c`'s machine on a malformed deployment** (see the file header). -/
theorem wp_clientProg_bad [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (Hfips : crypto.fips140.godebugFips140 = go!"" ∨ crypto.fips140.godebugFips140 = go!"off")
    (wp_Client : examples.swiftnet.Client.specBad (hG := hG))
    (d : swiftpaxos_dist.Deployment) (hd : ¬ d.WF) (c : Nat) :
    ⊢ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗ threadTok -∗
      WP (swiftpaxos_dist.clientProg d c) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hgs -
  unfold swiftpaxos_dist.clientProg
  wp_apply (wp_boot Hfips) $$ Hgs as ⟨#Hkp, -⟩
  wp_pures
  wp_bind (swiftpaxos_dist.deploymentLit d)
  iapply swiftpaxos_dist.wp_deploymentLit
  iintro %v #Hrepr
  wp_apply wp_Client v d (W64 c) (.inl hd) $$ [Hrepr]
  · iframe #
  ipureintro; rfl

/-- **The master's machine on a malformed deployment** (see the file header). -/
theorem wp_masterProg_bad [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (Hfips : crypto.fips140.godebugFips140 = go!"" ∨ crypto.fips140.godebugFips140 = go!"off")
    (wp_Master : examples.swiftnet.Master.specBad (hG := hG))
    (d : swiftpaxos_dist.Deployment) (hd : ¬ d.WF) :
    ⊢ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗ threadTok -∗
      WP (swiftpaxos_dist.masterProg d) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hgs -
  unfold swiftpaxos_dist.masterProg
  wp_apply (wp_boot Hfips) $$ Hgs as ⟨#Hkp, -⟩
  wp_pures
  wp_bind (swiftpaxos_dist.deploymentLit d)
  iapply swiftpaxos_dist.wp_deploymentLit
  iintro %v #Hrepr
  wp_apply wp_Master v d hd $$ [Hrepr]
  · iframe #
  ipureintro; rfl

/-- **Replica `i`'s machine on a malformed deployment** (see the file header). -/
theorem wp_replicaProg_bad [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (Hfips : crypto.fips140.godebugFips140 = go!"" ∨ crypto.fips140.godebugFips140 = go!"off")
    (wp_Replica : examples.swiftnet.Replica.specBad (hG := hG))
    (d : swiftpaxos_dist.Deployment) (hd : ¬ d.WF) (i : Nat) :
    ⊢ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗ threadTok -∗
      WP (swiftpaxos_dist.replicaProg d i) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hgs -
  unfold swiftpaxos_dist.replicaProg
  wp_apply (wp_boot Hfips) $$ Hgs as ⟨#Hkp, -⟩
  wp_pures
  wp_bind (swiftpaxos_dist.deploymentLit d)
  iapply swiftpaxos_dist.wp_deploymentLit
  iintro %v #Hrepr
  wp_apply wp_Replica v d (W64 i) (.inl hd) $$ [Hrepr]
  · iframe #
  ipureintro; rfl

end progs

end github_com.imdea_software.swiftpaxos.examples.swiftnet
end Perennial
