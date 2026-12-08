/- Lean-first (no Rocq counterpart).

The machines' programs (`epaxos_dist.machines`, the statement's file) and their proofs, from the entry
points' specs (`Spec/.../epaxosnet/{Orch,Client,Master,Replica}.lean`, hypotheses here, the links'
theorems at the top level), as vr's and swiftpaxos's `ProgsLinked.lean`:

* the four programs (`orchProg`, `clientProg`, `masterProg`, `replicaProg`), `machines_eq` (`rfl`) and
  `machines_getElem?` (machine `i` is one of the four kinds);
* the machines' shares of the start (`orchMach`, `clientPers`, `serverRes`), `epPs` (machine `i`'s, in
  `machines`' order) and `epPs_split` (the start's resources give them all);
* each machine's boot (`wp_boot`: `epaxosnet`'s first initialization, `boot_epaxosnet` at its package
  table, giving the machine's net/rpc boot resources), then its entry point on the deployment's Go
  value (`wp_deploymentLit`): on the well-formed deployment (`EpCfg`) from its share, on a malformed
  one from nothing (`wp_*Prog_bad`).
-/
module

public import Epaxos.Proof.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.BootLinked
public import Epaxos.Proof.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.PkgTable
public import Epaxos.Proof.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.DeploymentLit
public import Epaxos.Spec.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.TopLevelRobustness
public import Epaxos.Spec.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.Orch
public import Epaxos.Spec.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.Client
public import Epaxos.Spec.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.Master
public import Epaxos.Spec.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.Replica

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
variable [Perennial.github_com.imdea_software.swiftpaxos_epaxos.model.EpN]

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace epaxos_dist

section machines
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

open github_com.imdea_software.swiftpaxos_epaxos.examples in
/-- The orchestrator's program (`machines`' first). -/
abbrev orchProg (d : Deployment) : Expr :=
  epaxosnet.initialize' #() ;; (@! epaxosnet.Orch) (deploymentLit d)

open github_com.imdea_software.swiftpaxos_epaxos.examples in
/-- Client `c`'s program (`machines`'). -/
abbrev clientProg (d : Deployment) (c : Nat) : Expr :=
  epaxosnet.initialize' #() ;; (@! epaxosnet.Client) (deploymentLit d) #(W64 c)

open github_com.imdea_software.swiftpaxos_epaxos.examples in
/-- The master's program (`machines`'). -/
abbrev masterProg (d : Deployment) : Expr :=
  epaxosnet.initialize' #() ;; (@! epaxosnet.Master) (deploymentLit d)

open github_com.imdea_software.swiftpaxos_epaxos.examples in
/-- Replica `i`'s program (`machines`'). -/
abbrev replicaProg (d : Deployment) (i : Nat) : Expr :=
  epaxosnet.initialize' #() ;; (@! epaxosnet.Replica) (deploymentLit d) #(W64 i)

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

end epaxos_dist

namespace github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet

open EtcdGrove EtcdGrove.linkv github_com.mit_pdos.etcd_grove.examples.lib.remote
  github_com.imdea_software.swiftpaxos_epaxos github_com.imdea_software.swiftpaxos_epaxos.kvs

attribute [local instance] netExts netExtsSemantics netExtsInterp netExts_hasNet netExts_hasReflect netExts_hasClock
  GooseGlobalGS.gooseInvGS

/-! ## The machines' shares -/

section shares
variable [GoGlobalContext] {GF : BundledGFunctors} [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS]
variable [RpcHttpAddr GF] [EpCfg] [ρ : RemoteGS]

/-- The orchestrator's share: `Orch.spec`'s precondition but its package's fact and the deployment's
value. -/
def orchMach (γ : EpNames) (γp : PendNames) : IProp GF :=
  iprop(([∗list] a ∈ clientAddrs, remoteAddr (Gg := G) (epR γ) a) ∗
    mapCtx (Gg := G) (I := EIn) ∗
    pendCtx (Gg := G) (epR γ) (epS0 (GF := GF)) γp ∗
    pendLib (Gg := G) (epS0 (GF := GF)) γp (epS0 (GF := GF)).M.init ∗
    [∗list] a ∈ clientAddrs, budUnits (Gg := G) a 6)

/-- What every client machine has (persistent): the replicas' shared facts, remote's protocols of the
serve addresses and remote's map of inputs. -/
def clientPers (γ : EpNames) : IProp GF :=
  iprop(clientInvs γ ∗ ([∗list] a ∈ clientAddrs, remoteAddr (Gg := G) (epR γ) a) ∗
    mapCtx (Gg := G) (I := EIn))

instance clientPers_persistent (γ : EpNames) : Persistent (clientPers (G := G) γ) := by
  unfold clientPers; infer_instance

/-- Server `k`'s share (`serverRes`, over the global ghost state only): the rpc world's services and
the master's (`k = 1`) or replica node `k`'s machine resources. -/
def srvShare (γ : EpNames) (W : net.rpc.RpcWorld GF) (k : Nat) : IProp GF :=
  iprop(⌜W.SS = rpcSS γ⌝ ∗ if k = 1 then masterRes γ W else replicaRes γ W k)

/-- Machine `i`'s share (`epaxos_dist.machines`' order: the orchestrator, the clients, then server
`k` at `nc + k`: the master (`k = 1`) and the replica nodes `k = 2 .. 6`). -/
def epPs (γ : EpNames) (γp : PendNames) (W : net.rpc.RpcWorld GF) (nc : Nat) : Nat → IProp GF :=
  fun i =>
    if i = 0 then orchMach (G := G) γ γp
    else if i ≤ nc then clientPers (G := G) γ
    else srvShare (G := G) γ W (i - nc)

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

variable [π : NetProtoGS] [RpcHttpAddr GF] [EpCfg] [ρ : RemoteGS]

/-- The replica nodes as the machines' order has them: `k + 2` for replica `k < N`. -/
theorem replicaNodes_eq : replicaNodes = (List.range model.nR).map (fun k => k + 2) := rfl

/-- **The shares' list, by machine.** -/
theorem epPs_split [GoSemanticsFunctions] (γ : EpNames) (γp : PendNames) (W : net.rpc.RpcWorld GF)
    (σ : Nat → state) (HW : W.SS = rpcSS γ) :
    orchMach (G := G) γ γp ∗ clientPers (G := G) γ ∗ masterRes γ W ∗
      ([∗list] k ∈ replicaNodes, replicaRes γ W k) ⊢
      [∗list] i ↦ _m ∈ epaxos_dist.machines EpCfg.cfgD σ,
        epPs (G := G) γ γp W EpCfg.cfgD.clients.length i := by
  iintro ⟨Ho, #Hcp, Hm, Hrs⟩
  rw [epaxos_dist.machines_eq, cfg_nr]
  iapply BigSepL.bigSepL_cons.2
  isplitl [Ho]
  · simp only [epPs, ↓reduceIte]; iexact Ho
  iapply BigSepL.bigSepL_append.2
  isplitr [Hm Hrs]
  · iapply (bigSepL_range_map EpCfg.cfgD.clients.length _ (fun _ => clientPers (G := G) γ)
      (fun k _ => epPs (G := G) γ γp W EpCfg.cfgD.clients.length (k + 1)) (fun k hk => by
        show clientPers (G := G) γ ⊢ epPs (G := G) γ γp W EpCfg.cfgD.clients.length (k + 1)
        unfold epPs
        rw [if_neg (by omega), if_pos (by omega)])) $$ []
    iapply (BigSepL.bigSepL_intro (P := iprop(□ clientPers (G := G) γ))
      (fun _ _ _ => intuitionistically_elim))
    iexact Hcp
  · rw [List.length_map, List.length_range]
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hm]
    · unfold epPs
      rw [if_neg (by omega), if_neg (by omega),
        show 0 + EpCfg.cfgD.clients.length + 1 - EpCfg.cfgD.clients.length = 1 by omega]
      unfold srvShare
      rw [if_pos rfl]
      iframe Hm
      ipureintro; exact HW
    · rw [replicaNodes_eq, BigSepL.bigSepL_map]
      iapply (bigSepL_range_map model.nR _ (fun k => replicaRes γ W (k + 2))
        (fun k _ => epPs (G := G) γ γp W EpCfg.cfgD.clients.length
          (k + 1 + EpCfg.cfgD.clients.length + 1))
        (fun k hk => by
          show replicaRes γ W (k + 2) ⊢
            epPs (G := G) γ γp W EpCfg.cfgD.clients.length (k + 1 + EpCfg.cfgD.clients.length + 1)
          unfold epPs
          rw [if_neg (by omega), if_neg (by omega),
            show k + 1 + EpCfg.cfgD.clients.length + 1 - EpCfg.cfgD.clients.length = k + 2 by omega]
          unfold srvShare
          rw [if_neg (by omega)]
          iintro H
          iframe H
          ipureintro; exact HW)) $$ Hrs

end split

/-! ## The programs -/

section progs
variable [go_gctx : GoGlobalContext] {GF : BundledGFunctors}
variable [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics] [π : NetProtoGS]
variable [examples.epaxosnet.Assumptions] [net.rpc.Assumptions] [log.Assumptions]
  [net.http.Assumptions] [master.Assumptions] [epaxos.Assumptions]
variable [RpcFirstInit (GF := GF)]

local notation "epnetPkg" => pkg_id.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet

theorem bootG_own : BootG (getIsPkgInit (GF := GF)) := by
  constructor <;> rfl

/-- The machine's boot (`boot_epaxosnet` at `epaxosnet`'s package table), from its empty package
state. -/
theorem wp_boot [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    {{ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ }}
      (App (Val examples.epaxosnet.initialize') (Val #()))
    {{ RET #(); isPkgInit (PROP := IProp GF) epnetPkg ∗ rpcBootRes }} := by
  iintro %Φ Hgs HΦ
  ihave Hown := ownInitializing_of_empty (gOff bootS1 (getIsPkgInit (GF := GF))) $$ Hgs
  iapply (boot_epaxosnet bootG_own) $$ Hown
  inext
  iintro ⟨-, #Hkp, HR⟩
  iapply HΦ
  iframe Hkp HR

section good
variable [EpCfg]

/-- **The orchestrator's machine** (see the file header). -/
theorem wp_orchProg [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [ρ : RemoteGS] (wp_Orch : Orch.spec (GF := GF) (hG := hG))
    (γ : EpNames) (γp : PendNames) (hrb : receiptBound GF ≤ 2 ^ 63) :
    ⊢ orchMach (G := hG.goose_globalGS) γ γp -∗
      ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗ threadTok -∗
      WP (epaxos_dist.orchProg EpCfg.cfgD) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hsh Hgs -
  unfold epaxos_dist.orchProg
  wp_apply wp_boot $$ Hgs as ⟨#Hkp, -⟩
  wp_pures
  wp_bind (epaxos_dist.deploymentLit EpCfg.cfgD)
  iapply epaxos_dist.wp_deploymentLit
  iintro %v #Hrepr
  wp_apply wp_Orch γ γp v hrb $$ [Hsh]
  · iframe Hrepr
    iunfold orchMach at Hsh
    iexact Hsh
  ipureintro; rfl

/-- **Client `c`'s machine** (see the file header). -/
theorem wp_clientProg [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [ρ : RemoteGS] (wp_Client : Client.spec (GF := GF) (hG := hG))
    (γ : EpNames) (c : Nat) (hc : c < EpCfg.cfgD.clients.length) :
    ⊢ clientPers (G := hG.goose_globalGS) γ -∗
      ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗ threadTok -∗
      WP (epaxos_dist.clientProg EpCfg.cfgD c) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro #Hsh Hgs -
  unfold epaxos_dist.clientProg
  wp_apply wp_boot $$ Hgs as ⟨#Hkp, -⟩
  wp_pures
  wp_bind (epaxos_dist.deploymentLit EpCfg.cfgD)
  iapply epaxos_dist.wp_deploymentLit
  iintro %v #Hrepr
  iunfold clientPers at Hsh
  icases Hsh with ⟨#Hci, #Hra, #Hmap⟩
  ihave #Hrc : remoteAddr (Gg := hG.goose_globalGS) (epR γ) (clientAddrs.getD c []) $$ []
  · iapply BigSepL.bigSepL_lookup (i := c)
      (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]; rfl) $$ Hra
  wp_apply wp_Client γ c v hc $$ [] as %hF
  · iframe #
  exact hF.elim

/-- **The master's machine** (see the file header). -/
theorem wp_masterProg [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [RpcHttpAddr GF] [RpcHttpHyp GF] (wp_Master : Master.spec (GF := GF) (hG := hG))
    (γ : EpNames) (W : net.rpc.RpcWorld GF)
    (hb : threadBound GF ≤ 2 ^ 31 ∧ receiptBound GF ≤ 2 ^ 64) :
    ⊢ srvShare (G := hG.goose_globalGS) γ W 1 -∗
      ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗ threadTok -∗
      WP (epaxos_dist.masterProg EpCfg.cfgD) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hsh Hgs Htok
  unfold epaxos_dist.masterProg
  wp_apply wp_boot $$ Hgs as ⟨#Hkp, HR⟩
  iunfold rpcBootRes at HR
  icases HR with ⟨Hcf, #Henv, Hmux, Hds, #Hde, -⟩
  wp_pures
  wp_bind (epaxos_dist.deploymentLit EpCfg.cfgD)
  iapply epaxos_dist.wp_deploymentLit
  iintro %v #Hrepr
  wp_apply wp_Master γ W v $$ [Hsh Hcf Hmux Hds Htok]
  · iframe Hrepr Hcf Hmux Hds Htok Henv Hde
    isplitr [Hsh]
    · ipureintro; exact hb
    unfold serverRes
    iunfold srvShare at Hsh
    iexact Hsh
  ipureintro; rfl

/-- **Replica `i`'s machine** (see the file header). -/
theorem wp_replicaProg [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [RpcHttpAddr GF] [RpcHttpHyp GF]
    (wp_Replica : Replica.spec (GF := GF) (hG := hG))
    (γ : EpNames) (W : net.rpc.RpcWorld GF) (i : Nat) (hi : i < model.nR)
    (hb : threadBound GF ≤ 2 ^ 31 ∧ receiptBound GF ≤ 2 ^ 64) :
    ⊢ srvShare (G := hG.goose_globalGS) γ W (i + 2) -∗
      ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗ threadTok -∗
      WP (epaxos_dist.replicaProg EpCfg.cfgD i) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hsh Hgs Htok
  unfold epaxos_dist.replicaProg
  wp_apply wp_boot $$ Hgs as ⟨#Hkp, HR⟩
  iunfold rpcBootRes at HR
  icases HR with ⟨Hcf, #Henv, Hmux, Hds, #Hde, -⟩
  wp_pures
  wp_bind (epaxos_dist.deploymentLit EpCfg.cfgD)
  iapply epaxos_dist.wp_deploymentLit
  iintro %v #Hrepr
  wp_apply wp_Replica γ W i v hi $$ [Hsh Hcf Hmux Hds Htok]
  · iframe Hrepr Hcf Hmux Hds Htok Henv Hde
    isplitr [Hsh]
    · ipureintro; exact hb
    unfold serverRes
    iunfold srvShare at Hsh
    iexact Hsh
  ipureintro; rfl

end good

/-- **The orchestrator's machine on a malformed deployment** (see the file header). -/
theorem wp_orchProg_bad [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (wp_Orch : Orch.specBad (GF := GF) (hG := hG))
    (d : epaxos_dist.Deployment) (hd : ¬ d.WF) :
    ⊢ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗ threadTok -∗
      WP (epaxos_dist.orchProg d) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hgs -
  unfold epaxos_dist.orchProg
  wp_apply wp_boot $$ Hgs as ⟨#Hkp, -⟩
  wp_pures
  wp_bind (epaxos_dist.deploymentLit d)
  iapply epaxos_dist.wp_deploymentLit
  iintro %v #Hrepr
  wp_apply wp_Orch v d hd $$ [Hrepr]
  · iframe #
  ipureintro; rfl

/-- **Client `c`'s machine on a malformed deployment** (see the file header). -/
theorem wp_clientProg_bad [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (wp_Client : Client.specBad (GF := GF) (hG := hG))
    (d : epaxos_dist.Deployment) (hd : ¬ d.WF) (c : Nat) :
    ⊢ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗ threadTok -∗
      WP (epaxos_dist.clientProg d c) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hgs -
  unfold epaxos_dist.clientProg
  wp_apply wp_boot $$ Hgs as ⟨#Hkp, -⟩
  wp_pures
  wp_bind (epaxos_dist.deploymentLit d)
  iapply epaxos_dist.wp_deploymentLit
  iintro %v #Hrepr
  wp_apply wp_Client v d (W64 c) (.inl hd) $$ [Hrepr]
  · iframe #
  ipureintro; rfl

/-- **The master's machine on a malformed deployment** (see the file header). -/
theorem wp_masterProg_bad [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (wp_Master : Master.specBad (GF := GF) (hG := hG))
    (d : epaxos_dist.Deployment) (hd : ¬ d.WF) :
    ⊢ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗ threadTok -∗
      WP (epaxos_dist.masterProg d) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hgs -
  unfold epaxos_dist.masterProg
  wp_apply wp_boot $$ Hgs as ⟨#Hkp, -⟩
  wp_pures
  wp_bind (epaxos_dist.deploymentLit d)
  iapply epaxos_dist.wp_deploymentLit
  iintro %v #Hrepr
  wp_apply wp_Master v d hd $$ [Hrepr]
  · iframe #
  ipureintro; rfl

/-- **Replica `i`'s machine on a malformed deployment** (see the file header). -/
theorem wp_replicaProg_bad [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (wp_Replica : Replica.specBad (GF := GF) (hG := hG))
    (d : epaxos_dist.Deployment) (hd : ¬ d.WF) (i : Nat) :
    ⊢ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗ threadTok -∗
      WP (epaxos_dist.replicaProg d i) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hgs -
  unfold epaxos_dist.replicaProg
  wp_apply wp_boot $$ Hgs as ⟨#Hkp, -⟩
  wp_pures
  wp_bind (epaxos_dist.deploymentLit d)
  iapply epaxos_dist.wp_deploymentLit
  iintro %v #Hrepr
  wp_apply wp_Replica v d (W64 i) (.inl hd) $$ [Hrepr]
  · iframe #
  ipureintro; rfl

end progs

end github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet
end Perennial
