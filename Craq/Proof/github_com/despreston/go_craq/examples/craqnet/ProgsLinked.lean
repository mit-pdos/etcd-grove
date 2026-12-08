/- Lean-first (no Rocq counterpart).

**craq's four programs, linked** (vr's `ProgsLinked.lean`, adapted): each machine's program
(`craq_dist.machines`: `craqnet`'s initialization, then its entry point on the deployment as a Go
value) from the empty package state and the machine's thread token, over the boot
(`BootLinked.lean`: `boot_craqnet` at the program's table) and the entry points' specs (taken as
hypotheses: the `Link`'s `wp_*`). On the run's well-formed deployment (`DeployCfg`) each machine has
its share of the start (`orchShare`, `clientShare`, `coordShare`, `nodeShare`); on a malformed one
each program returns after its check (`*_bad`). Also the machines' list by machine
(`machines_getElem?`) and the shares' split (`craqPs_split`).
-/
module

public import Craq.Proof.github_com.despreston.go_craq.examples.craqnet.BootLinked
public import Craq.Proof.github_com.despreston.go_craq.examples.craqnet.PkgTable
public import Craq.Proof.github_com.despreston.go_craq.examples.craqnet.DeploymentLit
public import Craq.Spec.github_com.despreston.go_craq.examples.craqnet.Orch
public import Craq.Spec.github_com.despreston.go_craq.examples.craqnet.Client
public import Craq.Spec.github_com.despreston.go_craq.examples.craqnet.Coordinator
public import Craq.Spec.github_com.despreston.go_craq.examples.craqnet.Node

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace craq_dist

section machines
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

open github_com.despreston.go_craq.examples in
/-- The orchestrator's program (`machines`' first). -/
abbrev orchProg (d : Deployment) : Expr :=
  craqnet.initialize' #() ;; (@! craqnet.Orch) (deploymentLit d)

open github_com.despreston.go_craq.examples in
/-- Client `c`'s program. -/
abbrev clientProg (d : Deployment) (c : Nat) : Expr :=
  craqnet.initialize' #() ;; (@! craqnet.Client) (deploymentLit d) #(W64 c)

open github_com.despreston.go_craq.examples in
/-- The coordinator's program. -/
abbrev coordProg (d : Deployment) : Expr :=
  craqnet.initialize' #() ;; (@! craqnet.Coordinator) (deploymentLit d)

open github_com.despreston.go_craq.examples in
/-- Chain machine `i`'s program. -/
abbrev nodeProg (d : Deployment) (i : Nat) : Expr :=
  craqnet.initialize' #() ;; (@! craqnet.Node) (deploymentLit d) #(W64 i)

/-- `machines` in terms of the four programs (`rfl`). -/
theorem machines_eq (d : Deployment) (σ : Nat → state) :
    machines d σ = (orchProg d, σ 0) ::
      ((List.range d.clients.length).map (fun c => (clientProg d c, σ (1 + c))) ++
       (coordProg d, σ (1 + d.clients.length)) ::
       (List.range d.nodes.length).map (fun i => (nodeProg d i, σ (2 + d.clients.length + i)))) :=
  rfl

theorem getElem?_map_range {α : Type _} (n i : Nat) (f : Nat → α) (a : α)
    (h : ((List.range n).map f)[i]? = some a) : i < n ∧ a = f i := by
  rw [List.getElem?_map] at h
  by_cases hi : i < n
  · rw [List.getElem?_range hi] at h
    exact ⟨hi, (Option.some.inj h).symm⟩
  · rw [List.getElem?_eq_none (by simpa using hi)] at h
    cases h

/-- **Machine `i`**: the orchestrator, a client's, the coordinator's or a chain machine's. -/
theorem machines_getElem? (d : Deployment) (σ : Nat → state) (i : Nat) (m : Expr × state)
    (h : (machines d σ)[i]? = some m) :
    (i = 0 ∧ m = (orchProg d, σ 0)) ∨
    (∃ c, c < d.clients.length ∧ i = 1 + c ∧ m = (clientProg d c, σ (1 + c))) ∨
    (i = 1 + d.clients.length ∧ m = (coordProg d, σ (1 + d.clients.length))) ∨
    (∃ k, k < d.nodes.length ∧ i = 2 + d.clients.length + k ∧
      m = (nodeProg d k, σ (2 + d.clients.length + k))) := by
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
      by_cases he : i = d.clients.length
      · subst he
        left
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at h
        exact ⟨by omega, h.symm⟩
      · right
        obtain ⟨j, hj⟩ : ∃ j, i - d.clients.length = j + 1 := ⟨i - d.clients.length - 1, by omega⟩
        rw [hj, List.getElem?_cons_succ] at h
        obtain ⟨hk, rfl⟩ := getElem?_map_range _ _ _ _ h
        refine ⟨j, hk, by omega, ?_⟩
        congr 2 <;> omega

end machines

end craq_dist

namespace github_com.despreston.go_craq.examples.craqnet

open EtcdGrove github_com.mit_pdos.etcd_grove.examples.lib.remote github_com.despreston.go_craq

attribute [local instance] GooseGlobalGS.gooseInvGS

section shares
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext]
variable [dc : craq_dist.DeployCfg]
variable {GF : BundledGFunctors} [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS]

/-- The orchestrator's share (`Orch.spec`'s resources). -/
def orchShare [ρ : RemoteGS] (γ : CraqNames) (γp : PendNames) : IProp GF :=
  iprop(([∗list] a ∈ craq_dist.DeployCfg.cfgD.serveAddrs, remoteAddr (Gg := G) (kvR γ) a) ∗
      mapCtx (Gg := G) (I := KIn) ∗ pendCtx (Gg := G) (kvR γ) (kvS0 (GF := GF)) γp ∗
      pendLib (Gg := G) (kvS0 (GF := GF)) γp (kvS0 (GF := GF)).M.init ∗
      ([∗list] a ∈ craq_dist.DeployCfg.cfgD.cfgAddrs, addrProto (Gg := G) a confProto confProto) ∗
      [∗list] a ∈ craq_dist.DeployCfg.cfgD.serveAddrs, budUnits (Gg := G) a 18)

/-- Every client's share (persistent, the same for every client). -/
def clientShare [ρ : RemoteGS] (cfg : Cfg GF) : IProp GF :=
  iprop(craqCtx (G := G) cfg ∗
      ([∗list] a ∈ craq_dist.DeployCfg.cfgD.cfgAddrs, addrProto (Gg := G) a confProto confProto) ∗
      ([∗list] a ∈ craq_dist.DeployCfg.cfgD.serveAddrs, remoteAddr (Gg := G) (kvR cfg.γ) a) ∗
      mapCtx (Gg := G) (I := KIn))

instance clientShare_persistent [ρ : RemoteGS] (cfg : Cfg GF) : Persistent (clientShare (G := G) cfg) := by
  unfold clientShare; infer_instance

/-- The coordinator's share. -/
def coordShare (cfg : Cfg GF) : IProp GF := iprop(craqCtx (G := G) cfg ∗ coordRes (G := G) cfg)

/-- Chain machine `k`'s share, its node at `a` (`a` the chain's `k`th). -/
def nodeShare (cfg : Cfg GF) (a : GoString) : IProp GF :=
  iprop(craqCtx (G := G) cfg ∗
      ([∗list] x ∈ craq_dist.DeployCfg.cfgD.cfgAddrs, addrProto (Gg := G) x confProto confProto) ∗
      nodeRes (G := G) cfg a ∗ joinTicket (G := G) cfg.γ a)

/-- Machine `i`'s share (`craq_dist.machines`' order). -/
def craqPs [ρ : RemoteGS] (cfg : Cfg GF) (γp : PendNames) : Nat → IProp GF := fun i =>
  if i = 0 then orchShare cfg.γ γp
  else if i ≤ craq_dist.DeployCfg.cfgD.nc then clientShare cfg
  else if i = 1 + craq_dist.DeployCfg.cfgD.nc then coordShare cfg
  else nodeShare cfg (craq_dist.DeployCfg.cfgD.chain.getD (i - 2 - craq_dist.DeployCfg.cfgD.nc) [])

/-- Two lists of one length, indexwise. -/
theorem bigSepL_zip_mono {A B : Type _} : ∀ (l1 : List A) (l2 : List B) (Φ : Nat → A → IProp GF)
    (Ψ : Nat → B → IProp GF), l1.length = l2.length →
    (∀ k a b, l1[k]? = some a → l2[k]? = some b → Φ k a ⊢ Ψ k b) →
    ([∗list] k ↦ a ∈ l1, Φ k a) ⊢ [∗list] k ↦ b ∈ l2, Ψ k b
  | [], [], _, _, _, _ => BigSepL.bigSepL_nil.1.trans BigSepL.bigSepL_nil.2
  | [], _ :: _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, hl, _ => by simp at hl
  | a :: l1, b :: l2, Φ, Ψ, hl, h => by
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨H0, Hr⟩
    iapply BigSepL.bigSepL_cons.2
    isplitl [H0]
    · iapply (h 0 a b rfl rfl) $$ H0
    · iapply (bigSepL_zip_mono l1 l2 (fun k x => Φ (k + 1) x) (fun k y => Ψ (k + 1) y)
        (by simpa using hl) (fun k x y h1 h2 => h (k + 1) x y (by simpa using h1)
          (by simpa using h2))) $$ Hr

/-- **The shares' list, by machine.** -/
theorem craqPs_split [ρ : RemoteGS] [GoSemanticsFunctions] (cfg : Cfg GF) (γp : PendNames)
    (σ : Nat → state) :
    orchShare (G := G) cfg.γ γp ∗ clientShare (G := G) cfg ∗ coordShare (G := G) cfg ∗
      ([∗list] a ∈ craq_dist.DeployCfg.cfgD.chain, nodeShare (G := G) cfg a) ⊢
      [∗list] i ↦ _m ∈ craq_dist.machines craq_dist.DeployCfg.cfgD σ, craqPs (G := G) cfg γp i := by
  have hcl : ∀ (k : Nat) (x : Expr × state),
      ((List.range craq_dist.DeployCfg.cfgD.clients.length).map
        (fun c => (craq_dist.clientProg craq_dist.DeployCfg.cfgD c, σ (1 + c))))[k]? = some x →
      iprop(□ clientShare (G := G) cfg) ⊢ craqPs (G := G) cfg γp (k + 1) := by
    intro k x hk
    refine BI.intuitionistically_elim.trans ?_
    rw [List.getElem?_map] at hk
    have hk' : k < craq_dist.DeployCfg.cfgD.clients.length := by
      rcases Nat.lt_or_ge k craq_dist.DeployCfg.cfgD.clients.length with hc | hc
      · exact hc
      · rw [List.getElem?_eq_none (by simpa using hc)] at hk; simp at hk
    unfold craqPs
    rw [if_neg (by omega), if_pos (by simp only [craq_dist.Deployment.nc] <;> omega)]
  have hco : ∀ j, j = 1 + craq_dist.DeployCfg.cfgD.clients.length →
      coordShare (G := G) cfg ⊢ craqPs (G := G) cfg γp j := by
    intro j hj
    subst hj
    unfold craqPs
    rw [if_neg (by omega), if_neg (by simp only [craq_dist.Deployment.nc] <;> omega),
      if_pos (by simp only [craq_dist.Deployment.nc] <;> omega)]
  have hno : ∀ (k : Nat) (a : GoString) (j : Nat),
      craq_dist.DeployCfg.cfgD.chain[k]? = some a → j = k + 1 + 1 + craq_dist.DeployCfg.cfgD.clients.length →
      nodeShare (G := G) cfg a ⊢ craqPs (G := G) cfg γp j := by
    intro k a j ha hj
    subst hj
    unfold craqPs
    rw [if_neg (by omega), if_neg (by simp only [craq_dist.Deployment.nc] <;> omega),
      if_neg (by simp only [craq_dist.Deployment.nc] <;> omega),
      show k + 1 + 1 + craq_dist.DeployCfg.cfgD.clients.length - 2 -
        craq_dist.DeployCfg.cfgD.nc = k by simp only [craq_dist.Deployment.nc]; omega,
      List.getD_eq_getElem?_getD, ha]
    exact .rfl
  iintro ⟨Ho, #Hc, Hco, Hns⟩
  rw [craq_dist.machines_eq]
  iapply BigSepL.bigSepL_cons.2
  isplitl [Ho]
  · simp only [craqPs, ↓reduceIte]; iexact Ho
  iapply BigSepL.bigSepL_append.2
  isplitr [Hco Hns]
  · iapply (BigSepL.bigSepL_intro (P := iprop(□ clientShare (G := G) cfg)) hcl)
    imodintro
    iexact Hc
  · rw [List.length_map, List.length_range]
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hco]
    · iapply (hco _ (by simp <;> omega)) $$ Hco
    · iapply (bigSepL_zip_mono craq_dist.DeployCfg.cfgD.chain _ (fun _ a => nodeShare cfg a) _
        (by simp [craq_dist.Deployment.chain])
        (fun k a b ha _ => hno k a _ ha (by first | omega | (simp <;> omega)))) $$ Hns

end shares

section progs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem' : github_com.despreston.go_craq.examples.craqnet.Assumptions]
variable [store.Assumptions] [store.kv.Assumptions] [transport.Assumptions]
variable [transport.netrpc.Assumptions] [node.Assumptions] [coordinator.Assumptions]
variable [net.rpc.Assumptions] [log.Assumptions] [net.http.Assumptions] [π : NetProtoGS]
variable [Threads30 (GF := GF)]

theorem bootG_own : BootG (getIsPkgInit (GF := GF)) := by
  constructor <;> rfl

/-- `rpcEnv` from the boot's resources and the receipt bound. -/
theorem rpcEnv_of_boot (hrb : receiptBound GF ≤ 2 ^ 64) :
    rpcBootRes (hG := hG) ⊢ codecFresh ∗ muxOwner [] ∗ rpcEnv ∗ defaultSrvFresh ∗
      net.http.httpSrvEnv (GF := GF) := by
  iintro HR
  iunfold rpcBootRes at HR
  icases HR with ⟨Hcf, #Hse, #Hhe, #Hcon, Hmux, Hdsv, #Hsenv⟩
  iframe Hcf Hmux Hdsv Hsenv
  unfold rpcEnv
  isplitr
  · ipureintro; exact hrb
  iframe Hse Hhe Hcon

section good
variable [dc : craq_dist.DeployCfg]

/-- **The orchestrator's machine.** -/
theorem wp_orchProg [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [ρ : RemoteGS] (wp_Orch : Orch.spec (GF := GF) (hG := hG)) (γ : CraqNames)
    (γp : PendNames) (hrb : receiptBound GF ≤ 2 ^ 63) :
    ⊢ orchShare (G := hG.goose_globalGS) γ γp -∗ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗
      threadTok -∗
      WP (craq_dist.orchProg craq_dist.DeployCfg.cfgD) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hsh Hgs -
  unfold craq_dist.orchProg
  ihave Hown := ownInitializing_of_empty (gOff bootS1 (getIsPkgInit (GF := GF))) $$ Hgs
  wp_apply (boot_craqnet bootG_own) $$ Hown as ⟨-, #Hkp, -⟩
  wp_pures
  wp_bind (craq_dist.deploymentLit craq_dist.DeployCfg.cfgD)
  iapply craq_dist.wp_deploymentLit
  iintro %v #Hrepr
  iunfold orchShare at Hsh
  icases Hsh with ⟨#Hra, #Hmap, #Hpend, Hlib, #Hcp, Hbud⟩
  wp_apply wp_Orch γ γp v hrb $$ [Hlib Hbud]
  · iframe #
    iframe
  ipureintro; rfl

/-- **Client `c`'s machine.** -/
theorem wp_clientProg [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [ρ : RemoteGS] (wp_Client : Client.spec (GF := GF) (hG := hG))
    (cfg : Cfg GF) (hcfg : cfgOf cfg) (hrb : receiptBound GF ≤ 2 ^ 64) (c : Nat)
    (hc : c < craq_dist.DeployCfg.cfgD.nc) :
    ⊢ clientShare (G := hG.goose_globalGS) cfg -∗ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗
      threadTok -∗
      WP (craq_dist.clientProg craq_dist.DeployCfg.cfgD c) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro #Hsh Hgs -
  unfold craq_dist.clientProg
  ihave Hown := ownInitializing_of_empty (gOff bootS1 (getIsPkgInit (GF := GF))) $$ Hgs
  wp_apply (boot_craqnet bootG_own) $$ Hown as ⟨-, #Hkp, HR⟩
  ihave ⟨Hcf, -, #Hre, -, -⟩ := rpcEnv_of_boot hrb $$ HR
  wp_pures
  wp_bind (craq_dist.deploymentLit craq_dist.DeployCfg.cfgD)
  iapply craq_dist.wp_deploymentLit
  iintro %v #Hrepr
  iunfold clientShare at Hsh
  icases Hsh with ⟨#Hctx, #Hcp, #Hra, #Hmap⟩
  obtain ⟨ca, hca⟩ : ∃ ca, craq_dist.DeployCfg.cfgD.clients[c]? = some ca :=
    ⟨_, List.getElem?_eq_getElem hc⟩
  have hgc : (craq_dist.DeployCfg.cfgD.clients.map craq_dist.ClientAddrs.conf).getD c [] =
      ca.conf := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, hca]; rfl
  ihave #Hp := BigSepL.bigSepL_lookup (cfgAddrs_client _ c ca hca) $$ Hcp
  ihave #Hr := BigSepL.bigSepL_lookup (craq_dist.Deployment.serveAddrs_getD c hc) $$ Hra
  wp_apply wp_Client cfg c v hcfg hc $$ [Hcf] as %hF
  · iframe #
    iframe
    rw [hgc]
    iexact Hp
  exact hF.elim

/-- **The coordinator's machine.** -/
theorem wp_coordProg [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (wp_Coordinator : Coordinator.spec (GF := GF) (hG := hG))
    (cfg : Cfg GF) (hcfg : cfgOf cfg) (hrb : receiptBound GF ≤ 2 ^ 64)
    (htb : threadBound GF ≤ 2 ^ 31) :
    ⊢ coordShare (G := hG.goose_globalGS) cfg -∗ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗
      threadTok -∗
      WP (craq_dist.coordProg craq_dist.DeployCfg.cfgD) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hsh Hgs Htok
  unfold craq_dist.coordProg
  ihave Hown := ownInitializing_of_empty (gOff bootS1 (getIsPkgInit (GF := GF))) $$ Hgs
  wp_apply (boot_craqnet bootG_own) $$ Hown as ⟨-, #Hkp, HR⟩
  ihave ⟨Hcf, Hmux, #Hre, Hdsv, #Hsenv⟩ := rpcEnv_of_boot hrb $$ HR
  wp_pures
  wp_bind (craq_dist.deploymentLit craq_dist.DeployCfg.cfgD)
  iapply craq_dist.wp_deploymentLit
  iintro %v #Hrepr
  iunfold coordShare at Hsh
  icases Hsh with ⟨#Hctx, Hres⟩
  wp_apply wp_Coordinator cfg v htb hcfg $$ [Hcf Hmux Hdsv Hres Htok] as -
  · iframe #
    iframe
  ipureintro; rfl

/-- **Chain machine `k`'s.** -/
theorem wp_nodeProg [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (wp_Node : Node.spec (GF := GF) (hG := hG))
    (cfg : Cfg GF) (hcfg : cfgOf cfg) (hrb : receiptBound GF ≤ 2 ^ 64)
    (htb : threadBound GF ≤ 2 ^ 31) (k : Nat) (hk : k < craq_dist.DeployCfg.cfgD.nn) :
    ⊢ nodeShare (G := hG.goose_globalGS) cfg (craq_dist.DeployCfg.cfgD.chain.getD k []) -∗
      ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗ threadTok -∗
      WP (craq_dist.nodeProg craq_dist.DeployCfg.cfgD k) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hsh Hgs Htok
  unfold craq_dist.nodeProg
  ihave Hown := ownInitializing_of_empty (gOff bootS1 (getIsPkgInit (GF := GF))) $$ Hgs
  wp_apply (boot_craqnet bootG_own) $$ Hown as ⟨-, #Hkp, HR⟩
  ihave ⟨Hcf, Hmux, #Hre, Hdsv, #Hsenv⟩ := rpcEnv_of_boot hrb $$ HR
  wp_pures
  wp_bind (craq_dist.deploymentLit craq_dist.DeployCfg.cfgD)
  iapply craq_dist.wp_deploymentLit
  iintro %v #Hrepr
  iunfold nodeShare at Hsh
  icases Hsh with ⟨#Hctx, #Hcp, Hres, Htk⟩
  obtain ⟨na, hna⟩ : ∃ na, craq_dist.DeployCfg.cfgD.nodes[k]? = some na :=
    ⟨_, List.getElem?_eq_getElem hk⟩
  have hgc : (craq_dist.DeployCfg.cfgD.nodes.map craq_dist.NodeAddrs.conf).getD k [] = na.conf := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, hna]; rfl
  ihave #Hp := BigSepL.bigSepL_lookup (cfgAddrs_node _ k na hna) $$ Hcp
  wp_apply wp_Node cfg k v htb hcfg hk $$ [Hcf Hmux Hdsv Hres Htk Htok] as %hF
  · iframe #
    iframe
    rw [hgc]
    iexact Hp
  exact hF.elim

end good

/-- A program on a malformed deployment: its boot, then its entry point's `specBad`. -/
theorem wp_orchProg_bad [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (wp_Orch_bad : Orch.specBad (GF := GF) (hG := hG))
    (d : craq_dist.Deployment) (hd : ¬ d.WF) :
    ⊢ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗ threadTok -∗
      WP (craq_dist.orchProg d) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hgs -
  unfold craq_dist.orchProg
  ihave Hown := ownInitializing_of_empty (gOff bootS1 (getIsPkgInit (GF := GF))) $$ Hgs
  wp_apply (boot_craqnet bootG_own) $$ Hown as ⟨-, #Hkp, -⟩
  wp_pures
  wp_bind (craq_dist.deploymentLit d)
  iapply craq_dist.wp_deploymentLit
  iintro %v #Hrepr
  wp_apply wp_Orch_bad v d hd $$ []
  · iframe #
  ipureintro; rfl

theorem wp_clientProg_bad [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (wp_Client_bad : Client.specBad (GF := GF) (hG := hG))
    (d : craq_dist.Deployment) (hd : ¬ d.WF) (c : Nat) :
    ⊢ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗ threadTok -∗
      WP (craq_dist.clientProg d c) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hgs -
  unfold craq_dist.clientProg
  ihave Hown := ownInitializing_of_empty (gOff bootS1 (getIsPkgInit (GF := GF))) $$ Hgs
  wp_apply (boot_craqnet bootG_own) $$ Hown as ⟨-, #Hkp, -⟩
  wp_pures
  wp_bind (craq_dist.deploymentLit d)
  iapply craq_dist.wp_deploymentLit
  iintro %v #Hrepr
  wp_apply wp_Client_bad v d (W64 c) (Or.inl hd) $$ []
  · iframe #
  ipureintro; rfl

theorem wp_coordProg_bad [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (wp_Coordinator_bad : Coordinator.specBad (GF := GF) (hG := hG))
    (d : craq_dist.Deployment) (hd : ¬ d.WF) :
    ⊢ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗ threadTok -∗
      WP (craq_dist.coordProg d) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hgs -
  unfold craq_dist.coordProg
  ihave Hown := ownInitializing_of_empty (gOff bootS1 (getIsPkgInit (GF := GF))) $$ Hgs
  wp_apply (boot_craqnet bootG_own) $$ Hown as ⟨-, #Hkp, -⟩
  wp_pures
  wp_bind (craq_dist.deploymentLit d)
  iapply craq_dist.wp_deploymentLit
  iintro %v #Hrepr
  wp_apply wp_Coordinator_bad v d hd $$ []
  · iframe #
  ipureintro; rfl

theorem wp_nodeProg_bad [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (wp_Node_bad : Node.specBad (GF := GF) (hG := hG))
    (d : craq_dist.Deployment) (hd : ¬ d.WF) (k : Nat) :
    ⊢ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗ threadTok -∗
      WP (craq_dist.nodeProg d k) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hgs -
  unfold craq_dist.nodeProg
  ihave Hown := ownInitializing_of_empty (gOff bootS1 (getIsPkgInit (GF := GF))) $$ Hgs
  wp_apply (boot_craqnet bootG_own) $$ Hown as ⟨-, #Hkp, -⟩
  wp_pures
  wp_bind (craq_dist.deploymentLit d)
  iapply craq_dist.wp_deploymentLit
  iintro %v #Hrepr
  wp_apply wp_Node_bad v d (W64 k) (Or.inl hd) $$ []
  · iframe #
  ipureintro; rfl

end progs

end github_com.despreston.go_craq.examples.craqnet
end Perennial
