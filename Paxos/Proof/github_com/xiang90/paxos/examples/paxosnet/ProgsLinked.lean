/- Lean-first (no Rocq counterpart).

# paxos's machines' programs, from their shares

Every machine runs `paxosnet.initialize' #() ;; f(deploymentLit d, …)` (the statement file: `orchProg`,
`clientProg`, `accProg`, `lrnProg`): `paxosnet`'s first initialization (`BootLinked.lean`, `wp_boot`),
the deployment's literal (`wp_deploymentLit`: a Go value holding `d`), then the entry point.

* On a well-formed deployment (`d = PxCfg.cfgD`), from the machine's share of the start
  (`Start.lean`): `wp_orchProg`, `wp_clientProg`, `wp_accProg`, `wp_lrnProg`, by the entry points'
  specs.
* On a malformed one (`¬ d.WF`), from nothing: `wp_orchProg_bad`, `wp_clientProg_bad`,
  `wp_accProg_bad`, `wp_lrnProg_bad`: each entry point calls `WellFormed` first (its spec: `false`) and
  returns.

A linking module (it uses `wp_boot`). The machine indexes (`machines_getElem?`) and the shares' list
(`pxPs`, `pxPs_split`) are here too.
-/
module

public import Paxos.Proof.github_com.xiang90.paxos.examples.paxosnet.BootLinked
public import Paxos.Proof.github_com.xiang90.paxos.examples.paxosnet.Start
public import Paxos.Proof.github_com.xiang90.paxos.examples.paxosnet.DeploymentLit

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace paxos_dist

section machines
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

open github_com.xiang90.paxos.examples in
/-- The orchestrator's program (`machines`' first). -/
abbrev orchProg (d : Deployment) : Expr :=
  paxosnet.initialize' #() ;; (@! paxosnet.Orch) (deploymentLit d)

open github_com.xiang90.paxos.examples in
/-- Client `c`'s program. -/
abbrev clientProg (d : Deployment) (c : Nat) : Expr :=
  paxosnet.initialize' #() ;; (@! paxosnet.Client) (deploymentLit d) #(W64 c)

open github_com.xiang90.paxos.examples in
/-- Acceptor `i`'s program. -/
abbrev accProg (d : Deployment) (i : Nat) : Expr :=
  paxosnet.initialize' #() ;; (@! paxosnet.Acceptor) (deploymentLit d) #(W64 i)

open github_com.xiang90.paxos.examples in
/-- Learner `j`'s program. -/
abbrev lrnProg (d : Deployment) (j : Nat) : Expr :=
  paxosnet.initialize' #() ;; (@! paxosnet.Learner) (deploymentLit d) #(W64 j)

/-- `machines` in terms of the four programs (the definitions agree by `rfl`). -/
theorem machines_eq (d : Deployment) (σ : Nat → state) :
    machines d σ = (orchProg d, σ 0) ::
      ((List.range d.clients.length).map (fun c => (clientProg d c, σ (1 + c))) ++
       (List.range d.acceptors.length).map (fun i =>
         (accProg d i, σ (1 + d.clients.length + i))) ++
       (List.range d.learners.length).map (fun j =>
         (lrnProg d j, σ (1 + d.clients.length + d.acceptors.length + j)))) :=
  rfl

theorem getElem?_map_range {α : Type _} (n i : Nat) (f : Nat → α) (a : α)
    (h : ((List.range n).map f)[i]? = some a) : i < n ∧ a = f i := by
  rw [List.getElem?_map] at h
  by_cases hi : i < n
  · rw [List.getElem?_range hi] at h
    exact ⟨hi, (Option.some.inj h).symm⟩
  · rw [List.getElem?_eq_none (by simpa using hi)] at h
    cases h

/-- **Machine `i`**: the orchestrator, a client's, an acceptor's or a learner's. -/
theorem machines_getElem? (d : Deployment) (σ : Nat → state) (i : Nat) (m : Expr × state)
    (h : (machines d σ)[i]? = some m) :
    (i = 0 ∧ m = (orchProg d, σ 0)) ∨
    (∃ c, c < d.clients.length ∧ i = 1 + c ∧ m = (clientProg d c, σ (1 + c))) ∨
    (∃ k, k < d.acceptors.length ∧ i = 1 + d.clients.length + k ∧
      m = (accProg d k, σ (1 + d.clients.length + k))) ∨
    (∃ j, j < d.learners.length ∧ i = 1 + d.clients.length + d.acceptors.length + j ∧
      m = (lrnProg d j, σ (1 + d.clients.length + d.acceptors.length + j))) := by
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
      simp only [List.length_append, List.length_map, List.length_range] at hi
      rw [List.getElem?_append] at h
      split at h
      · obtain ⟨hc, rfl⟩ := getElem?_map_range _ _ _ _ h
        exact .inl ⟨i, hc, by omega, rfl⟩
      · rename_i hi2
        simp only [List.length_map, List.length_range] at hi2 h
        obtain ⟨hk, rfl⟩ := getElem?_map_range _ _ _ _ h
        refine .inr (.inl ⟨i - d.clients.length, hk, by omega, ?_⟩)
        congr 2 <;> omega
    · rename_i hi
      simp only [List.length_append, List.length_map, List.length_range] at hi h
      obtain ⟨hj, rfl⟩ := getElem?_map_range _ _ _ _ h
      refine .inr (.inr ⟨i - (d.clients.length + d.acceptors.length), hj, by omega, ?_⟩)
      congr 2 <;> omega

end machines

end paxos_dist

namespace github_com.xiang90.paxos.examples.paxosnet

open EtcdGrove github_com.mit_pdos.etcd_grove.examples.lib.remote github_com.xiang90.paxos PxCfg

attribute [local instance] GooseGlobalGS.gooseInvGS

section shares
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext]
variable [PxCfg]
variable {GF : BundledGFunctors} [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS]

/-- Machine `i`'s share (`paxos_dist.machines`' order: the orchestrator, the clients, the acceptors,
the learners). -/
def pxPs [ρ : RemoteGS] (Γ : Names) (γp : PendNames) (nc na : Nat) : Nat → IProp GF := fun i =>
  if i = 0 then orchShare Γ γp else if i ≤ nc then clientShare Γ (i - 1)
  else if i ≤ nc + na then accShare Γ (i - 1 - nc) else lrnShare Γ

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
theorem pxPs_split [ρ : RemoteGS] [GoSemanticsFunctions] (Γ : Names) (γp : PendNames)
    (σ : Nat → state) :
    orchShare (G := G) Γ γp ∗ ([∗list] c ∈ List.range cfgD.clients.length, clientShare (G := G) Γ c) ∗
      ([∗list] i ∈ List.range cfgD.acceptors.length, accShare (G := G) Γ i) ∗
      ([∗list] _j ∈ List.range cfgD.learners.length, lrnShare (G := G) Γ) ⊢
      [∗list] i ↦ _m ∈ paxos_dist.machines cfgD σ,
        pxPs (G := G) Γ γp cfgD.clients.length cfgD.acceptors.length i := by
  iintro ⟨Ho, Hcs, Has, Hls⟩
  rw [paxos_dist.machines_eq]
  iapply BigSepL.bigSepL_cons.2
  isplitl [Ho]
  · simp only [pxPs, ↓reduceIte]; iexact Ho
  iapply BigSepL.bigSepL_append.2
  isplitl [Hcs Has]
  · iapply BigSepL.bigSepL_append.2
    isplitl [Hcs]
    · iapply (bigSepL_range_map cfgD.clients.length _ (fun c => clientShare Γ c)
        (fun k _ => pxPs Γ γp cfgD.clients.length cfgD.acceptors.length (k + 1)) (fun k hk => by
          show clientShare Γ k ⊢ pxPs Γ γp cfgD.clients.length cfgD.acceptors.length (k + 1)
          unfold pxPs
          rw [if_neg (by omega), if_pos (by omega), show k + 1 - 1 = k by omega])) $$ Hcs
    · rw [List.length_map, List.length_range]
      iapply (bigSepL_range_map cfgD.acceptors.length _ (fun k => accShare Γ k)
        (fun k _ => pxPs Γ γp cfgD.clients.length cfgD.acceptors.length
          (k + cfgD.clients.length + 1))
        (fun k hk => by
          show accShare Γ k ⊢ pxPs Γ γp cfgD.clients.length cfgD.acceptors.length
            (k + cfgD.clients.length + 1)
          unfold pxPs
          rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
            show k + cfgD.clients.length + 1 - 1 - cfgD.clients.length = k by omega])) $$ Has
  · rw [List.length_append, List.length_map, List.length_range, List.length_map, List.length_range]
    iapply (bigSepL_range_map cfgD.learners.length _ (fun _ => lrnShare Γ)
      (fun k _ => pxPs Γ γp cfgD.clients.length cfgD.acceptors.length
        (k + (cfgD.clients.length + cfgD.acceptors.length) + 1))
      (fun k hk => by
        show lrnShare Γ ⊢ pxPs Γ γp cfgD.clients.length cfgD.acceptors.length
          (k + (cfgD.clients.length + cfgD.acceptors.length) + 1)
        unfold pxPs
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)])) $$ Hls

end shares

section progs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem' : github_com.xiang90.paxos.examples.paxosnet.Assumptions]

-- Finish a program after the deployment's check returned `false`.
set_option hygiene false in
local macro "bad_finish" : tactic => `(tactic|
  repeat' (first
    | (ipureintro; rfl)
    | (iapply HΦ; itrivial)
    | wp_auto))

section good
variable [PxCfg] [π : NetProtoGS]

/-- **The orchestrator's machine** (see the file header). -/
theorem wp_orchProg [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [ρ : RemoteGS] (wp_Orch : Orch.spec (GF := GF) (hG := hG)) (Γ : Names)
    (γp : PendNames) (hrb : receiptBound GF ≤ 2 ^ 63) :
    ⊢ orchShare (G := hG.goose_globalGS) Γ γp -∗ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗
      WP (paxos_dist.orchProg cfgD) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hsh Hgs
  unfold paxos_dist.orchProg
  wp_apply wp_boot $$ Hgs as #Hkp
  wp_pures
  wp_bind (paxos_dist.deploymentLit cfgD)
  iapply paxos_dist.wp_deploymentLit
  iintro %v #Hrepr
  iunfold orchShare at Hsh
  icases Hsh with ⟨#Hra, #Hmap, #Hpend, Hlib, Hbud⟩
  wp_apply wp_Orch Γ γp v hrb $$ [Hlib Hbud]
  · iframe #
    iframe
  ipureintro; rfl

/-- **Client `c`'s machine** (see the file header). -/
theorem wp_clientProg [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [ρ : RemoteGS] (wp_Client : Client.spec (GF := GF) (hG := hG)) (Γ : Names)
    (c : Nat) (hc : c < cfgD.nc) :
    ⊢ clientShare (G := hG.goose_globalGS) Γ c -∗ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗
      WP (paxos_dist.clientProg cfgD c) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hsh Hgs
  unfold paxos_dist.clientProg
  wp_apply wp_boot $$ Hgs as #Hkp
  wp_pures
  wp_bind (paxos_dist.deploymentLit cfgD)
  iapply paxos_dist.wp_deploymentLit
  iintro %v #Hrepr
  iunfold clientShare at Hsh
  icases Hsh with ⟨#Hpx, #Hprotos, Htok, #Hra, #Hmap⟩
  wp_apply wp_Client Γ c v hc $$ [Htok] as %hF
  · iframe #
    iframe
  exact hF.elim

/-- **Acceptor `i`'s machine** (see the file header). -/
theorem wp_accProg [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (wp_Acceptor : Acceptor.spec (GF := GF) (hG := hG)) (Γ : Names) (i : Nat)
    (hi : i < cfgD.na) :
    ⊢ accShare (G := hG.goose_globalGS) Γ i -∗ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗
      WP (paxos_dist.accProg cfgD i) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hsh Hgs
  unfold paxos_dist.accProg
  wp_apply wp_boot $$ Hgs as #Hkp
  wp_pures
  wp_bind (paxos_dist.deploymentLit cfgD)
  iapply paxos_dist.wp_deploymentLit
  iintro %v #Hrepr
  iunfold accShare at Hsh
  icases Hsh with ⟨#Hpx, #Hprotos, Hst⟩
  wp_apply wp_Acceptor Γ i v hi $$ [Hst] as %hF
  · iframe #
    iframe
  exact hF.elim

/-- **Learner `j`'s machine** (see the file header). -/
theorem wp_lrnProg [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (wp_Learner : Learner.spec (GF := GF) (hG := hG)) (Γ : Names) (j : Nat)
    (hj : j < cfgD.nl) :
    ⊢ lrnShare (G := hG.goose_globalGS) Γ -∗ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗
      WP (paxos_dist.lrnProg cfgD j) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hsh Hgs
  unfold paxos_dist.lrnProg
  wp_apply wp_boot $$ Hgs as #Hkp
  wp_pures
  wp_bind (paxos_dist.deploymentLit cfgD)
  iapply paxos_dist.wp_deploymentLit
  iintro %v #Hrepr
  iunfold lrnShare at Hsh
  icases Hsh with ⟨#Hpx, #Hprotos⟩
  wp_apply wp_Learner Γ j v hj $$ [] as %hF
  · iframe #
  exact hF.elim

end good

/-- **The orchestrator's machine on a malformed deployment** (see the file header). -/
theorem wp_orchProg_bad [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (wp_OrchBad : Orch.specBad (GF := GF) (hG := hG))
    (d : paxos_dist.Deployment) (hd : ¬ d.WF) :
    ⊢ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗
      WP (paxos_dist.orchProg d) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hgs
  unfold paxos_dist.orchProg
  wp_apply wp_boot $$ Hgs as #Hkp
  wp_pures
  wp_bind (paxos_dist.deploymentLit d)
  iapply paxos_dist.wp_deploymentLit
  iintro %v #Hrepr
  wp_apply wp_OrchBad v d hd $$ [Hrepr]
  · iframe #
  ipureintro; rfl

/-- **Client `c`'s machine on a malformed deployment** (see the file header). -/
theorem wp_clientProg_bad [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (wp_ClientBad : Client.specBad (GF := GF) (hG := hG))
    (d : paxos_dist.Deployment) (hd : ¬ d.WF) (c : Nat) :
    ⊢ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗
      WP (paxos_dist.clientProg d c) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hgs
  unfold paxos_dist.clientProg
  wp_apply wp_boot $$ Hgs as #Hkp
  wp_pures
  wp_bind (paxos_dist.deploymentLit d)
  iapply paxos_dist.wp_deploymentLit
  iintro %v #Hrepr
  wp_apply wp_ClientBad v d (W64 c) (.inl hd) $$ [Hrepr]
  · iframe #
  ipureintro; rfl

/-- **Acceptor `i`'s machine on a malformed deployment** (see the file header). -/
theorem wp_accProg_bad [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (wp_AcceptorBad : Acceptor.specBad (GF := GF) (hG := hG))
    (d : paxos_dist.Deployment) (hd : ¬ d.WF) (i : Nat) :
    ⊢ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗
      WP (paxos_dist.accProg d i) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hgs
  unfold paxos_dist.accProg
  wp_apply wp_boot $$ Hgs as #Hkp
  wp_pures
  wp_bind (paxos_dist.deploymentLit d)
  iapply paxos_dist.wp_deploymentLit
  iintro %v #Hrepr
  wp_apply wp_AcceptorBad v d (W64 i) (.inl hd) $$ [Hrepr]
  · iframe #
  ipureintro; rfl

/-- **Learner `j`'s machine on a malformed deployment** (see the file header). -/
theorem wp_lrnProg_bad [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (wp_LearnerBad : Learner.specBad (GF := GF) (hG := hG))
    (d : paxos_dist.Deployment) (hd : ¬ d.WF) (j : Nat) :
    ⊢ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗
      WP (paxos_dist.lrnProg d j) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hgs
  unfold paxos_dist.lrnProg
  wp_apply wp_boot $$ Hgs as #Hkp
  wp_pures
  wp_bind (paxos_dist.deploymentLit d)
  iapply paxos_dist.wp_deploymentLit
  iintro %v #Hrepr
  wp_apply wp_LearnerBad v d (W64 j) (.inl hd) $$ [Hrepr]
  · iframe #
  ipureintro; rfl

end progs

end github_com.xiang90.paxos.examples.paxosnet
end Perennial
