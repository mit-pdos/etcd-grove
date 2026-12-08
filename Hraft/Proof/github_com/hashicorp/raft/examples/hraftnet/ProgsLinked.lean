/- Lean-first (no Rocq counterpart).

# The hraft kit's machines' programs, from their shares (notes/dsv-hraft.md, "The deployment")

Every machine of the no-crash deployment (and every stable machine of the crash one) runs
`hraftnet.initialize' #() ;; f(deploymentLit d, …)` (`Machines.lean`: `orchProg`, `clientProg`,
`serverProg`): `hraftnet`'s first initialization (`BootLinked.lean`, `boot_hraftnet`, at `hraftnet`'s
own package table `getIsPkgInit`), the deployment's literal (`wp_deploymentLit`: a Go value holding
`d`), then the entry point.

* On a well-formed deployment (`d = K.D`), from the machine's share of the start (`Start.lean`):
  `wp_orchProg`, `wp_clientProg`, `wp_serverProg`, by the entry points' specs.
* On a malformed one (`¬ d.WF`), from nothing: `wp_orchProg_bad`, `wp_clientProg_bad`,
  `wp_serverProg_bad`: each entry point calls `WellFormed` first (its spec: `false`) and returns.

A linking module (it uses `boot_hraftnet`); generic in the extensions with the net extension, so the
crash deployment's stable machines use it too.
-/
module

public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.BootLinked
public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.PkgTable
public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.Start
public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.DeploymentLit
public import Hraft.Spec.github_com.hashicorp.raft.examples.hraftnet.Orch
public import Hraft.Spec.github_com.hashicorp.raft.examples.hraftnet.Client
public import Hraft.Spec.github_com.hashicorp.raft.examples.hraftnet.Server
public import Hraft.Spec.github_com.hashicorp.raft.examples.hraftnet.WellFormed
public import Net.Proof.net.rpc.PkgInit

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open github_com.mit_pdos.etcd_grove.examples.lib.remote

namespace github_com.hashicorp.raft.examples.hraftnet

attribute [local instance] GooseGlobalGS.gooseInvGS

section progs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [HasExt reflectExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem' : github_com.hashicorp.raft.examples.hraftnet.Assumptions]
variable [π : NetProtoGS]

theorem bootG_own : BootG (getIsPkgInit (GF := GF)) := by
  constructor <;> rfl

-- Finish a program after the deployment's check returned `false`.
set_option hygiene false in
local macro "bad_finish" : tactic => `(tactic|
  repeat' (first
    | (ipureintro; rfl)
    | (iapply HΦ; itrivial)
    | wp_auto))

/-- **The orchestrator's machine** (see the file header). -/
theorem wp_orchProg [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [ρ : RemoteGS] [hRB : ReceiptBoundLe GF (2 ^ 62)]
    (wp_Orch : Orch.spec (GF := GF) (hG := hG)) (K : HCluster GF) (γp : PendNames) :
    ⊢ orchShare K γp -∗ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗
      WP (hraft_dist.orchProg K.D) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hsh Hgs
  unfold hraft_dist.orchProg
  ihave Hown := ownInitializing_of_empty (gOff bootS1 (getIsPkgInit (GF := GF))) $$ Hgs
  wp_apply (boot_hraftnet bootG_own) $$ Hown as ⟨-, #Hkp, Hcu⟩
  wp_pures
  wp_bind (hraft_dist.deploymentLit K.D)
  iapply hraft_dist.wp_deploymentLit
  iintro %v #Hrepr
  ihave #Hsy : (isPkgInit (PROP := IProp GF) pkg_id.sync) $$ []
  · iPkgInit
  ihave #Hrp : (isPkgInit (PROP := IProp GF) pkg_id.net.rpc) $$ []
  · iPkgInit
  ihave #Hri := net.rpc.rpcInit_access $$ Hrp
  iunfold net.rpc.rpcInit at Hri
  icases Hri with ⟨-, -, -, #Hmu⟩
  wp_apply wp_Orch K γp v $$ [Hsh Hcu]
  · iframe #
    iframe Hcu Hsh
  ipureintro; rfl

/-- **Client `c`'s machine** (see the file header). -/
theorem wp_clientProg [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [ρ : RemoteGS] (wp_Client : Client.spec (GF := GF) (hG := hG)) (K : HCluster GF)
    (c : Nat) (hc : c < K.D.nc) (hrb : receiptBound GF ≤ 2 ^ 64) :
    ⊢ cliShare K c -∗ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗
      WP (hraft_dist.clientProg K.D c) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hsh Hgs
  unfold hraft_dist.clientProg
  ihave Hown := ownInitializing_of_empty (gOff bootS1 (getIsPkgInit (GF := GF))) $$ Hgs
  wp_apply (boot_hraftnet bootG_own) $$ Hown as ⟨-, #Hkp, Hcu⟩
  wp_pures
  wp_bind (hraft_dist.deploymentLit K.D)
  iapply hraft_dist.wp_deploymentLit
  iintro %v #Hrepr
  ihave #Hsy : (isPkgInit (PROP := IProp GF) pkg_id.sync) $$ []
  · iPkgInit
  ihave #Hrp : (isPkgInit (PROP := IProp GF) pkg_id.net.rpc) $$ []
  · iPkgInit
  ihave #Hri := net.rpc.rpcInit_access $$ Hrp
  iunfold net.rpc.rpcInit at Hri
  icases Hri with ⟨-, -, -, #Hmu⟩
  iunfold cliShare at Hsh
  icases Hsh with ⟨%hss, #Hdi, #Hid, Hseq, #Hra, #Hrem, %hbud⟩
  wp_apply wp_Client K v c orchBud hc (by unfold orchBud; omega) $$ [Hseq Hcu] as %hF
  · iframe #
    iframe Hcu Hseq
    ipureintro; exact ⟨clusterSS_api K hss, hbud, hrb⟩
  exact hF.elim

/-- **Server `k`'s machine** (raft server `k + 1`; see the file header). -/
theorem wp_serverProg [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (wp_Server : Server.spec (GF := GF) (hG := hG))
    [htb : ThreadBoundLe GF (2 ^ 28)] (K : HCluster GF) (k : Nat) (hk : k < K.D.ns)
    (hb : receiptBound GF ≤ 2 ^ 64 ∧ threadBound GF ≤ 2 ^ 31) :
    ⊢ srvShare K (k + 1) -∗ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗ threadTok -∗
      WP (hraft_dist.serverProg K.D k) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hsh Hgs Htok
  unfold hraft_dist.serverProg
  ihave Hown := ownInitializing_of_empty (gOff bootS1 (getIsPkgInit (GF := GF))) $$ Hgs
  wp_apply (boot_hraftnet bootG_own) $$ Hown as ⟨-, #Hkp, Hcu⟩
  wp_pures
  wp_bind (hraft_dist.deploymentLit K.D)
  iapply hraft_dist.wp_deploymentLit
  iintro %v #Hrepr
  ihave #Hlog : (isPkgInit (PROP := IProp GF) pkg_id.log) $$ []
  · iPkgInit
  ihave #Hrp : (isPkgInit (PROP := IProp GF) pkg_id.net.rpc) $$ []
  · iPkgInit
  ihave #Hri := net.rpc.rpcInit_access $$ Hrp
  iunfold net.rpc.rpcInit at Hri
  icases Hri with ⟨-, #Hse, -, #Hmu⟩
  wp_apply wp_Server htb K v k hk $$ [Hsh Hcu Htok]
  · iframe #
    iframe Hsh Htok
    isplitl [Hcu]
    · unfold srvBoot
      iframe Hmu Hcu Hse Hlog
    ipureintro; exact hb
  ipureintro; rfl

/-- **The orchestrator's machine on a malformed deployment** (see the file header). -/
theorem wp_orchProg_bad [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (wp_WellFormed : WellFormed.spec (GF := GF) (hG := hG))
    (d : hraft_dist.Deployment) (hd : ¬ d.WF) :
    ⊢ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗ WP (hraft_dist.orchProg d) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hgs
  unfold hraft_dist.orchProg
  ihave Hown := ownInitializing_of_empty (gOff bootS1 (getIsPkgInit (GF := GF))) $$ Hgs
  wp_apply (boot_hraftnet bootG_own) $$ Hown as ⟨-, #Hkp, -⟩
  wp_pures
  wp_bind (hraft_dist.deploymentLit d)
  iapply hraft_dist.wp_deploymentLit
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
    (d : hraft_dist.Deployment) (hd : ¬ d.WF) (c : Nat) :
    ⊢ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗ WP (hraft_dist.clientProg d c) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hgs
  unfold hraft_dist.clientProg
  ihave Hown := ownInitializing_of_empty (gOff bootS1 (getIsPkgInit (GF := GF))) $$ Hgs
  wp_apply (boot_hraftnet bootG_own) $$ Hown as ⟨-, #Hkp, -⟩
  wp_pures
  wp_bind (hraft_dist.deploymentLit d)
  iapply hraft_dist.wp_deploymentLit
  iintro %v #Hrepr
  wp_func_call
  wp_call
  try wp_auto
  wp_apply wp_WellFormed v d $$ [Hrepr]
  · iframe #
  rw [decide_eq_false hd]
  bad_finish

/-- **Server `k`'s machine on a malformed deployment** (see the file header). -/
theorem wp_serverProg_bad [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (wp_WellFormed : WellFormed.spec (GF := GF) (hG := hG))
    (d : hraft_dist.Deployment) (hd : ¬ d.WF) (k : Nat) :
    ⊢ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗ WP (hraft_dist.serverProg d k) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hgs
  unfold hraft_dist.serverProg
  ihave Hown := ownInitializing_of_empty (gOff bootS1 (getIsPkgInit (GF := GF))) $$ Hgs
  wp_apply (boot_hraftnet bootG_own) $$ Hown as ⟨-, #Hkp, -⟩
  wp_pures
  wp_bind (hraft_dist.deploymentLit d)
  iapply hraft_dist.wp_deploymentLit
  iintro %v #Hrepr
  wp_func_call
  wp_call
  try wp_auto
  wp_apply wp_WellFormed v d $$ [Hrepr]
  · iframe #
  rw [decide_eq_false hd]
  bad_finish

end progs

end github_com.hashicorp.raft.examples.hraftnet
end Perennial
