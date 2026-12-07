/-
Lean-first (no Rocq counterpart).

# #68 H2b: the traced deployment's machines' programs (helper tp, 2026-11-30)

Each machine's program of `hraft_antithesis_robust_nocrash` (`Defs.lean`: `antithesis`'s
initialization, then the entry point over the deployment's literal), from its share of the start
(`Deploy.lean`), as the kit's `hraftnet/ProgsLinked.lean`:

* **the boot** (`boot_antithesis`): `antithesis`'s first initialization, through `rpctransport`'s first run
  (it is `antithesis`'s first import) and net/rpc's first run inside it (`net.rpc.wp_init_first`: the codec
  unregistered), every other import at the program's table (`PkgTable.lean`'s `getIsPkgInit`);
* **the deployment's literal** (`hraft_ant.wp_deploymentLit`);
* every machine on a well-formed deployment (`wp_orchProgA`, `wp_clientProgA`, `wp_serverProgA`,
  `wp_collectorProgA`, over the specs of `Orch`, `Client`, `Server`, `Collector`), and on a malformed one
  (`*_bad`: the specs' own malformed case, or `Client`'s check).
-/
module

public import Hraft.Proof.github_com.hashicorp.raft.examples.antithesis.Deploy
public import Hraft.Proof.github_com.hashicorp.raft.examples.antithesis.PkgTable
public import Hraft.Proof.github_com.hashicorp.raft.examples.antithesis.InitLinked
public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.BootLinked
public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.DeploymentLit
public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.InitLinked
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.Orch
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.Client
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.Server
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.Collector
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.WellFormed
public import Net.Proof.net.rpc.PkgInit

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open github_com.mit_pdos.etcd_grove.examples.lib.remote

namespace github_com.hashicorp.raft.examples.antithesis

open github_com.hashicorp.raft.examples.hraftnet (HCluster BootG gOff gOff_off gOff_sub gOff_ne ownInitializing_of_empty
  wfO_github_com_hashicorp_raft_examples_snapstore wfO_github_com_hashicorp_raft wfO_time wfO_sync
  wf_net_rpc wf_net wf_io wf_errors srvBoot)

attribute [local instance] GooseGlobalGS.gooseInvGS

local notation "antPkg" => pkg_id.github_com.hashicorp.raft.examples.antithesis
local notation "rptPkg" => pkg_id.github_com.hashicorp.raft.examples.hraftnet.rpctransport

/-- The tables of the boot (`gOff S G`): before `antithesis`'s first run, before `rpctransport`'s, before
net/rpc's. -/
abbrev bootA : List GoString := [antPkg, rptPkg, pkg_id.net.rpc]
abbrev bootT : List GoString := [rptPkg, pkg_id.net.rpc]
abbrev bootR : List GoString := [pkg_id.net.rpc]

section boot
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.Assumptions] [π : NetProtoGS]

theorem bootG_ant : BootG (getIsPkgInit (GF := GF)) := by
  constructor <;> rfl

set_option maxHeartbeats 8000000 in
/-- **`rpctransport`'s first initialization** (`antithesis`'s first import): through net/rpc's first run,
net/rpc's codec unregistered. -/
theorem boot_rpctransport [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    {{ ownInitializing (gOff bootT (getIsPkgInit (GF := GF))) }}
      (App (Val examples.hraftnet.rpctransport.initialize') (Val #()))
    {{ RET #(); ownInitializing (getIsPkgInit (GF := GF)) ∗ isPkgInit (PROP := IProp GF) rptPkg ∗
        net.rpc.codecUnset }} := by
  have hk := bootG_ant (GF := GF)
  wp_start as Hown
  iapply EtcdGrove.wp_package_init_first (gA := gOff bootT getIsPkgInit) (gB := gOff bootR getIsPkgInit)
    (gC := getIsPkgInit) (hA := gOff_off _ _ _ (by decide)) (hAB := gOff_sub _ _ _ (by decide))
    (heq := hk.e_github_com_hashicorp_raft_examples_hraftnet_rpctransport) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  try wp_auto
  wp_apply github_com.hashicorp.raft.examples.snapstore.wp_initialize' _
    (wfO_github_com_hashicorp_raft_examples_snapstore hk bootR (by decide)) $$ Hown as ⟨Hown, #Hd8⟩
  try wp_auto
  wp_apply github_com.hashicorp.raft.wp_initialize' _ (wfO_github_com_hashicorp_raft hk bootR (by decide))
    $$ Hown as ⟨Hown, #Hd7⟩
  try wp_auto
  wp_apply time.wp_initialize' _ (wfO_time hk bootR (by decide)) $$ Hown as ⟨Hown, #Hd6⟩
  try wp_auto
  wp_apply sync.wp_initialize' _ (wfO_sync hk bootR (by decide)) $$ Hown as ⟨Hown, #Hd5⟩
  try wp_auto
  wp_apply (net.rpc.wp_init_first net.rpc.NewServer.wp_owned (gOff bootR getIsPkgInit) getIsPkgInit
      (gOff_off _ _ _ (by decide)) (wf_net_rpc hk)
      (fun p h => (gOff_ne _ _ _ (by simp [bootR, h])).symm)) $$ Hown
    as ⟨Hown, #Hrp, Hres⟩
  try wp_auto
  wp_apply net.wp_initialize' _ (wf_net hk) $$ Hown as ⟨Hown, #Hd3⟩
  try wp_auto
  wp_apply io.wp_initialize' _ (wf_io hk) $$ Hown as ⟨Hown, #Hd2⟩
  try wp_auto
  wp_apply errors.wp_initialize' _ (wf_errors hk) $$ Hown as ⟨Hown, #Hd1⟩
  try wp_auto
  iunfold net.rpc.rpcFirstRes at Hres
  icases Hres with ⟨Hcu, -⟩
  iframe Hown Hcu
  try (isplitr; · ipureintro; exact isPanic_intoVal ())
  is_pkg_init_finish

set_option maxHeartbeats 8000000 in
/-- **`antithesis`'s first initialization**: `rpctransport`'s first run (net/rpc's inside it), every other
import at the program's table. -/
theorem boot_antithesis [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    {{ ownInitializing (gOff bootA (getIsPkgInit (GF := GF))) }}
      (App (Val antithesis.initialize') (Val #()))
    {{ RET #(); ownInitializing (getIsPkgInit (GF := GF)) ∗ isPkgInit (PROP := IProp GF) antPkg ∗
        net.rpc.codecUnset }} := by
  have Hinit := getIsPkgInit_wf (GF := GF)
  wp_start as Hown
  iapply EtcdGrove.wp_package_init_first (gA := gOff bootA getIsPkgInit) (gB := gOff bootT getIsPkgInit)
    (gC := getIsPkgInit) (hA := gOff_off _ _ _ (by decide)) (hAB := gOff_sub _ _ _ (by decide))
    (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  try wp_auto
  wp_apply boot_rpctransport $$ Hown as ⟨Hown, #Hd11, Hcu⟩
  try wp_auto
  wp_apply github_com.hashicorp.raft.wp_initialize' _ Hinit.2.2.2.2.2.2.2.2.2.2.2.1 $$ Hown as ⟨Hown, #Hd10⟩
  try wp_auto
  wp_apply errors.wp_initialize' _ Hinit.2.2.2.2.2.2.2.2.2.2.1 $$ Hown as ⟨Hown, #Hd9⟩
  try wp_auto
  wp_apply github_com.hashicorp.raft.examples.hraftnet.service.wp_initialize' _ Hinit.2.2.2.2.2.2.2.2.2.1
    $$ Hown as ⟨Hown, #Hd8⟩
  try wp_auto
  wp_apply github_com.mit_pdos.etcd_grove.examples.lib.scw.wp_initialize' _ Hinit.2.2.2.2.2.2.2.2.1
    $$ Hown as ⟨Hown, #Hd12⟩
  try wp_auto
  wp_apply strconv.wp_initialize' _ Hinit.2.2.2.2.2.2.2.1 $$ Hown as ⟨Hown, #Hd7⟩
  try wp_auto
  wp_apply github_com.hashicorp.raft.examples.hraftnet.wp_initialize' _ Hinit.2.2.2.2.2.2.1 $$ Hown
    as ⟨Hown, #Hd6⟩
  try wp_auto
  wp_apply github_com.hashicorp.raft.examples.antithesis.collector.wp_initialize' _ Hinit.2.2.2.2.2.1 $$ Hown
    as ⟨Hown, #Hd5⟩
  try wp_auto
  wp_apply github_com.hashicorp.raft.examples.antithesis.tracer.wp_initialize' _ Hinit.2.2.2.2.1 $$ Hown
    as ⟨Hown, #Hd4⟩
  try wp_auto
  wp_apply github_com.hashicorp.raft.examples.antithesis.check.wp_initialize' _ Hinit.2.2.2.1 $$ Hown
    as ⟨Hown, #Hd3⟩
  try wp_auto
  wp_apply time.wp_initialize' _ Hinit.2.2.1 $$ Hown as ⟨Hown, #Hd2⟩
  try wp_auto
  wp_apply net.rpc.wp_initialize' _ Hinit.2.1 $$ Hown as ⟨Hown, #Hd1⟩
  try wp_auto
  iframe Hown Hcu
  try (isplitr; · ipureintro; exact isPanic_intoVal ())
  is_pkg_init_finish

end boot

/-! ## The deployment's literal -/

section lit
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.Assumptions]

/-- **The deployment's literal evaluates**, without panicking, to a Go value holding `d`. -/
theorem wp_deploymentLitA {s : Stuckness} {E : CoPset} (d : hraft_ant.Deployment) (Φ : val → IProp GF) :
    iprop(∀ v : antithesis.Deployment, hraft_ant.deployRepr v d -∗ Φ #v) ⊢
      WP (hraft_ant.deploymentLit d) @ s; E {{ Φ }} := by
  iintro HΦ
  simp only [hraft_ant.deploymentLit]
  wp_pures
  wp_bind (hraft_dist.deploymentLit d.cluster)
  iapply hraft_dist.wp_deploymentLit
  iintro %kv #Hk
  wp_pures
  iapply HΦ
  unfold hraft_ant.deployRepr
  iframe Hk
  ipureintro
  exact ⟨rfl, rfl⟩

end lit

/-! ## The machines -/

section progs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.Assumptions]
variable [π : NetProtoGS] [rsem : github_com.hashicorp.raft.Assumptions]

-- Finish a program after the deployment's check returned `false`.
set_option hygiene false in
local macro "bad_finish" : tactic => `(tactic|
  repeat' (first
    | (ipureintro; rfl)
    | (iapply HΦ; itrivial)
    | wp_auto))

/-- **The orchestrator's machine**, from its share of the start if the deployment is well formed. -/
theorem wp_orchProgA [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [ρ : RemoteGS] [hRB : ReceiptBoundLe GF (2 ^ 62)] [NaInvG GF]
    (wp_Orch : Orch.spec (GF := GF) (hG := hG)) (D : hraft_ant.Deployment) :
    ⊢ (⌜hraft_ant.wellFormed D⌝ -∗ ∃ (K : HCluster GF) (γp : PendNames), ⌜D.cluster = K.D⌝ ∗ orchShare K γp) -∗
      ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗
      WP (hraft_ant.orchProg D) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hsh Hgs
  unfold hraft_ant.orchProg
  ihave Hown := ownInitializing_of_empty (gOff bootA (getIsPkgInit (GF := GF))) $$ Hgs
  wp_apply boot_antithesis $$ Hown as ⟨-, #Hap, Hcu⟩
  wp_pures
  wp_bind (hraft_ant.deploymentLit D)
  iapply wp_deploymentLitA
  iintro %v #Hrepr
  ihave #Hsy : (isPkgInit (PROP := IProp GF) pkg_id.sync) $$ []
  · iPkgInit
  ihave #Hrp : (isPkgInit (PROP := IProp GF) pkg_id.net.rpc) $$ []
  · iPkgInit
  ihave #Hri := net.rpc.rpcInit_access $$ Hrp
  iunfold net.rpc.rpcInit at Hri
  icases Hri with ⟨-, -, -, #Hmu⟩
  wp_apply wp_Orch v D $$ [Hsh Hcu]
  · iframe #
    iframe Hcu Hsh
  ipureintro; rfl

/-- **Client `c`'s machine**, on a well-formed deployment, from its share of the start. -/
theorem wp_clientProgA [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [ρ : RemoteGS] (wp_Client : Client.spec (GF := GF) (hG := hG)) (K : HCluster GF)
    (D : hraft_ant.Deployment) (hK : D.cluster = K.D) (hwf : hraft_ant.wellFormed D) (c : Nat) (hc : c < K.D.nc)
    (hrb : receiptBound GF ≤ 2 ^ 64) :
    ⊢ antCliShare K c -∗ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗
      WP (hraft_ant.clientProg D c) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hsh Hgs
  unfold hraft_ant.clientProg
  ihave Hown := ownInitializing_of_empty (gOff bootA (getIsPkgInit (GF := GF))) $$ Hgs
  wp_apply boot_antithesis $$ Hown as ⟨-, #Hap, Hcu⟩
  wp_pures
  wp_bind (hraft_ant.deploymentLit D)
  iapply wp_deploymentLitA
  iintro %v #Hrepr
  ihave #Hsy : (isPkgInit (PROP := IProp GF) pkg_id.sync) $$ []
  · iPkgInit
  ihave #Hhn : (isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet) $$ []
  · iPkgInit
  ihave #Hrp : (isPkgInit (PROP := IProp GF) pkg_id.net.rpc) $$ []
  · iPkgInit
  ihave #Hri := net.rpc.rpcInit_access $$ Hrp
  iunfold net.rpc.rpcInit at Hri
  icases Hri with ⟨-, -, -, #Hmu⟩
  iunfold antCliShare at Hsh
  icases Hsh with ⟨%hss, #Hdi, #Hid, Hseq, #Hra, #Hrem, %hbud⟩
  wp_apply wp_Client K v D c hraftnet.orchBud hK hwf hc (by unfold hraftnet.orchBud; omega)
    $$ [Hseq Hcu] as %hF
  · iframe #
    iframe Hcu Hseq
    ipureintro; exact ⟨hss, hbud, hrb⟩
  exact hF.elim

/-- **Client `c`'s machine on a malformed deployment**: it returns after its check. -/
theorem wp_clientProgA_bad [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (wp_WellFormed : WellFormed.spec (GF := GF) (hG := hG))
    (D : hraft_ant.Deployment) (hd : ¬ hraft_ant.wellFormed D) (c : Nat) :
    ⊢ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗
      WP (hraft_ant.clientProg D c) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hgs
  unfold hraft_ant.clientProg
  ihave Hown := ownInitializing_of_empty (gOff bootA (getIsPkgInit (GF := GF))) $$ Hgs
  wp_apply boot_antithesis $$ Hown as ⟨-, #Hap, -⟩
  wp_pures
  wp_bind (hraft_ant.deploymentLit D)
  iapply wp_deploymentLitA
  iintro %v #Hrepr
  wp_func_call
  wp_call
  try wp_auto
  wp_apply wp_WellFormed v D $$ [Hrepr]
  · iframe #
  rw [decide_eq_false hd]
  bad_finish

/-- **Server `k`'s machine** (raft server `k + 1`), from its share of the start if the deployment is well
formed and `k` a server's index. -/
theorem wp_serverProgA [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (wp_Server : Server.spec (GF := GF) (hG := hG))
    [htb : ThreadBoundLe GF (2 ^ 28)] (D : hraft_ant.Deployment) (k : Nat)
    (hb : receiptBound GF ≤ 2 ^ 64 ∧ threadBound GF ≤ 2 ^ 31) :
    ⊢ (⌜hraft_ant.wellFormed D ∧ uint.nat (W64 (k : Int)) < D.cluster.ns⌝ -∗
        ∃ T : SrvT GF, antSrvShare T D (uint.nat (W64 (k : Int)) + 1)) -∗
      ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗ threadTok -∗
      WP (hraft_ant.serverProg D k) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hsh Hgs Htok
  unfold hraft_ant.serverProg
  ihave Hown := ownInitializing_of_empty (gOff bootA (getIsPkgInit (GF := GF))) $$ Hgs
  wp_apply boot_antithesis $$ Hown as ⟨-, #Hap, Hcu⟩
  wp_pures
  wp_bind (hraft_ant.deploymentLit D)
  iapply wp_deploymentLitA
  iintro %v #Hrepr
  ihave #Hlog : (isPkgInit (PROP := IProp GF) pkg_id.log) $$ []
  · iPkgInit
  ihave #Hrp : (isPkgInit (PROP := IProp GF) pkg_id.net.rpc) $$ []
  · iPkgInit
  ihave #Hri := net.rpc.rpcInit_access $$ Hrp
  iunfold net.rpc.rpcInit at Hri
  icases Hri with ⟨-, #Hse, -, #Hmu⟩
  wp_apply wp_Server htb v D (W64 (k : Int)) $$ [Hsh Hcu Htok]
  · iframe #
    iframe Hsh Htok
    isplitl [Hcu]
    · unfold srvBoot
      iframe Hmu Hcu Hse Hlog
    ipureintro; exact hb
  ipureintro; rfl

/-- **The collector's machine**, from its share of the start if the deployment is well formed. -/
theorem wp_collectorProgA [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (wp_Collector : Collector.spec (GF := GF) (hG := hG))
    (P : EtcdGrove.HraftCollect.ReportProto GF) (W : net.rpc.RpcWorld GF) (D : hraft_ant.Deployment)
    (htb : threadBound GF ≤ 2 ^ 31) :
    ⊢ (⌜hraft_ant.wellFormed D⌝ -∗ collShare P W D) -∗ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗
      WP (hraft_ant.collectorProg D) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro Hsh Hgs
  unfold hraft_ant.collectorProg
  ihave Hown := ownInitializing_of_empty (gOff bootA (getIsPkgInit (GF := GF))) $$ Hgs
  wp_apply boot_antithesis $$ Hown as ⟨-, #Hap, Hcu⟩
  wp_pures
  wp_bind (hraft_ant.deploymentLit D)
  iapply wp_deploymentLitA
  iintro %v #Hrepr
  ihave #Hsy : (isPkgInit (PROP := IProp GF) pkg_id.sync) $$ []
  · iPkgInit
  ihave #Hlog : (isPkgInit (PROP := IProp GF) pkg_id.log) $$ []
  · iPkgInit
  ihave #Hrp : (isPkgInit (PROP := IProp GF) pkg_id.net.rpc) $$ []
  · iPkgInit
  ihave #Hri := net.rpc.rpcInit_access $$ Hrp
  iunfold net.rpc.rpcInit at Hri
  icases Hri with ⟨-, #Hse, -, #Hmu⟩
  wp_apply wp_Collector P W v D $$ [Hsh Hcu]
  · iframe #
    iframe Hcu Hsh
    ipureintro; exact htb
  ipureintro; intro _; rfl

end progs

end github_com.hashicorp.raft.examples.antithesis
end Perennial
