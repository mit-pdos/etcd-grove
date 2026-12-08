/-
(hraft_robust R6) **The restartable servers' obligations in the crash bridge** (`Net/Statement/NetFsBridgeT.lean`),
for the machine of server `i` of the deployment (`hraft_dist.rserverProg d i`, `Machines.lean`: `rserver`'s
initialization, then `ServerR(deploymentLit d, i, DataDir)`):
* on a well-formed deployment (`d = K.D`): `rsrvPc_first` (the first generation's `rsrvPc`, from the start's share
  and the file extension's start resources of a file system in which the data directory is an empty root) and
  `rsrvPc_crashBoot` (every generation: the boot of `rsrvPc` (`rg_boot`), the program (`wp_rserverProg`: `rserver`'s
  first initialization at its own package table, `boot_rserver`; the deployment's literal, `wp_deploymentLit`;
  `ServerR`'s spec), and the crash wand (`rg_crash`));
* on a malformed one (`¬ d.WF`): `wp_rserverProg_bad` (`ServerR` calls `WellFormed`, `false`, and returns) and
  `rserverBad_crashBoot` (every generation returns; after a crash the next one's empty package state is handed
  over).
A linking module (it applies `boot_rserver` and the kit's linked `ServerR` and `WellFormed`).
-/
module

public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.StartCrash
public import Net.Statement.NetFsBridgeT
public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.rserver.First
public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.rserver.Boot
public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.rserver.Crash
public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.rserver.PkgTable
public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.RBootLinked
public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.DeploymentLit
public import Hraft.Spec.github_com.hashicorp.raft.examples.hraftnet.rserver.ServerR
public import Hraft.Spec.github_com.hashicorp.raft.examples.hraftnet.WellFormed
public import Net.Proof.net.rpc.PkgInit
public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.Link

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net NetFs

namespace github_com.hashicorp.raft.examples.hraftnet.rserver

open github_com.hashicorp.raft.examples.hraftnet

attribute [local instance] GooseGlobalGS.gooseInvGS

section first
attribute [local instance] kvraftExts kvraftExtsSemantics kvraftExtsInterp kvraftExts_hasNet kvraftExts_hasReflect kvraftExts_hasClock
  kvraftExts_hasFs
variable [GoGlobalContext] {GF : BundledGFunctors} [hPre : GooseGpreS GF]
variable [lctx : GoLocalContext] [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.Assumptions]
variable [disk_sem : github_com.hashicorp.raft.examples.hraftnet.disk.Assumptions]

/-- **Server `j`'s first generation** (see the file header). -/
theorem rsrvPc_first [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS] (K : HCluster GF) (j : Nat)
    (hj : 1 ≤ j ∧ j ≤ K.D.ns) (st : Fs.OsState) (hst : Fs.FsInit st)
    (hroot : hraftDataDir ∈ st.fs.roots.map (·.1))
    (hempty : ∀ c, st.lookup (joinPath hraftDataDir [c]) = none) :
    srvShare (hG := atStartFs lctx G) K j ⊢ ∀ L : GooseLocalGS GF, ⌜L.goose_go_local_context = lctx⌝ -∗
      fsStartRes L st -∗ ownGoState (hG := L.goose_go_stateGS) ∅ ={⊤}=∗ rsrvPc K j L := by
  iintro Hsh %L %hL Hfs Hgs
  obtain ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩ := L
  dsimp only at hL
  subst hL
  ihave Hsh := srvShare_atFs G Lexts Lheap Lgs Lthr Lcr K j $$ Hsh
  letI hG : HeapGS .hasLC GF := ⟨G, ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩
  unfold fsStartRes
  icases Hfs with ⟨#Hos, -, Ht⟩
  imod rsrvGen_first K j st hst hroot hempty $$ Hsh Hos Ht with Hg
  imodintro
  unfold rsrvPc
  iframe Hgs Hg


/-- The next generation's local ghost state at the statement's Go context (`rsrvPc`'s). -/
abbrev atCtx (L : GooseLocalGS GF) : GooseLocalGS GF := { L with goose_go_local_context := lctx }

/-- **Every generation of server `j`, from its boot's pieces** (see the file header): the machine's program `e` from
the generation's resources `Hwp` (`wp_rserverProg`), the crash wand (`rg_crash`). -/
theorem rsrvPc_crashBoot_of [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS] [hRB : ReceiptBoundLe GF (2 ^ 62)]
    (K : HCluster GF) (j : Nat) (e : Expr)
    (Hwp : ∀ (Lexts : Exts.LocalGS _ GooseInterp.interps GF) (Lheap : NaHeapGS Loc val GF)
        (Lgs : GoStateGS GF) (Lthr : ThreadGS GF) (Lcr : CrashGS GF) (rg : RG),
      letI : HeapGS .hasLC GF := ⟨G, ⟨Lexts, lctx, Lheap, Lgs, Lthr, Lcr⟩⟩
      ThreadBoundLe GF (2 ^ 28) → receiptBound GF ≤ 2 ^ 64 ∧ threadBound GF ≤ 2 ^ 31 →
      ⊢ srvShareP K j ∗ threadTok ∗ rgInv K j rg ∗ rgMain rg -∗ ownGoState ∅ -∗
        WP e @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }}) :
    CrashBootWpT hraftThreadBound e (rsrvPc K j) := by
  intro L hL hT
  obtain ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩ := L
  dsimp only at hL
  subst hL
  letI hG : HeapGS .hasLC GF := ⟨G, ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩
  haveI htb : ThreadBoundLe GF (2 ^ 28) := ⟨hT⟩
  have hb : receiptBound GF ≤ 2 ^ 64 ∧ threadBound GF ≤ 2 ^ 31 := by
    have := hRB.receiptBound_le
    have h2 : threadBound GF ≤ 2 ^ 28 := hT
    constructor <;> omega
  unfold rsrvPc
  iintro ⟨Hgs, Hgen⟩ Htok
  imod rg_boot K j $$ Hgen with ⟨%rg, #Hsh, #Hinv, Hmain, Hkeep⟩
  imodintro
  isplitl [Hgs Hmain Htok]
  · iapply (Hwp Lexts Lheap Lgs Lthr Lcr rg htb hb) $$ [Htok Hmain] Hgs
    iframe Hsh Hinv Hmain Htok
  · iintro %L' %V' #Hcr Hos' Hrest Hgs' Hlc
    imod rg_crash K j rg L' V' $$ [Hkeep Hsh Hlc Hcr Hrest Hos'] with Hg'
    · iframe Hkeep Hsh Hlc Hcr
      isplitl [Hrest]
      · iapply (show Fs.crashRest (fun _ _ => True) (Fs.gooseOsGS (L := hG.goose_localGS)) (Fs.gooseOsGS (L := L')) [] false V' ⊢
            Fs.crashRest (fun _ _ => True) (Fs.gooseOsGS (L := hG.goose_localGS)) (Fs.gooseOsGS (L := nextL L')) [] false V'
          from by with_unfolding_all exact .rfl)
        iexact Hrest
      iapply (show Fs.osInv (L := L') ⊢ Fs.osInv (L := nextL L') from by with_unfolding_all exact .rfl)
      iexact Hos'
    imodintro
    iframe Hgs' Hg'

end first

section progs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [HasExt reflectExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [rsrv_sem : github_com.hashicorp.raft.examples.hraftnet.rserver.Assumptions] [π : NetProtoGS]

/-- `rserver`'s own package table gives its import closure's `isPkgInit`s. -/
theorem bootG_rserver : rserver.BootG (rserver.getIsPkgInit (GF := GF)) := by
  constructor <;> rfl

-- Finish the program after the deployment's check returned `false`.
set_option hygiene false in
local macro "bad_finish" : tactic => `(tactic|
  repeat' (first
    | (ipureintro; rfl)
    | (iapply HΦ; itrivial)
    | wp_auto))

/-- **Server `i`'s machine on a malformed deployment** (see the file header), given `WellFormed`'s spec. -/
theorem wp_rserverProg_bad_of [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (wp_WellFormed : hraftnet.WellFormed.spec (GF := GF) (hG := hG))
    (d : hraft_dist.Deployment) (hd : ¬ d.WF) (i : Nat) :
    ⊢ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗ WP (hraft_dist.rserverProg d i) @ Stuckness.NotStuck; ⊤
      {{ v, ⌜v = #()⌝ }} := by
  iintro Hgs
  unfold hraft_dist.rserverProg
  ihave Hown := ownInitializing_of_empty (rserver.gOff rserver.bootS1 (rserver.getIsPkgInit (GF := GF))) $$ Hgs
  wp_apply (rserver.boot_rserver bootG_rserver) $$ Hown as ⟨-, #Hkp, -⟩
  wp_pures
  wp_bind (hraft_dist.deploymentLit d)
  iapply hraft_dist.wp_deploymentLit
  iintro %v #Hrepr
  ihave #Hhp : (isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet) $$ []
  · iPkgInit
  wp_func_call
  wp_call
  try wp_auto
  wp_apply wp_WellFormed v d $$ [Hrepr]
  · iframe #
  rw [decide_eq_false hd]
  bad_finish

variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

/-- **Server `i`'s machine in a generation** (raft server `i + 1`; see the file header), from the generation's
resources, given `ServerR`'s spec. -/
theorem wp_rserverProg [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (wp_ServerR : ServerR.spec (GF := GF) (hG := hG))
    [htb : ThreadBoundLe GF (2 ^ 28)] (K : HCluster GF) (i : Nat) (hi : i < K.D.ns) (rg : RG)
    (hb : receiptBound GF ≤ 2 ^ 64 ∧ threadBound GF ≤ 2 ^ 31) :
    ⊢ srvShareP K (i + 1) -∗ threadTok -∗ rgInv K (i + 1) rg -∗ rgMain rg -∗ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗
      WP (hraft_dist.rserverProg K.D i) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro #Hsh Htok #Hinv Hmain Hgs
  unfold hraft_dist.rserverProg
  ihave Hown := ownInitializing_of_empty (rserver.gOff rserver.bootS1 (rserver.getIsPkgInit (GF := GF))) $$ Hgs
  wp_apply (rserver.boot_rserver bootG_rserver) $$ Hown as ⟨-, #Hkp, Hcu⟩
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
  rw [show hraftDataDir = rDir from rfl]
  wp_apply wp_ServerR htb K v i rg hi $$ [Hcu Htok Hmain]
  · iframe #
    iframe Htok Hmain
    isplitl [Hcu]
    · unfold srvBoot
      iframe Hmu Hcu Hse Hlog
    ipureintro; exact hb
  ipureintro; rfl

end progs

section crashBoot
attribute [local instance] kvraftExts kvraftExtsSemantics kvraftExtsInterp kvraftExts_hasNet kvraftExts_hasReflect kvraftExts_hasClock kvraftExts_hasFs
variable [GoGlobalContext] {GF : BundledGFunctors} [hPre : GooseGpreS GF]
variable [lctx : GoLocalContext] [sem : go.Semantics]
variable [rsrv_sem : github_com.hashicorp.raft.examples.hraftnet.rserver.Assumptions]

set_option maxHeartbeats 4000000 in
/-- **Every generation of server `i`'s machine** (raft server `i + 1`; see the file header), given `ServerR`'s
spec at every heap of the statement's Go context (the kit's Link). -/
theorem rsrvPc_crashBoot_spec [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS] [hRB : ReceiptBoundLe GF (2 ^ 62)]
    (K : HCluster GF) (i : Nat) (hi : i < K.D.ns)
    (HS : ∀ (Lexts : Exts.LocalGS _ GooseInterp.interps GF) (Lheap : NaHeapGS Loc val GF)
        (Lgs : GoStateGS GF) (Lthr : ThreadGS GF) (Lcr : CrashGS GF),
      letI : HeapGS .hasLC GF := ⟨G, ⟨Lexts, lctx, Lheap, Lgs, Lthr, Lcr⟩⟩
      ThreadBoundLe GF (2 ^ 28) → ServerR.spec (GF := GF)) :
    CrashBootWpT hraftThreadBound (hraft_dist.rserverProg K.D i) (rsrvPc K (i + 1)) := by
  refine rsrvPc_crashBoot_of K (i + 1) _ ?_
  intro Lexts Lheap Lgs Lthr Lcr rg htb hb
  letI : HeapGS .hasLC GF := ⟨G, ⟨Lexts, lctx, Lheap, Lgs, Lthr, Lcr⟩⟩
  iintro ⟨Hs, Ht, Hi, Hm⟩ Hgs
  iapply (wp_rserverProg (HS Lexts Lheap Lgs Lthr Lcr htb) K i hi rg hb) $$ Hs Ht Hi Hm Hgs

/-- **Every generation of server `i`'s machine on a malformed deployment** (see the file header), given
`WellFormed`'s spec at every heap of the statement's Go context (the kit's Link). -/
theorem rserverBad_crashBoot_of [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS]
    (d : hraft_dist.Deployment) (hd : ¬ d.WF) (i : Nat)
    (HW : ∀ (Lexts : Exts.LocalGS _ GooseInterp.interps GF) (Lheap : NaHeapGS Loc val GF)
        (Lgs : GoStateGS GF) (Lthr : ThreadGS GF) (Lcr : CrashGS GF),
      letI : HeapGS .hasLC GF := ⟨G, ⟨Lexts, lctx, Lheap, Lgs, Lthr, Lcr⟩⟩
      hraftnet.WellFormed.spec (GF := GF)) :
    CrashBootWpT hraftThreadBound (hraft_dist.rserverProg d i)
      (fun L : GooseLocalGS GF => ownGoState (hG := L.goose_go_stateGS) ∅) := by
  intro L hL _
  obtain ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩ := L
  dsimp only at hL
  subst hL
  letI hG : HeapGS .hasLC GF := ⟨G, ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩
  iintro Hgs -
  imodintro
  isplitl [Hgs]
  · iapply (wp_rserverProg_bad_of (HW Lexts Lheap Lgs Lthr Lcr) d hd i) $$ Hgs
  · iintro %L' %V' - - - Hgs' -
    imodintro
    iexact Hgs'

end crashBoot

section final
attribute [local instance] kvraftExts kvraftExtsSemantics kvraftExtsInterp kvraftExts_hasNet kvraftExts_hasReflect kvraftExts_hasClock kvraftExts_hasFs
variable [GoGlobalContext] {GF : BundledGFunctors} [hPre : GooseGpreS GF]
variable [lctx : GoLocalContext] [sem : go.Semantics]
variable [rsrv_sem : github_com.hashicorp.raft.examples.hraftnet.rserver.Assumptions] [bvi : go.BasicIntoValInj]

/-- **Every generation of server `i`'s machine** (`CrashBootWpT`, over the kit's linked `ServerR`). -/
theorem rsrvPc_crashBoot [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS] [hRB : ReceiptBoundLe GF (2 ^ 62)]
    (K : HCluster GF) (i : Nat) (hi : i < K.D.ns) :
    CrashBootWpT hraftThreadBound (hraft_dist.rserverProg K.D i) (rsrvPc K (i + 1)) :=
  rsrvPc_crashBoot_spec K i hi (fun Lexts Lheap Lgs Lthr Lcr htb =>
    letI : HeapGS .hasLC GF := ⟨G, ⟨Lexts, lctx, Lheap, Lgs, Lthr, Lcr⟩⟩
    EtcdGrove.hraftnet.rserver.wp_ServerR)

/-- **Every generation of server `i`'s machine on a malformed deployment** (`CrashBootWpT`, over the kit's linked
`WellFormed`). -/
theorem rserverBad_crashBoot [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS]
    (d : hraft_dist.Deployment) (hd : ¬ d.WF) (i : Nat) :
    CrashBootWpT hraftThreadBound (hraft_dist.rserverProg d i)
      (fun L : GooseLocalGS GF => ownGoState (hG := L.goose_go_stateGS) ∅) :=
  rserverBad_crashBoot_of d hd i (fun Lexts Lheap Lgs Lthr Lcr =>
    letI : HeapGS .hasLC GF := ⟨G, ⟨Lexts, lctx, Lheap, Lgs, Lthr, Lcr⟩⟩
    EtcdGrove.hraftnet.wp_WellFormed)

end final

section finalProgs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [HasExt reflectExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [rsrv_sem : github_com.hashicorp.raft.examples.hraftnet.rserver.Assumptions] [π : NetProtoGS]

/-- **Server `i`'s machine on a malformed deployment** (over the kit's linked `WellFormed`). -/
theorem wp_rserverProg_bad [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (d : hraft_dist.Deployment) (hd : ¬ d.WF) (i : Nat) :
    ⊢ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ -∗ WP (hraft_dist.rserverProg d i) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} :=
  wp_rserverProg_bad_of EtcdGrove.hraftnet.wp_WellFormed d hd i

end finalProgs

end github_com.hashicorp.raft.examples.hraftnet.rserver

end Perennial
