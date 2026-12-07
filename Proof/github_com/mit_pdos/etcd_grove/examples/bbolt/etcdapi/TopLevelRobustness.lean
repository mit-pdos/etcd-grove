/- Lean-first (no Rocq counterpart).

# `bbolt/etcdapi`: the top-level robustness result, proved (DRAFT, #88 W4c/W4d)

`bbolt_etcd_robust`, stated in
`Spec/github_com/mit_pdos/etcd_grove/examples/bbolt/etcdapi/TopLevelRobustness.lean`, by the design of
`notes/bbolt-etcdapi-proof.md`, "W4 design":

* the transfer to the statement's semantics (`NetFs.kvraftExts_robust`, `GooseLang/Ext/NetFs/EnvTransfer.lean`):
  a proof of `Robust` over `kvraftExtsWithS etcdSQ bbolt.BoltCrashDb` (the file extension restricted by the
  environment assumptions);
* the adequacy theorem `Net.robust_of_dist_crash_adequacy_fsT` at the crash premise `bbolt.BoltCrashDb`,
  no other crash rest, the thread bound `etcdapiThreads`, the step bound `etcdapiStepBound`, and the
  addresses `[d.server]` if it is valid, else none;
* the start (`Hstart`): the net library's registry and slot map, the workload's global ghost state
  (`etcdapiGS_alloc`, at a local state of the context, moved to every generation by `rfl`: it reads only
  the global ghost state; if the context has no local state, no machine runs, as `S5Interim`'s
  `peerAddrG_set`), the server's address set to the conversation protocol if it is valid;
* the server machine (`srvBootWp`): each generation runs the package's initializer and `Server` (its spec,
  `wp_Server`), from `srvPre` (the global invariants, the address, a server generation `srvGen`, the empty
  package state); a crash gives the next generation's `srvPre` by `srvCrash_law_holds`; the first
  generation's is `srvGen0_alloc`'s, from the file start resources and the statement's start condition;
* the checker machine (`chkBootWp`): the initializer and `Check` (`wp_Check`), from the global invariants,
  the checker's start, the address and the level-`0` part of the main thread's token.

A note on the local context: the go-level semantics instance `go.Semantics` is the statement's, at its
local context `lctx`; each generation's ghost state `L` has `L.goose_go_local_context = lctx`, which the
bridge gives in the WP but not in the crash update's new generation. The generations' resources are stated
at `Lc L := { L with goose_go_local_context := lctx }` (the same as `L` once its context is `lctx`, and
the same ghost names always).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.TopLevelRobustness
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Link
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Start
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.InitLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.PkgTable
public import Proof.runtime.InitEmpty
public import GooseLang.Ext.NetFs.EnvTransfer
public import GooseLang.Ext.Fs.FsNoErr
public import Net.Statement.DistCrashAdequacy

@[expose] public section

noncomputable section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net Robustness NetFs

/-! ## The proof's semantics: `kvraftExtsWithS etcdSQ bbolt.BoltCrashDb` -/

/-- The proof's crash interpretation. -/
@[reducible] def eCrash : letI := kvraftExts; letI := etcdapiSemantics; letI := kvraftExtsInterp;
    GooseCrashInterp :=
  kvraftExtsCrashInterpS etcdSQ bbolt.BoltCrashDb

set_option linter.defProp false in
@[reducible] def eHasNet : letI := kvraftExts; letI := etcdapiSemantics; letI := kvraftExtsInterp;
    HasExt Net.netExt :=
  kvraftExtsWithS_hasNet etcdSQ bbolt.BoltCrashDb

set_option linter.defProp false in
@[reducible] def eHasFs : letI := kvraftExts; letI := etcdapiSemantics; letI := kvraftExtsInterp;
    letI := etcdapiFsSem; HasExt Fs.fsExt :=
  kvraftExtsWithS_hasFs etcdSQ bbolt.BoltCrashDb

set_option linter.defProp false in
@[reducible] def eHasReflect : letI := kvraftExts; letI := etcdapiSemantics; letI := kvraftExtsInterp;
    HasExt reflectExt :=
  kvraftExtsWithS_hasReflect etcdSQ bbolt.BoltCrashDb

set_option linter.defProp false in
@[reducible] def eHasClock : letI := kvraftExts; letI := etcdapiSemantics; letI := kvraftExtsInterp;
    HasExt clockExt :=
  kvraftExtsWithS_hasClock etcdSQ bbolt.BoltCrashDb

attribute [local instance] kvraftExts etcdapiSemantics kvraftExtsInterp etcdapiFsSem eCrash eHasNet
  eHasFs eHasReflect eHasClock GooseGlobalGS.gooseInvGS

theorem eFsSemOk : Fs.FsSemOk :=
  Fs.fsSemWithS_ok etcdSQ bbolt.BoltCrashDb (Fs.noIoErr_noMapLockErr_keeps allIo allIo)

attribute [local instance] eFsSemOk

/-- The file system does not fail (`Server.spec`'s premise): `etcdSQ` on every step. -/
theorem eFsNoErr : Fs.FsNoErr := by
  haveI : Fs.FsStepSat etcdSQ := Fs.fsSemWithS_sat etcdSQ bbolt.BoltCrashDb
  haveI : Fs.FsStepSat (Fs.NoIoErr allIo) := Fs.fsStepSat_and_left (Fs.NoIoErr allIo) (Fs.NoMapLockErr allIo)
  haveI : Fs.FsStepSat (Fs.NoMapLockErr allIo) :=
    Fs.fsStepSat_and_right (Fs.NoIoErr allIo) (Fs.NoMapLockErr allIo)
  exact Fs.fsNoErr_of allIo (fun _ _ => trivial) (fun _ => trivial)

/-- The deployment's addresses: the server's, if valid. -/
def etcdapiAddrs (d : Deployment) : List GoString := if addrOk d.server then [d.server] else []

theorem etcdapiAddrs_nodup (d : Deployment) : (etcdapiAddrs d).Nodup := by
  unfold etcdapiAddrs; split <;> simp

theorem etcdapiAddrs_ok (d : Deployment) : ∀ a ∈ etcdapiAddrs d, addrOk a = true := by
  unfold etcdapiAddrs; split
  · intro a ha; rw [List.mem_singleton] at ha; subst ha; assumption
  · intro a ha; cases ha

/-! ## The machines' resources -/

section res
variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [psem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable {GF : BundledGFunctors} [G : GooseGlobalGS .hasLC GF]
variable [eg : EtcdapiGS] [π : NetProtoGS] [σ : NetSlotGS]

/-- A local state of the context, at the statement's local context. -/
@[reducible] def Lc (L : GooseLocalGS GF) : GooseLocalGS GF := { L with goose_go_local_context := lctx }

/-- The server's address, as `Server.spec` and `Check.spec` take it. -/
def addrA (L : GooseLocalGS GF) (d : Deployment) : IProp GF :=
  iprop(⌜addrOk d.server = false⌝ ∨ etcdapiAddr (hG := ⟨G, Lc L⟩) d.server)

instance addrA_persistent (L : GooseLocalGS GF) (d : Deployment) : Persistent (addrA L d) := by
  unfold addrA; infer_instance

/-! The workload's global resources read only the global ghost state: they move between local states. -/

theorem logCtx_move (L₁ L₂ : GooseLocalGS GF) : logCtx (hG := ⟨G, L₁⟩) ⊢ logCtx (hG := ⟨G, L₂⟩) :=
  BIBase.Entails.rfl

theorem clkCtx_move (L₁ L₂ : GooseLocalGS GF) : clkCtx (hG := ⟨G, L₁⟩) ⊢ clkCtx (hG := ⟨G, L₂⟩) :=
  BIBase.Entails.rfl

theorem chkStart_move (L₁ L₂ : GooseLocalGS GF) :
    chkStart (hG := ⟨G, L₁⟩) ⊢ chkStart (hG := ⟨G, L₂⟩) :=
  BIBase.Entails.rfl

theorem addrA_move (L₁ L₂ : GooseLocalGS GF) (d : Deployment) : addrA L₁ d ⊢ addrA L₂ d :=
  BIBase.Entails.rfl

/-- `addrA`, unfolded at a local state `L₂` (the specs' form). -/
theorem addrA_at (L₁ L₂ : GooseLocalGS GF) (d : Deployment) :
    addrA L₁ d ⊢ iprop(⌜addrOk d.server = false⌝ ∨ etcdapiAddr (hG := ⟨G, L₂⟩) d.server) :=
  BIBase.Entails.rfl

/-- **A server generation's precondition** (`Pc`): the global invariants, the address, a server
generation `srvGen` at some generation number, the empty package state. -/
def srvPre (d : Deployment) (L : GooseLocalGS GF) : IProp GF :=
  iprop(logCtx (hG := ⟨G, Lc L⟩) ∗ clkCtx (hG := ⟨G, Lc L⟩) ∗ addrA L d ∗
    (∃ g, srvGen (Lc L) d.dir g) ∗ ownGoState (hG := L.goose_go_stateGS) ∅)

/-- **The checker's share** (`Ps`): the global invariants, the checker's start, the address. -/
def chkPre (L₀ : GooseLocalGS GF) (d : Deployment) : IProp GF :=
  iprop(logCtx (hG := ⟨G, Lc L₀⟩) ∗ clkCtx (hG := ⟨G, Lc L₀⟩) ∗ chkStart (hG := ⟨G, Lc L₀⟩) ∗
    addrA L₀ d)

end res

/-! ## The start: the address -/

section addr
variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [psem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [G : GooseGlobalGS .hasLC kvraftGF]
variable [eg : EtcdapiGS] [π : NetProtoGS] [σ : NetSlotGS]

/-- **The server's address, set** (if valid) to the conversation protocol (`reqP`, `ansP`, at a local
state `Lc L₀` of the context: they read only the global ghost state). -/
theorem addrA_set (d : Deployment) (L₀ : GooseLocalGS kvraftGF) :
    ⊢ regCtx (Gg := G) -∗ depSlotsCtx (Gg := G) -∗ ([∗list] a ∈ etcdapiAddrs d, addrUnset (Gg := G) a) ={⊤}=∗
      addrA L₀ d := by
  iintro #Hreg #Hsl Hs
  unfold etcdapiAddrs at *
  unfold addrA
  by_cases ha : addrOk d.server = true
  · rw [if_pos ha]
    icases BigSepL.bigSepL_cons.1 $$ Hs with ⟨Ha, -⟩
    letI hG0 : HeapGS .hasLC kvraftGF := ⟨G, Lc L₀⟩
    imod addr_set_proto (Gg := G) ⊤ d.server (reqP (hG := hG0)) (ansP (hG := hG0)) $$ Hreg Ha with #Hp
    imodintro
    iright
    unfold etcdapiAddr
    iframe Hp Hsl
  · imodintro
    ileft
    ipureintro
    simpa using ha

end addr

/-! ## The server machine -/

section server
variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [psem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [G : GooseGlobalGS .hasLC kvraftGF]
variable [eg : EtcdapiGS] [π : NetProtoGS] [σ : NetSlotGS]

/-- A generation's mapped-cells invariant, at `Lc L` (the same resource: only the context differs). -/
theorem osInv_Lc (L : GooseLocalGS kvraftGF) : Fs.osInv (L := L) ⊢ Fs.osInv (L := Lc L) :=
  BIBase.Entails.rfl

/-- A crash's rest, its new generation at `Lc L` (the same resource). -/
theorem crashRest_Lc (L₁ L : GooseLocalGS kvraftGF) (V' : Fs.Hist) :
    Fs.crashRest bbolt.BoltCrashDb (Fs.gooseOsGS (L := L₁)) (Fs.gooseOsGS (L := L)) [] false V' ⊢
      Fs.crashRest bbolt.BoltCrashDb (Fs.gooseOsGS (L := L₁)) (Fs.gooseOsGS (L := Lc L)) [] false V' :=
  BIBase.Entails.rfl

open github_com.mit_pdos.etcd_grove.examples.bbolt in
/-- **The server machine's boot program is safe in every generation**, from `srvPre`: the package's
initializer and `Server` (`wp_Server`); after a crash, the next generation's `srvPre` by `srvCrash_law_holds`. -/
theorem srvBootWp (d : Deployment) (env : GoString → GoString) :
    CrashBootWpGT (GF := kvraftGF) bbolt.BoltCrashDb (fun _ _ => iprop(emp)) etcdapiThreads 0 etcdapiStepBound
      (etcdapi.initialize' #() ;; (@! etcdapi.Server) (deploymentLit d)) env (srvPre d) := by
  intro L hL _ _ hrb hT
  obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
  simp only at hL
  subst lc
  letI hG : HeapGS .hasLC kvraftGF := ⟨G, ⟨fl, lctx, nh, gs, th, cr⟩⟩
  unfold srvPre
  iintro ⟨#Hlog, #Hclk, #HA, ⟨%g, Hgen⟩, Hgs⟩ Htok
  iunfold srvGen at Hgen
  icases Hgen with ⟨%sn, %R, %dq, #Hctx, Hboot, Hdead, #Hshi, Hpath, %Hroot⟩
  imodintro
  isplitl [Hboot Hgs Htok]
  · -- the generation's program
    ihave Hown := ownInitializing_of_empty
      (github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.getIsPkgInit (GF := kvraftGF)) $$ Hgs
    wp_apply (github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.wp_initialize' _
      github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.getIsPkgInit_wf) $$ Hown as ⟨-, #Hpkg⟩
    haveI : ThreadBoundLe kvraftGF (2 ^ 30 - 1) := ⟨by rw [hT]; unfold etcdapiThreads rwmutexMaxReaders; omega⟩
    haveI : ReceiptBoundLe kvraftGF (2 ^ 63) := ⟨by unfold etcdapiStepBound at hrb; omega⟩
    have h3 : 3 ≤ threadBound kvraftGF := by
      show 3 ≤ @ThreadGS.threadBound kvraftGF _
      rw [hT]; decide
    simp only [deploymentLit]
    wp_pures
    wp_apply (wp_Server (d := ⟨d.server, d.dir⟩) g sn h3 eFsNoErr) $$ [Hboot]
    · ihave #HA' := addrA_at _ ⟨fl, lctx, nh, gs, th, cr⟩ d $$ HA
      iframe Hlog Hclk Hctx
      isplitl [Hboot]
      · iexact Hboot
      iexact HA'
    ipureintro; rfl
  · -- the crash: the next generation
    iintro %L' %V' Hcr #Hosi' Hrest - Hgs' Hlc
    -- the new generation's resources at `Lc L'` (the same file resources: only the context differs)
    ihave #Hosi'' := osInv_Lc L' $$ Hosi'
    ihave Hrest' := crashRest_Lc ⟨fl, lctx, nh, gs, th, cr⟩ L' V' $$ Hrest
    imod srvCrash_law_holds bbolt.BoltCrashDb ⟨fl, lctx, nh, gs, th, cr⟩ (Lc L') (_semL := sem) (_semL' := sem) V' g sn d.dir R dq (fun _ _ h => h)
      $$ Hlog Hctx Hdead Hlc Hcr Hshi Hpath [] Hosi'' Hrest'
      with ⟨%sn', %Dx, %hsn, #Hctx', Hboot', Hdead', #Hshi', Hpath', -⟩
    · ipureintro; exact Hroot
    ihave #Hlog' := logCtx_move (Lc ⟨fl, lctx, nh, gs, th, cr⟩) (Lc L') $$ Hlog
    ihave #Hclk' := clkCtx_move (Lc ⟨fl, lctx, nh, gs, th, cr⟩) (Lc L') $$ Hclk
    ihave #HA' := addrA_move ⟨fl, lctx, nh, gs, th, cr⟩ L' d $$ HA
    imodintro
    iframe Hlog' Hclk' HA' Hgs'
    iexists g + 1
    unfold srvGen
    iexists sn', R, dq
    iframe Hctx' Hboot' Hdead' Hshi' Hpath'
    ipureintro; rw [hsn]; exact Hroot

/-- **The server machine's first generation** (the bridge's first-start wand): `srvGen0_alloc` from the
file start resources, the statement's start condition and `eg.gen`'s half. -/
theorem srvFirst (d : Deployment) (st : Fs.OsState) (hinit : Fs.FsInit st)
    (hroot : d.dir ∈ st.fs.roots.map (·.1)) (hemp : ∀ c, st.lookup (joinPath d.dir [c]) = none)
    (L₀ L : GooseLocalGS kvraftGF) (hL : L.goose_go_local_context = lctx) :
    ⊢ logCtx (hG := ⟨G, Lc L₀⟩) -∗ clkCtx (hG := ⟨G, Lc L₀⟩) -∗ addrA L₀ d -∗
      ghostVar eg.gen (1 : Qp).half ((0, [], 0) : Nat × List Ev × Nat) -∗
      fsStartResG L st -∗ ownGoState (hG := L.goose_go_stateGS) ∅ ={⊤}=∗
        srvPre d L := by
  obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
  simp only at hL
  subst lc
  iintro #Hlog #Hclk #HA Hgen Hst Hgs
  iunfold fsStartResG at Hst
  icases Hst with ⟨#Hosi, -, Hsh⟩
  imod srvGen0_alloc ⟨fl, lctx, nh, gs, th, cr⟩ (_semL := sem) st d.dir hinit hroot hemp $$ Hosi Hsh Hgen with Hg
  ihave #Hlog' := logCtx_move (Lc L₀) (Lc ⟨fl, lctx, nh, gs, th, cr⟩) $$ Hlog
  ihave #Hclk' := clkCtx_move (Lc L₀) (Lc ⟨fl, lctx, nh, gs, th, cr⟩) $$ Hclk
  ihave #HA' := addrA_move L₀ ⟨fl, lctx, nh, gs, th, cr⟩ d $$ HA
  imodintro
  unfold srvPre
  iframe Hlog' Hclk' HA' Hgs
  iexists 0
  iexact Hg

end server

/-! ## The checker machine -/

section checker
variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [psem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [G : GooseGlobalGS .hasLC kvraftGF]
variable [eg : EtcdapiGS] [π : NetProtoGS] [σ : NetSlotGS]

open github_com.mit_pdos.etcd_grove.examples.bbolt in
/-- **The checker machine's boot program is safe**, from `chkPre`: the package's initializer and `Check`
(`wp_Check`), with the level-`0` part of the main thread's token. -/
theorem chkBootWp (d : Deployment) (σc : state) (L₀ : GooseLocalGS kvraftGF) :
    DistBootWpSLT (GF := kvraftGF) etcdapiThreads 0 etcdapiStepBound
      (etcdapi.initialize' #() ;; (@! etcdapi.Check) (deploymentLit d)) σc (chkPre L₀ d) := by
  intro hG hGG hctx _ hrb hT
  obtain ⟨G', ⟨fl, lc, nh, gs, th, cr⟩⟩ := hG
  dsimp only at hGG
  change lc = lctx at hctx
  subst G' lc
  letI hG : HeapGS .hasLC kvraftGF := ⟨G, ⟨fl, lctx, nh, gs, th, cr⟩⟩
  unfold chkPre
  iintro ⟨#Hlog, #Hclk, Hchk, #HA⟩ - Hgs Htok
  ihave #Hlog' := logCtx_move (Lc L₀) ⟨fl, lctx, nh, gs, th, cr⟩ $$ Hlog
  ihave #Hclk' := clkCtx_move (Lc L₀) ⟨fl, lctx, nh, gs, th, cr⟩ $$ Hclk
  ihave #HA' := addrA_at L₀ ⟨fl, lctx, nh, gs, th, cr⟩ d $$ HA
  ihave Hchk' := chkStart_move (Lc L₀) ⟨fl, lctx, nh, gs, th, cr⟩ $$ Hchk
  imodintro
  ihave Hown := ownInitializing_of_empty
    (github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.getIsPkgInit (GF := kvraftGF)) $$ Hgs
  wp_apply (github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.wp_initialize' _
    github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.getIsPkgInit_wf) $$ Hown as ⟨-, #Hpkg⟩
  haveI : ThreadBoundLe kvraftGF (2 ^ 30) := ⟨by rw [hT]; unfold etcdapiThreads rwmutexMaxReaders; omega⟩
  haveI : ReceiptBoundLe kvraftGF (2 ^ 60) := ⟨by unfold etcdapiStepBound at hrb; omega⟩
  icases (threadTok_level0 (GF := kvraftGF)).1 $$ Htok with ⟨Hl0, -⟩
  simp only [deploymentLit]
  wp_pures
  wp_apply (wp_Check (d := ⟨d.server, d.dir⟩)) $$ [Hchk' Hl0]
  · iframe Hlog' Hclk' Hchk' Hl0
    iexact HA'
  iintro ⟨-, -⟩
  ipureintro; rfl

end checker

/-! ## The top-level result -/

/-- **bbolt, used as etcd's backend uses it, is robust** (the statement's file header). -/
theorem bbolt_etcd_robust : bbolt_etcd_robust.spec := by
  intro _ lctx sem psem d σs σc g ⟨hroot, hemp⟩
  refine kvraftExts_robust etcdSQ bbolt.BoltCrashDb ?_
  intro hfresh hig hil
  have hI := kvraftExts_initR etcdSQ bbolt.BoltCrashDb g (crashing d σs) (stable d σc)
  have hFs : Fs.FsInit (fsOf σs) := (hI hig hil).2.2 _ (List.mem_singleton_self _)
  refine robust_of_dist_crash_adequacy_fsT (GF := kvraftGF) bbolt.BoltCrashDb (fun _ _ => iprop(emp))
    (kvraftExts_crashStart_splitS etcdSQ bbolt.BoltCrashDb) (etcdapiAddrs d) (crashing d σs) (stable d σc) g
    etcdapiThreads etcdapiStepBound 0 (Nat.zero_le _) (etcdapiAddrs_nodup d) (etcdapiAddrs_ok d) hI ?_
    hfresh hig hil
  intro G _ _
  iintro Hs
  imod netProto_alloc (Gg := G) ⊤ with ⟨%π, #Hreg⟩
  imod depSlots_alloc (Gg := G) (π := π) ⊤ with ⟨%σ, #Hsl⟩
  by_cases hL : Nonempty (GooseLocalGS kvraftGF)
  case neg =>
    -- no local state: no machine runs
    imodintro
    iexists (fun _ _ => iprop(True)), (fun _ => iprop(emp))
    isplitr
    · ipureintro; intro _ _ _ L; exact absurd ⟨L⟩ hL
    isplitr
    · ipureintro; intro _ _ _ hG; exact absurd ⟨hG.goose_localGS⟩ hL
    isplitr
    · simp only [crashing]
      iapply BigSepL.bigSepL_cons.2
      isplitr
      · iintro %L; exact absurd ⟨L⟩ hL
      iapply BigSepL.bigSepL_nil.2; iempintro
    · simp only [stable]
      iapply BigSepL.bigSepL_cons.2
      isplitr
      · iempintro
      iapply BigSepL.bigSepL_nil.2; iempintro
  obtain ⟨L₀⟩ := hL
  letI hG0 : HeapGS .hasLC kvraftGF := ⟨G, Lc L₀⟩
  imod etcdapiGS_alloc (hG := hG0) ⊤ with ⟨%eg, #Hlog, #Hclk, Hchk, Hgen⟩
  imod addrA_set (π := π) (σ := σ) (eg := eg) d L₀ $$ Hreg Hsl Hs with #HA
  imodintro
  iexists (fun _ L => srvPre (eg := eg) (π := π) (σ := σ) d L),
    (fun _ => chkPre (eg := eg) (π := π) (σ := σ) L₀ d)
  isplitr
  · ipureintro
    intro i m hm
    match i, hm with
    | 0, hm =>
      cases hm
      exact srvBootWp d _
  isplitr
  · ipureintro
    intro j m hm
    match j, hm with
    | 0, hm =>
      cases hm
      exact chkBootWp d σc L₀
  isplitl [Hgen]
  · simp only [crashing]
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hgen]
    · iintro %L %hL %_ Hst Hgs
      iapply srvFirst (eg := eg) (π := π) (σ := σ) d (fsOf σs) hFs hroot hemp L₀ L hL $$ Hlog Hclk HA Hgen Hst Hgs
    iapply BigSepL.bigSepL_nil.2; iempintro
  · simp only [stable]
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hchk]
    · unfold chkPre
      iframe Hlog Hclk Hchk HA
    iapply BigSepL.bigSepL_nil.2; iempintro

end bbolt_etcdapi
end EtcdGrove
end Perennial

#print axioms Perennial.EtcdGrove.bbolt_etcdapi.bbolt_etcd_robust
