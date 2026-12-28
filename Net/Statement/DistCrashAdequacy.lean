/-
**Perennial's distributed crash adequacy, restated as `Robust`** (etcd-dist stage D4c,
`notes/etcd-dist-plan.md` §12; proved, untrusted): `robust_of_dist_crash_adequacy` is an untrusted
corollary of `goose_dist_mixed_crash_adequacy` (`Perennial/GooseLang/DistAdequacy.lean`) that states its
conclusion as `Robust crashing stable g threads bound` (`Robustness/Statement.lean`), over any bundle of
extensions with the net extension and a crash interpretation. It generalizes `NetFsBridge.lean`'s
`robust_of_netFsBoot{,_addrs}` (the same corollary hard-wired to `[netExt, fsExt]` at `fs_semantics`),
which `DistCrashAdequacyKvnet.lean` re-derives from it (`robust_of_netFsBoot_addrs_of_adequacy`); etcd's
bundle `[idIssueExt, fsExt at etcdFsSem, netExt]` is an instance (`etcdstart/NetExtsCrash.lean`).

The deployments with no crashing machine (`DistBridgeExts.lean`'s `robust_of_distBootIL`, over
`goose_dist_adequacy`) are not derived from it: Perennial's mixed theorem needs a crash interpretation of
every extension (`GooseCrashInterp`) even when no machine crashes, which a bundle need not have (the issue
record on `lean` has none).

Two layers:

1. `robust_of_dist_crash_adequacy`: any list of extensions with the net extension and a crash interpretation
   (`GooseCrashInterp`). A crashing machine's generation is safe from its precondition, and gives it
   back for the next generation from the extensions' raw crash resources (`CrashBootWpE`:
   `extsCrashStart L L'`); its first generation's precondition comes from the raw start resources
   (`extsLocalStart`); a stable machine's obligation is `DistBootWpSL` (`DistBridgeExts.lean`). The
   step and thread bounds as `robust_of_distBootIL`: an execution of `n` steps is run at `max (n + 1) lo`
   receipts and one thread more.
2. `robust_of_dist_crash_adequacy_fs`: the list also has the Linux file extension, at any semantics with
   `FsSemOk` (`fs_semantics`, `etcdFsSem := fsSemWithS etcdSQ (fun _ _ => True)`, ...), and its crash
   resources split (`HC`) into the file extension's at some crash premise `Q` (`osLocalCrashStart Q`: the
   crash interpretation `fs_crash_interp` has `Q := True`, `fs_crash_interpS SQ Q` has `Q`) and the rest
   `X L L'` (the other extensions'). A crashing machine's generation then gets, after a crash, the
   cells' invariant of the new generation, the file system's crash rest (`crashRest Q`) and `X`
   (`CrashBootWpG Q X`), and its first generation the file start resources (`fsStartResG`, from
   `FsInit`).

Each layer has a form with `Robust`'s separate thread bound (`robust_of_dist_crash_adequacyT`,
`robust_of_dist_crash_adequacy_fsT`, over Perennial's `goose_dist_mixed_crash_adequacy_below`: the
logic's thread bound is the statement's `threads`, the receipt bound ranges up to `bound` alone), as
`DistBridgeExts.lean`'s `robust_of_distBootILT` for the all-stable bridge.

What the list must give, beyond the instances (`HasExt netExt`, `HasExt fsExt`, `GooseCrashInterp`,
`GooseGpreS GF`): `HC`, and the interpretations' conditions on the initial states with every crashing
machine's `FsInit` (`HI`), from `Robust`'s own premises (`extsInitGlobal`, `extsInitLocal`). Where the
file semantics states `FsInit` as its `initLocal` (`fs_semantics`) it follows from them; where it does
not (`fsSemWithS`, until D4a) the deployment's statement adds it.
-/
module

public import Perennial.GooseLang.DistAdequacy
public import Perennial.GooseLang.InitAdequacy
public import Perennial.Golang.Defn
public import GooseLang.Ext.Fs.Adequacy
public import Net.Statement.DistBridgeExts

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

namespace Net

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Robustness

/-! ## An extension's local start resources, out of the list's

As `hasExt_globalStart` (`DistBridgeExts.lean`), for the local ones. -/

/-- The local start resources of a list of extensions hold those of the extension at position `m`. -/
theorem extIn_localStart_get {GF : BundledGFunctors} {E : GooseExt} :
    {l : List GooseExt} → (m : ExtIn E l) → (Is : ExtTuple ExtInterp l) →
    (gs : Exts.LocalGS l Is GF) → (w : ExtsLocalState l) →
    Exts.localStart l Is gs w ⊢ (m.get Is).localStart (m.localGS gs) (m.get w)
  | _ :: _, .here, _, _, _ => sep_elim_left
  | _ :: _, .there m, Is, gs, w => sep_elim_right.trans (extIn_localStart_get m Is.2 gs.2 w.2)

theorem ExtInterp.localStart_cast {GF : BundledGFunctors} {X : GooseExt} {J K : ExtInterp X}
    (h : J = K) (x : J.LocalGS GF) (σ : X.LocalState) :
    J.localStart x σ =
      K.localStart (cast (congrArg (fun J : ExtInterp X => J.LocalGS GF) h) x) σ := by
  subst h; rfl

/-- **The local start resources of the extension `X`** of the program's list (`HasExt X`). -/
theorem hasExt_localStart [GooseExts] [GooseSemantics] [GooseInterp] {X : GooseExt}
    [ExtSemantics X] [I : ExtInterp X] [hX : HasExt X] {GF : BundledGFunctors}
    [L : GooseLocalGS GF] (w : ExtsLocalState exts) :
    extsLocalStart (GF := GF) w ⊢ I.localStart (extLocalGS X) (extLocal X w) := by
  have H := extIn_localStart_get hX.mem GooseInterp.interps L.gooseExtsLocalGS w
  rw [ExtInterp.localStart_cast hX.interp_eq'] at H
  exact H

/-- `localStart_fsEnv` for the environment's entries (`environ`, which `Fs.fsEnviron` reads). -/
theorem localStart_fsEnviron [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt]
    [HasExt Fs.fsExt] {GF : BundledGFunctors} [L : GooseLocalGS GF] (w : ExtsLocalState exts) :
    extsLocalStart (GF := GF) w ⊢
      ⌜(Fs.gooseOsGS (L := L)).environ = (extLocal Fs.fsExt w).environ⌝ ∗
        extsLocalStart (GF := GF) w := by
  have H0 : extsLocalStart (GF := GF) (L := L) w ⊢
      Fs.osLocalStart (Fs.gooseOsGS (L := L)) (extLocal Fs.fsExt w) :=
    hasExt_localStart (X := Fs.fsExt) w
  have H1 : extsLocalStart (GF := GF) (L := L) w ⊢
      ⌜(Fs.gooseOsGS (L := L)).environ = (extLocal Fs.fsExt w).environ⌝ :=
    H0.trans (by unfold Fs.osLocalStart; exact sep_elim_left)
  exact (and_intro H1 .rfl).trans persistent_and_sep_mp

/-- **The environment a machine is launched with, out of its start resources** (#80): with the Linux
extension in the list, the local start resources say the generation's environment (`Fs.gooseOsGS`'s
`env`, which `Fs.fsEnv` reads) is the machine's initial one (`Fs.osLocalStart`); the resources are kept. -/
theorem localStart_fsEnv [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt]
    [HasExt Fs.fsExt] {GF : BundledGFunctors} [L : GooseLocalGS GF] (w : ExtsLocalState exts) :
    extsLocalStart (GF := GF) w ⊢
      ⌜(Fs.gooseOsGS (L := L)).env = (extLocal Fs.fsExt w).env⌝ ∗ extsLocalStart (GF := GF) w :=
  (localStart_fsEnviron w).trans (sep_mono_left (pure_mono (congrArg Fs.envOf)))

attribute [local instance] GooseGlobalGS.gooseInvGS

/-! ## Layer 1: any list of extensions with the net extension and a crash interpretation -/

section adequacyE
variable [GooseExts] [GooseSemantics] [GooseInterp] [GooseCrashInterp] [HasExt netExt]
  [GoGlobalContext]
variable {GF : BundledGFunctors} [hPre : GooseGpreS GF]

/-- **A crashing machine's boot program `e` is safe from `P`, in every generation, from the
extensions' raw crash resources**: under every local ghost state `L` whose Go context is `lctx` (the
statement's, `Robust`'s `Fresh`), with the bounds of the logic (`lo ≤ receiptBound GF ≤ bound`, the
thread bound one more), from `P L` and its main thread's token, it returns `#()` and is not stuck, and
after a crash of its machine `P` holds again of the next generation `L'`, from `L`'s `crashed`, the
extensions' crash resources (`extsCrashStart L L'`), `L'`'s empty package state and a later credit. -/
def CrashBootWpE [lctx : GoLocalContext] [G : GooseGlobalGS .hasLC GF] (lo bound : Nat) (e : Expr)
    (P : GooseLocalGS GF → IProp GF) : Prop :=
  ∀ L : GooseLocalGS GF, L.goose_go_local_context = lctx →
    lo ≤ receiptBound GF → receiptBound GF ≤ bound →
    @ThreadGS.threadBound GF L.goose_threadGS = receiptBound GF + 1 →
    letI : HeapGS .hasLC GF := ⟨G, L⟩
    P L ⊢ threadTok ={⊤}=∗ WP e @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} ∗
      ∀ L' : GooseLocalGS GF, crashed (hC := L.goose_crashGS) -∗ extsCrashStart L L' -∗
        ownGoState (hG := L'.goose_go_stateGS) ∅ -∗ £ 1 ={⊤}=∗ P L'

/-- The precondition, in `goose_dist_mixed_crash_adequacy`, of crashing machine `i` in the generation
`L`: some `Q` for which its boot program is safe in every generation (`CrashBootWpE`), and `Q L`
(`NetFsBridge.lean`'s `crashPre`: `Q` is chosen in the start update). -/
def crashPreE [lctx : GoLocalContext] [G : GooseGlobalGS .hasLC GF] (lo bound : Nat)
    (crashing : List (Expr × state)) (i : Nat) (L : GooseLocalGS GF) : IProp GF :=
  iprop(∃ Q : GooseLocalGS GF → IProp GF,
    ⌜∀ m : Expr × state, crashing[i]? = some m → CrashBootWpE lo bound m.1 Q⌝ ∗ Q L)

/-- A crashing machine's first start in `goose_dist_mixed_crash_adequacy` (`nodeStart`, at `N + 1`
threads and `N` receipts): from the client's start of `Q` (every `L` of the statement's Go context, its
thread bound, from the extensions' local start resources and the empty package state), with `Q` safe in
every generation. -/
theorem nodeStart_of_crashBootE [lctx : GoLocalContext] [G : GooseGlobalGS .hasLC GF]
    (lo bound N : Nat) (hN : receiptBound GF = N) (crashing : List (Expr × state)) (i : Nat)
    (m : Expr × state) (hm : crashing[i]? = some m) (hf : Fresh lctx m.2)
    (Q : GooseLocalGS GF → IProp GF) (HQ : CrashBootWpE lo bound m.1 Q) :
    (∀ L : GooseLocalGS GF, ⌜L.goose_go_local_context = lctx⌝ -∗
        ⌜@ThreadGS.threadBound GF L.goose_threadGS = receiptBound GF + 1⌝ -∗
        extsLocalStart (L := L) m.2.world -∗ ownGoState (hG := L.goose_go_stateGS) ∅
        ={⊤}=∗ Q L) ⊢
      nodeStart (N + 1) m.2 (crashPreE lo bound crashing i) := by
  unfold nodeStart
  rw [hf.2.1]
  iintro H %L %hT %hL Hls Hgs
  imod H $$ %L %(hL.trans hf.1) %(by omega) Hls Hgs with HQL
  imodintro
  unfold crashPreE
  iexists Q
  iframe HQL
  ipureintro
  intro m' hm'
  rw [hm] at hm'
  cases hm'
  exact HQ

/-- **Distributed crash adequacy as `Robust`** (`goose_dist_mixed_crash_adequacy`'s corollary, see the
file header): over any list of extensions with the net extension
and a crash interpretation, with the interpretations' conditions on the initial states given from
`Robust`'s (`HI`), the deployment's addresses distinct and valid, and an update from the network's start
resources (every address unset) to
- for each crashing machine `i`, a precondition `Pc i` of its generations, with its boot program safe in
  every generation (`CrashBootWpE`) and its first generation's `Pc i L` from that generation's local
  start resources and empty package state, and
- for each stable machine `j`, a share `Ps j`, with its boot program safe from it and its whole start
  (`DistBootWpSL`),

gives `Robust crashing stable g threads bound`, for any thread bound; the update and the obligations get
`lo ≤ receiptBound GF ≤ bound`. -/
theorem robust_of_dist_crash_adequacy [lctx : GoLocalContext] (addrs : List GoString)
    (crashing stable : List (Expr × state)) (g : GlobalState) (threads bound lo : Nat)
    (hlo : lo ≤ bound) (Hnd : addrs.Nodup) (Hok : ∀ a ∈ addrs, addrOk a = true)
    (HI : extsInitGlobal g → (∀ m, m ∈ crashing ++ stable → extsInitLocal m.2 g) →
      extsInitgP g.globalWorld ∧ ∀ m, m ∈ crashing ++ stable → extsInitP m.2.world g.globalWorld)
    (Hstart : ∀ [GooseGlobalGS .hasLC GF], lo ≤ receiptBound GF → receiptBound GF ≤ bound →
      ⊢ ([∗list] a ∈ addrs, addrUnset a) ={⊤}=∗
        ∃ (Pc : Nat → GooseLocalGS GF → IProp GF) (Ps : Nat → IProp GF),
          ⌜∀ (i : Nat) (m : Expr × state), crashing[i]? = some m →
            CrashBootWpE lo bound m.1 (Pc i)⌝ ∗
          ⌜∀ (j : Nat) (m : Expr × state), stable[j]? = some m →
            DistBootWpSL lo bound m.1 m.2 (Ps j)⌝ ∗
          ([∗list] i ↦ m ∈ crashing, ∀ L : GooseLocalGS GF,
            ⌜L.goose_go_local_context = lctx⌝ -∗
            ⌜@ThreadGS.threadBound GF L.goose_threadGS = receiptBound GF + 1⌝ -∗
            extsLocalStart (L := L) m.2.world -∗
            ownGoState (hG := L.goose_go_stateGS) ∅ ={⊤}=∗ Pc i L) ∗
          [∗list] j ↦ _m ∈ stable, Ps j) :
    Robust crashing stable g threads bound := by
  intro hfresh hig hil n κs c hsteps hn i tp σ hi e he
  obtain ⟨Hig, Hil⟩ := HI hig hil
  have hfc : ∀ (k : Nat) (m : Expr × state), crashing[k]? = some m → m ∈ crashing ++ stable :=
    fun _ m hm => List.mem_append_left _ (List.mem_of_getElem? hm)
  have hfst : ∀ (k : Nat) (m : Expr × state), stable[k]? = some m → m ∈ crashing ++ stable :=
    fun _ m hm => List.mem_append_right _ (List.mem_of_getElem? hm)
  have Hlive : DistCrashThreadsBelow (crashing.map Prod.fst) (max (n + 1) lo + 1) n
      (distInit (crashing ++ stable) g) := by
    intro k κs' c' hk h j tp' σ' hj
    have := DistCrashThreadsBelow.of_single (boots := crashing.map Prod.fst) (n := n)
      (distInit_threads hfresh) k κs' c' hk h j tp' σ' hj
    omega
  have H := goose_dist_mixed_crash_adequacy (GF := GF) (max (n + 1) lo) (max (n + 1) lo + 1)
    crashing stable g (fun _ v => v = #()) (fun _ p h => intoVal_ne_PanicV () p h.symm) Hig Hil
    (fun i L => crashPreE lo bound crashing i L) ?_ ?_
    n κs c hsteps.nsteps (by omega) (fun m hm => (hfresh m hm).2.2) Hlive i tp σ hi
  · exact ⟨H.2.1 e he, H.2.2 e he⟩
  · -- the global setup, every crashing machine's first generation, every stable machine's WP
    intro G HN
    iintro Hg
    ihave Hnet := hasExt_globalStart (X := netExt) g.globalWorld $$ Hg
    ihave Hs := addrs_start (Gg := G) (extGlobal netExt g.globalWorld) addrs Hnd Hok $$ Hnet
    imod Hstart (by omega) (by omega) $$ Hs with ⟨%Pc, %Ps, %HPc, %HPs, Hc, Hst⟩
    imodintro
    isplitl [Hc]
    · iapply BigSepL.bigSepL_mono ?_ $$ Hc
      intro k m hm
      exact nodeStart_of_crashBootE lo bound (max (n + 1) lo) HN crashing k m hm
        (hfresh m (hfc k m hm)) (Pc k) (HPc k m hm)
    · iapply BigSepL.bigSepL_mono ?_ $$ Hst
      intro k m hm
      exact nodeWp_of_distBootSL lo bound (max (n + 1) lo) HN (by omega) (by omega) m.1 m.2 (Ps k)
        (hfresh m (hfst k m hm)) (HPs k m hm)
  · -- every generation of a crashing machine: its WP, and its next precondition
    intro hG HN HT k e' σ' Hes Hlctx
    obtain ⟨G, L⟩ := hG
    have hL : L.goose_go_local_context = lctx :=
      Hlctx.trans (hfresh (e', σ') (hfc k _ Hes)).1
    unfold crashPreE
    iintro ⟨%Q, %HQ, HQL⟩ Htok
    imod HQ (e', σ') Hes L hL (by omega) (by omega) (by omega) $$ HQL Htok with ⟨Hwp, Hcr⟩
    imodintro
    iframe Hwp
    iintro %L' Hcrd Hcs Hgs Hlc
    imod Hcr $$ %L' Hcrd Hcs Hgs Hlc with HQL'
    imodintro
    iexists Q
    iframe HQL'
    ipureintro
    exact HQ

/-! ### `Robust`'s separate thread bound (over `goose_dist_mixed_crash_adequacy_below`)

As `DistBridgeExts.lean`'s `robust_of_distBootILT` for the all-stable bridge: the logic's thread bound
is the statement's `threads`, and the receipt bound ranges up to `bound` alone. -/

/-- `CrashBootWpE` with the thread bound fixed (`threadBound = T`, `Robust`'s separate thread bound). -/
def CrashBootWpET [lctx : GoLocalContext] [G : GooseGlobalGS .hasLC GF] (T lo bound : Nat) (e : Expr)
    (P : GooseLocalGS GF → IProp GF) : Prop :=
  ∀ L : GooseLocalGS GF, L.goose_go_local_context = lctx →
    lo ≤ receiptBound GF → receiptBound GF ≤ bound →
    @ThreadGS.threadBound GF L.goose_threadGS = T →
    letI : HeapGS .hasLC GF := ⟨G, L⟩
    P L ⊢ threadTok ={⊤}=∗ WP e @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} ∗
      ∀ L' : GooseLocalGS GF, crashed (hC := L.goose_crashGS) -∗ extsCrashStart L L' -∗
        ownGoState (hG := L'.goose_go_stateGS) ∅ -∗ £ 1 ={⊤}=∗ P L'

/-- `crashPreE` at the thread bound `T`. -/
def crashPreET [lctx : GoLocalContext] [G : GooseGlobalGS .hasLC GF] (T lo bound : Nat)
    (crashing : List (Expr × state)) (i : Nat) (L : GooseLocalGS GF) : IProp GF :=
  iprop(∃ Q : GooseLocalGS GF → IProp GF,
    ⌜∀ m : Expr × state, crashing[i]? = some m → CrashBootWpET T lo bound m.1 Q⌝ ∗ Q L)

/-- `nodeStart_of_crashBootE` at the thread bound `T`. -/
theorem nodeStart_of_crashBootET [lctx : GoLocalContext] [G : GooseGlobalGS .hasLC GF]
    (T lo bound : Nat) (crashing : List (Expr × state)) (i : Nat)
    (m : Expr × state) (hm : crashing[i]? = some m) (hf : Fresh lctx m.2)
    (Q : GooseLocalGS GF → IProp GF) (HQ : CrashBootWpET T lo bound m.1 Q) :
    (∀ L : GooseLocalGS GF, ⌜L.goose_go_local_context = lctx⌝ -∗
        ⌜@ThreadGS.threadBound GF L.goose_threadGS = T⌝ -∗
        extsLocalStart (L := L) m.2.world -∗ ownGoState (hG := L.goose_go_stateGS) ∅
        ={⊤}=∗ Q L) ⊢
      nodeStart T m.2 (crashPreET T lo bound crashing i) := by
  unfold nodeStart
  rw [hf.2.1]
  iintro H %L %hT %hL Hls Hgs
  imod H $$ %L %(hL.trans hf.1) %hT Hls Hgs with HQL
  imodintro
  unfold crashPreET
  iexists Q
  iframe HQL
  ipureintro
  intro m' hm'
  rw [hm] at hm'
  cases hm'
  exact HQ

/-- **Distributed crash adequacy as `Robust`, with `Robust`'s thread bound** (over Perennial's
`goose_dist_mixed_crash_adequacy_below`): as `robust_of_dist_crash_adequacy`, but an execution of `n`
steps along which every machine keeps fewer than `threads` threads is run at `max (n + 1) lo` receipts
and the thread bound `threads`, so each crashing machine's generations are safe at `threadBound =
threads` (`CrashBootWpET`) and each stable machine's boot program at `threads` too (`DistBootWpSLT`),
at any receipt bound from `lo` to `bound`. -/
theorem robust_of_dist_crash_adequacyT [lctx : GoLocalContext] (addrs : List GoString)
    (crashing stable : List (Expr × state)) (g : GlobalState) (threads bound lo : Nat)
    (hlo : lo ≤ bound) (Hnd : addrs.Nodup) (Hok : ∀ a ∈ addrs, addrOk a = true)
    (HI : extsInitGlobal g → (∀ m, m ∈ crashing ++ stable → extsInitLocal m.2 g) →
      extsInitgP g.globalWorld ∧ ∀ m, m ∈ crashing ++ stable → extsInitP m.2.world g.globalWorld)
    (Hstart : ∀ [GooseGlobalGS .hasLC GF], lo ≤ receiptBound GF → receiptBound GF ≤ bound →
      ⊢ ([∗list] a ∈ addrs, addrUnset a) ={⊤}=∗
        ∃ (Pc : Nat → GooseLocalGS GF → IProp GF) (Ps : Nat → IProp GF),
          ⌜∀ (i : Nat) (m : Expr × state), crashing[i]? = some m →
            CrashBootWpET threads lo bound m.1 (Pc i)⌝ ∗
          ⌜∀ (j : Nat) (m : Expr × state), stable[j]? = some m →
            DistBootWpSLT threads lo bound m.1 m.2 (Ps j)⌝ ∗
          ([∗list] i ↦ m ∈ crashing, ∀ L : GooseLocalGS GF,
            ⌜L.goose_go_local_context = lctx⌝ -∗
            ⌜@ThreadGS.threadBound GF L.goose_threadGS = threads⌝ -∗
            extsLocalStart (L := L) m.2.world -∗
            ownGoState (hG := L.goose_go_stateGS) ∅ ={⊤}=∗ Pc i L) ∗
          [∗list] j ↦ _m ∈ stable, Ps j) :
    Robust crashing stable g threads bound := by
  intro hfresh hig hil n κs c hsteps hn i tp σ hi e he
  obtain ⟨Hig, Hil⟩ := HI hig hil
  have hfc : ∀ (k : Nat) (m : Expr × state), crashing[k]? = some m → m ∈ crashing ++ stable :=
    fun _ m hm => List.mem_append_left _ (List.mem_of_getElem? hm)
  have hfst : ∀ (k : Nat) (m : Expr × state), stable[k]? = some m → m ∈ crashing ++ stable :=
    fun _ m hm => List.mem_append_right _ (List.mem_of_getElem? hm)
  have H := goose_dist_mixed_crash_adequacy_below (GF := GF) (max (n + 1) lo) threads
    crashing stable g (fun _ v => v = #()) (fun _ p h => intoVal_ne_PanicV () p h.symm) Hig Hil
    (fun i L => crashPreET threads lo bound crashing i L) ?_ ?_
    n κs c hsteps (by omega) (fun m hm => (hfresh m hm).2.2) i tp σ hi
  · exact ⟨H.2.1 e he, H.2.2 e he⟩
  · -- the global setup, every crashing machine's first generation, every stable machine's WP
    intro G HN
    iintro Hg
    ihave Hnet := hasExt_globalStart (X := netExt) g.globalWorld $$ Hg
    ihave Hs := addrs_start (Gg := G) (extGlobal netExt g.globalWorld) addrs Hnd Hok $$ Hnet
    imod Hstart (by omega) (by omega) $$ Hs with ⟨%Pc, %Ps, %HPc, %HPs, Hc, Hst⟩
    imodintro
    isplitl [Hc]
    · iapply BigSepL.bigSepL_mono ?_ $$ Hc
      intro k m hm
      exact nodeStart_of_crashBootET threads lo bound crashing k m hm
        (hfresh m (hfc k m hm)) (Pc k) (HPc k m hm)
    · iapply BigSepL.bigSepL_mono ?_ $$ Hst
      intro k m hm
      exact nodeWp_of_distBootSLT threads lo bound (max (n + 1) lo) HN (by omega) (by omega) m.1 m.2
        (Ps k) (hfresh m (hfst k m hm)) (HPs k m hm)
  · -- every generation of a crashing machine: its WP, and its next precondition
    intro hG HN HT k e' σ' Hes Hlctx
    obtain ⟨G, L⟩ := hG
    have hL : L.goose_go_local_context = lctx :=
      Hlctx.trans (hfresh (e', σ') (hfc k _ Hes)).1
    unfold crashPreET
    iintro ⟨%Q, %HQ, HQL⟩ Htok
    imod HQ (e', σ') Hes L hL (by omega) (by omega) HT $$ HQL Htok with ⟨Hwp, Hcr⟩
    imodintro
    iframe Hwp
    iintro %L' Hcrd Hcs Hgs Hlc
    imod Hcr $$ %L' Hcrd Hcs Hgs Hlc with HQL'
    imodintro
    iexists Q
    iframe HQL'
    ipureintro
    exact HQ

end adequacyE

/-! ## Layer 2: the list also has the Linux file extension -/

section adequacyFs
variable [GooseExts] [GooseSemantics] [GooseInterp] [GooseCrashInterp] [HasExt netExt]
  [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [GoGlobalContext]
variable {GF : BundledGFunctors} [hPre : GooseGpreS GF]

/-- The file extension's resources of a generation that starts from the file system `st` with every
file as on disk (a machine's first start), under the local ghost state `L` (`NetFsBridge.lean`'s
`fsStartRes`, for any list with the file extension): the invariant of the mapped cells, every file
whole (each byte durable) and the tree's shared view (`osShared`), with nothing logged. -/
def fsStartResG [G : GooseGlobalGS .hasLC GF] (L : GooseLocalGS GF) (st : Fs.OsState) : IProp GF :=
  iprop(Fs.osInv (L := L) ∗
    ([∗map] i ↦ f ∈ st.fs.files, Fs.osFileStart (L := L) i f) ∗
    Fs.osShared (L := L) st.fs.roots (st.fs.treeDur, []))

/-- The local start resources of the list give `fsStartResG`, for files as on disk (`FsInit`), and the
environment the machine is launched with (`Fs.osLocalStart`). -/
theorem fsStartResG_of_localStart [G : GooseGlobalGS .hasLC GF] (L : GooseLocalGS GF)
    (w : ExtsLocalState exts) (h : Fs.FsInit (extLocal Fs.fsExt w)) :
    ⊢ extsLocalStart (GF := GF) (L := L) w ={⊤}=∗
      ⌜(Fs.gooseOsGS (L := L)).env = (extLocal Fs.fsExt w).env⌝ ∗
      fsStartResG L (extLocal Fs.fsExt w) := by
  have hdisk : ∀ i f, (extLocal Fs.fsExt w).fs.files !! i = some f →
      ∃ img sz, f = Fs.OsFile.ofDisk img sz := fun i f hf =>
    let ⟨img, sz, _, e⟩ := (h.2.2.2.2.2.2.1 i f hf).2; ⟨img, sz, e⟩
  have H0 : extsLocalStart (GF := GF) (L := L) w ⊢
      Fs.osLocalStart (Fs.gooseOsGS (L := L)) (extLocal Fs.fsExt w) :=
    hasExt_localStart (X := Fs.fsExt) w
  iintro Hs
  icases H0 $$ Hs with Hs
  unfold Fs.osLocalStart
  icases Hs with ⟨%Henv, Hs⟩
  replace Henv := congrArg Fs.envOf Henv
  unfold Fs.osStart Fs.osStartF Fs.treeStart Fs.bytesMap Fs.metaMap
  icases Hs with ⟨⟨Hb, Hm, Hv⟩, Hd⟩
  ihave Hfs := Fs.start_files (Fs.gooseOsGS (L := L)) hdisk $$ [Hb Hm]
  · iframe
  imod Fs.osInv_alloc (L := L) ⊤ $$ Hv with #Hinv
  imod Fs.osSwitchKit_open (L := L) _ _ ⊤ $$ Hd with Hsh
  imodintro
  unfold fsStartResG
  iframe Hinv Hsh
  isplitl []
  · ipureintro; exact Henv
  iapply BigSepM.bigSepM_mono (fun {i f} _ =>
    (Fs.fileStart_eq (L := L) i f).1) $$ Hfs

/-- **A crashing machine's boot program `e` is safe from `P`, in every generation**, with the file
extension's crash resources at the crash premise `Q` and the other extensions' `X`: as `CrashBootWpE`,
with, after a crash, in place of the raw crash resources, `L'`'s invariant of the mapped cells, the file
system's crash rest (the restart's files and tree, `Fs.crashRest Q`, for some new history `V'`) and
`X L L'` (`NetFsBridge.lean`'s `CrashBootWp` is `Q := True`, `X` dropped, no bounds), in a generation
whose environment (the Linux extension's, `Fs.gooseOsGS`'s `env`) is `env`: the machine's initial one, which
the bridge carries across crashes (`Fs.osLocalStart`, `Fs.osLocalCrashStart`). -/
def CrashBootWpG [lctx : GoLocalContext] [G : GooseGlobalGS .hasLC GF]
    (Q : Fs.OsState → Fs.OsState → Prop) (X : GooseLocalGS GF → GooseLocalGS GF → IProp GF)
    (lo bound : Nat) (e : Expr)
    (env : GoString → GoString) (P : GooseLocalGS GF → IProp GF) : Prop :=
  ∀ L : GooseLocalGS GF, L.goose_go_local_context = lctx → (Fs.gooseOsGS (L := L)).env = env →
    lo ≤ receiptBound GF → receiptBound GF ≤ bound →
    @ThreadGS.threadBound GF L.goose_threadGS = receiptBound GF + 1 →
    letI : HeapGS .hasLC GF := ⟨G, L⟩
    P L ⊢ threadTok ={⊤}=∗ WP e @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} ∗
      ∀ (L' : GooseLocalGS GF) (V' : Fs.Hist), crashed (hC := L.goose_crashGS) -∗
        Fs.osInv (L := L') -∗
        Fs.crashRest Q (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) [] false V' -∗
        X L L' -∗ ownGoState (hG := L'.goose_go_stateGS) ∅ -∗ £ 1 ={⊤}=∗ P L'

/-- `CrashBootWpG` gives `CrashBootWpE` when the crash resources split as `HC` says. -/
theorem crashBootWpE_of_G [lctx : GoLocalContext] [G : GooseGlobalGS .hasLC GF]
    (Q : Fs.OsState → Fs.OsState → Prop) (X : GooseLocalGS GF → GooseLocalGS GF → IProp GF)
    (HC : ∀ L L' : GooseLocalGS GF, extsCrashStart L L' ⊢
      Fs.osLocalCrashStart Q (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) ∗ X L L')
    (lo bound : Nat) (e : Expr) (P : GooseLocalGS GF → IProp GF)
    (env : GoString → GoString) (H : CrashBootWpG Q X lo bound e env P) :
    CrashBootWpE lo bound e (fun L => iprop(⌜(Fs.gooseOsGS (L := L)).env = env⌝ ∗ P L)) := by
  intro L hL h1 h2 h3
  iintro ⟨%hE, HP⟩ Htok
  imod H L hL hE h1 h2 h3 $$ HP Htok with ⟨Hwp, Hcr⟩
  imodintro
  iframe Hwp
  iintro %L' Hcrd Hcs Hgs Hlc
  icases HC L L' $$ Hcs with ⟨Hcs, HX⟩
  unfold Fs.osLocalCrashStart Fs.osCrashStart
  icases Hcs with ⟨%hE', Hv, %V', Hr⟩
  imod Fs.osInv_alloc (L := L') ⊤ $$ Hv with #Hinv
  imod Hcr $$ %L' %V' Hcrd Hinv Hr HX Hgs Hlc with HP
  imodintro
  simp only []
  iframe HP
  ipureintro; exact (congrArg Fs.envOf hE').trans hE

/-- **A stable machine's boot program `e`, from the local state `σ`, is safe from `P`**, from the file
start resources (`fsStartResG`), no package initialized and its main thread's token, with the bounds of
the logic (`NetFsBridge.lean`'s `StableBootWp`, with bounds). -/
def StableBootWpG [lctx : GoLocalContext] [G : GooseGlobalGS .hasLC GF] (lo bound : Nat) (e : Expr)
    (σ : state) (P : IProp GF) : Prop :=
  ∀ L : GooseLocalGS GF, L.goose_go_local_context = lctx →
    lo ≤ receiptBound GF → receiptBound GF ≤ bound →
    @ThreadGS.threadBound GF L.goose_threadGS = receiptBound GF + 1 →
    letI : HeapGS .hasLC GF := ⟨G, L⟩
    P ⊢ fsStartResG L (extLocal Fs.fsExt σ.world) -∗ ownGoState (hG := L.goose_go_stateGS) ∅ -∗
      threadTok ={⊤}=∗ WP e @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }}

/-- `StableBootWpG` gives `DistBootWpSL`, for files as on disk. -/
theorem distBootWpSL_of_stableBootG [lctx : GoLocalContext] [G : GooseGlobalGS .hasLC GF]
    (lo bound : Nat) (e : Expr) (σ : state) (P : IProp GF)
    (hfs : Fs.FsInit (extLocal Fs.fsExt σ.world)) (H : StableBootWpG lo bound e σ P) :
    DistBootWpSL lo bound e σ P := by
  intro hG hGG hL h1 h2 h3
  obtain ⟨G', L⟩ := hG
  cases hGG
  iintro HP Hls Hgs Htok
  imod fsStartResG_of_localStart L σ.world hfs $$ Hls with ⟨-, Hr⟩
  iapply H L hL h1 h2 h3 $$ HP Hr Hgs Htok

/-- **Distributed crash adequacy as `Robust`, with the Linux file extension** (see the file header;
`robust_of_dist_crash_adequacy` with the file extension's resources unpacked): over any list of extensions with the net and file
extensions whose crash resources split as `HC` says, with the interpretations' conditions on the
initial states and every crashing machine's files as on disk given from `Robust`'s (`HI`), the
deployment's addresses distinct and valid, and an update from the network's start resources (every
address unset) to
- for each crashing machine `i`, a precondition `Pc i` of its generations, with its boot program safe in
  every generation (`CrashBootWpG Q X`) and its first generation's `Pc i L` from the file start resources
  (`fsStartResG`) and the empty package state, and
- for each stable machine `j`, a share `Ps j`, with its boot program safe from it and its whole start
  (`DistBootWpSL`; from `StableBootWpG` by `distBootWpSL_of_stableBootG`),

gives `Robust crashing stable g threads bound`, for any thread bound. -/
theorem robust_of_dist_crash_adequacy_fs [lctx : GoLocalContext] (Q : Fs.OsState → Fs.OsState → Prop)
    (X : GooseLocalGS GF → GooseLocalGS GF → IProp GF)
    (HC : ∀ L L' : GooseLocalGS GF, extsCrashStart L L' ⊢
      Fs.osLocalCrashStart Q (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) ∗ X L L')
    (addrs : List GoString) (crashing stable : List (Expr × state)) (g : GlobalState)
    (threads bound lo : Nat) (hlo : lo ≤ bound)
    (Hnd : addrs.Nodup) (Hok : ∀ a ∈ addrs, addrOk a = true)
    (HI : extsInitGlobal g → (∀ m, m ∈ crashing ++ stable → extsInitLocal m.2 g) →
      extsInitgP g.globalWorld ∧
      (∀ m, m ∈ crashing ++ stable → extsInitP m.2.world g.globalWorld) ∧
      ∀ m, m ∈ crashing → Fs.FsInit (extLocal Fs.fsExt m.2.world))
    (Hstart : ∀ [GooseGlobalGS .hasLC GF], lo ≤ receiptBound GF → receiptBound GF ≤ bound →
      ⊢ ([∗list] a ∈ addrs, addrUnset a) ={⊤}=∗
        ∃ (Pc : Nat → GooseLocalGS GF → IProp GF) (Ps : Nat → IProp GF),
          ⌜∀ (i : Nat) (m : Expr × state), crashing[i]? = some m →
            CrashBootWpG Q X lo bound m.1 (extLocal Fs.fsExt m.2.world).env (Pc i)⌝ ∗
          ⌜∀ (j : Nat) (m : Expr × state), stable[j]? = some m →
            DistBootWpSL lo bound m.1 m.2 (Ps j)⌝ ∗
          ([∗list] i ↦ m ∈ crashing, ∀ L : GooseLocalGS GF,
            ⌜L.goose_go_local_context = lctx⌝ -∗
            ⌜@ThreadGS.threadBound GF L.goose_threadGS = receiptBound GF + 1⌝ -∗
            fsStartResG L (extLocal Fs.fsExt m.2.world) -∗
            ownGoState (hG := L.goose_go_stateGS) ∅ ={⊤}=∗ Pc i L) ∗
          [∗list] j ↦ _m ∈ stable, Ps j) :
    Robust crashing stable g threads bound := by
  intro hfresh hig hil
  obtain ⟨Hig, Hil, Hfs⟩ := HI hig hil
  refine robust_of_dist_crash_adequacy (GF := GF) addrs crashing stable g threads bound lo hlo Hnd Hok
    (fun _ _ => ⟨Hig, Hil⟩) ?_ hfresh hig hil
  intro G h1 h2
  iintro Hs
  imod Hstart h1 h2 $$ Hs with ⟨%Pc, %Ps, %HPc, %HPs, Hc, Hst⟩
  imodintro
  -- the environment of machine `i`'s generations: its initial state's (`Fs.osLocalStart`, kept by
  -- every crash, `Fs.osLocalCrashStart`)
  let envOf : Nat → GoString → GoString := fun i =>
    match crashing[i]? with
    | some m => (extLocal Fs.fsExt m.2.world).env
    | none => fun k => k
  have henvOf : ∀ i m, crashing[i]? = some m → envOf i = (extLocal Fs.fsExt m.2.world).env :=
    fun i m hm => by simp only [envOf, hm]
  iexists (fun i L => iprop(⌜(Fs.gooseOsGS (L := L)).env = envOf i⌝ ∗ Pc i L)), Ps
  iframe Hst
  isplitr
  · ipureintro
    intro i m hm
    have H := crashBootWpE_of_G Q X HC lo bound m.1 (Pc i) _ (HPc i m hm)
    rw [← henvOf i m hm] at H
    exact H
  isplitr
  · ipureintro
    exact HPs
  iapply BigSepL.bigSepL_mono ?_ $$ Hc
  intro k m hm
  iintro H %L %hL %hT Hls Hgs
  imod fsStartResG_of_localStart L m.2.world (Hfs m (List.mem_of_getElem? hm)) $$ Hls with ⟨%hE, Hr⟩
  imod H $$ %L %hL %hT Hr Hgs with HP
  imodintro
  simp only []
  iframe HP
  ipureintro; rw [henvOf k m hm]; exact hE

/-- `CrashBootWpG` with the thread bound fixed (`threadBound = T`, `Robust`'s separate thread bound). -/
def CrashBootWpGT [lctx : GoLocalContext] [G : GooseGlobalGS .hasLC GF]
    (Q : Fs.OsState → Fs.OsState → Prop) (X : GooseLocalGS GF → GooseLocalGS GF → IProp GF)
    (T lo bound : Nat) (e : Expr)
    (env : GoString → GoString) (P : GooseLocalGS GF → IProp GF) : Prop :=
  ∀ L : GooseLocalGS GF, L.goose_go_local_context = lctx → (Fs.gooseOsGS (L := L)).env = env →
    lo ≤ receiptBound GF → receiptBound GF ≤ bound →
    @ThreadGS.threadBound GF L.goose_threadGS = T →
    letI : HeapGS .hasLC GF := ⟨G, L⟩
    P L ⊢ threadTok ={⊤}=∗ WP e @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} ∗
      ∀ (L' : GooseLocalGS GF) (V' : Fs.Hist), crashed (hC := L.goose_crashGS) -∗
        Fs.osInv (L := L') -∗
        Fs.crashRest Q (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) [] false V' -∗
        X L L' -∗ ownGoState (hG := L'.goose_go_stateGS) ∅ -∗ £ 1 ={⊤}=∗ P L'

/-- `CrashBootWpGT` gives `CrashBootWpET` when the crash resources split as `HC` says. -/
theorem crashBootWpET_of_GT [lctx : GoLocalContext] [G : GooseGlobalGS .hasLC GF]
    (Q : Fs.OsState → Fs.OsState → Prop) (X : GooseLocalGS GF → GooseLocalGS GF → IProp GF)
    (HC : ∀ L L' : GooseLocalGS GF, extsCrashStart L L' ⊢
      Fs.osLocalCrashStart Q (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) ∗ X L L')
    (T lo bound : Nat) (e : Expr) (P : GooseLocalGS GF → IProp GF)
    (env : GoString → GoString) (H : CrashBootWpGT Q X T lo bound e env P) :
    CrashBootWpET T lo bound e (fun L => iprop(⌜(Fs.gooseOsGS (L := L)).env = env⌝ ∗ P L)) := by
  intro L hL h1 h2 h3
  iintro ⟨%hE, HP⟩ Htok
  imod H L hL hE h1 h2 h3 $$ HP Htok with ⟨Hwp, Hcr⟩
  imodintro
  iframe Hwp
  iintro %L' Hcrd Hcs Hgs Hlc
  icases HC L L' $$ Hcs with ⟨Hcs, HX⟩
  unfold Fs.osLocalCrashStart Fs.osCrashStart
  icases Hcs with ⟨%hE', Hv, %V', Hr⟩
  imod Fs.osInv_alloc (L := L') ⊤ $$ Hv with #Hinv
  imod Hcr $$ %L' %V' Hcrd Hinv Hr HX Hgs Hlc with HP
  imodintro
  simp only []
  iframe HP
  ipureintro; exact (congrArg Fs.envOf hE').trans hE

/-- **Distributed crash adequacy as `Robust`, with the Linux file extension and `Robust`'s thread
bound** (`robust_of_dist_crash_adequacyT` with the file extension's resources unpacked, as
`robust_of_dist_crash_adequacy_fs`): the crashing machines' generations at `CrashBootWpGT Q X threads`,
their first generation from `fsStartResG` at `threadBound = threads`, the stable machines at
`DistBootWpSLT threads`. -/
theorem robust_of_dist_crash_adequacy_fsT [lctx : GoLocalContext] (Q : Fs.OsState → Fs.OsState → Prop)
    (X : GooseLocalGS GF → GooseLocalGS GF → IProp GF)
    (HC : ∀ L L' : GooseLocalGS GF, extsCrashStart L L' ⊢
      Fs.osLocalCrashStart Q (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) ∗ X L L')
    (addrs : List GoString) (crashing stable : List (Expr × state)) (g : GlobalState)
    (threads bound lo : Nat) (hlo : lo ≤ bound)
    (Hnd : addrs.Nodup) (Hok : ∀ a ∈ addrs, addrOk a = true)
    (HI : extsInitGlobal g → (∀ m, m ∈ crashing ++ stable → extsInitLocal m.2 g) →
      extsInitgP g.globalWorld ∧
      (∀ m, m ∈ crashing ++ stable → extsInitP m.2.world g.globalWorld) ∧
      ∀ m, m ∈ crashing → Fs.FsInit (extLocal Fs.fsExt m.2.world))
    (Hstart : ∀ [GooseGlobalGS .hasLC GF], lo ≤ receiptBound GF → receiptBound GF ≤ bound →
      ⊢ ([∗list] a ∈ addrs, addrUnset a) ={⊤}=∗
        ∃ (Pc : Nat → GooseLocalGS GF → IProp GF) (Ps : Nat → IProp GF),
          ⌜∀ (i : Nat) (m : Expr × state), crashing[i]? = some m →
            CrashBootWpGT Q X threads lo bound m.1 (extLocal Fs.fsExt m.2.world).env (Pc i)⌝ ∗
          ⌜∀ (j : Nat) (m : Expr × state), stable[j]? = some m →
            DistBootWpSLT threads lo bound m.1 m.2 (Ps j)⌝ ∗
          ([∗list] i ↦ m ∈ crashing, ∀ L : GooseLocalGS GF,
            ⌜L.goose_go_local_context = lctx⌝ -∗
            ⌜@ThreadGS.threadBound GF L.goose_threadGS = threads⌝ -∗
            fsStartResG L (extLocal Fs.fsExt m.2.world) -∗
            ownGoState (hG := L.goose_go_stateGS) ∅ ={⊤}=∗ Pc i L) ∗
          [∗list] j ↦ _m ∈ stable, Ps j) :
    Robust crashing stable g threads bound := by
  intro hfresh hig hil
  obtain ⟨Hig, Hil, Hfs⟩ := HI hig hil
  refine robust_of_dist_crash_adequacyT (GF := GF) addrs crashing stable g threads bound lo hlo Hnd Hok
    (fun _ _ => ⟨Hig, Hil⟩) ?_ hfresh hig hil
  intro G h1 h2
  iintro Hs
  imod Hstart h1 h2 $$ Hs with ⟨%Pc, %Ps, %HPc, %HPs, Hc, Hst⟩
  imodintro
  -- the environment of machine `i`'s generations: its initial state's (`Fs.osLocalStart`, kept by
  -- every crash, `Fs.osLocalCrashStart`)
  let envOf : Nat → GoString → GoString := fun i =>
    match crashing[i]? with
    | some m => (extLocal Fs.fsExt m.2.world).env
    | none => fun k => k
  have henvOf : ∀ i m, crashing[i]? = some m → envOf i = (extLocal Fs.fsExt m.2.world).env :=
    fun i m hm => by simp only [envOf, hm]
  iexists (fun i L => iprop(⌜(Fs.gooseOsGS (L := L)).env = envOf i⌝ ∗ Pc i L)), Ps
  iframe Hst
  isplitr
  · ipureintro
    intro i m hm
    have H := crashBootWpET_of_GT Q X HC threads lo bound m.1 (Pc i) _ (HPc i m hm)
    rw [← henvOf i m hm] at H
    exact H
  isplitr
  · ipureintro
    exact HPs
  iapply BigSepL.bigSepL_mono ?_ $$ Hc
  intro k m hm
  iintro H %L %hL %hT Hls Hgs
  imod fsStartResG_of_localStart L m.2.world (Hfs m (List.mem_of_getElem? hm)) $$ Hls with ⟨%hE, Hr⟩
  imod H $$ %L %hL %hT Hr Hgs with HP
  imodintro
  simp only []
  iframe HP
  ipureintro; rw [henvOf k m hm]; exact hE

end adequacyFs

end Net
end Perennial
