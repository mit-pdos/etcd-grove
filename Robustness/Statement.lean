/-
The statement of a robustness theorem [Trusted definition!]: one definition, over the executions
of Perennial's distributed semantics (`Perennial/GooseLang/DistLang.lean`), for any extensions.

`Robust crashing stable g threads bound`: run the programs of `crashing`, each on a machine of its own
that may crash at any step and then restarts with its program (from a local state its extensions'
crash relations allow), and the programs of `stable`, each on a machine of its own that never
crashes, all sharing the global state `g` (the network, with whatever extensions are plugged in:
`[GooseExts] [GooseSemantics]`). Then, in every execution of fewer than `bound` steps along which
every machine keeps fewer than `threads` live threads, no thread of any machine has a panic that nothing recovered (a top-level panic), and none is stuck (which
is what an invalid operation is in GooseLang, its builtin `Panic` among them: the conclusion of
the adequacy theorems, `goose_dist_crash_adequacy`).

The executions are `DistCrashNstepsBelow`, Perennial's (`DistCrashNsteps` with the thread bound in
every configuration, the first and the last included): a real step of one thread of one machine, or a
crash of a machine that has a boot program. Its list of boot programs is `crashing`'s, so the
machines of `stable`, which come after them, have none and never crash (`distCrashStep_cases`).
Everything else is that relation's nondeterminism: the scheduler (a machine that never runs
again, or starts late, is one it does not pick), the crashes, and the faults the extensions'
semantics allow (the net extension: a direction cut at any read or write, any delay, a dial
failing; a partition is such an execution).

**Every machine starts as a fresh Go process** (`Fresh`, an assumption inside `Robust`, so that no
instance repeats it): its Go context is the one the theorem's Go semantics is about (`lctx`, the
instance `[GoLocalContext]`: the meaning of the Go instructions, shared by the machines as echo's
three programs share one), no package is initialized, and it has its main thread only. **Every
machine and the shared state start in their extensions' initial states** (Perennial's trusted
`ExtSemantics.initLocal`/`initGlobal`, through `extsInitLocal`/`extsInitGlobal`: e.g. the net
extension's no listener and no connection, `Net.net_semantics`, and the Linux file extension's files
as on disk, its semantics' `initLocal`, both stated by the extensions since 2026-11-22; an extension that
states none starts anywhere, Perennial's default `True`; assumptions inside `Robust` too, 2026-11-21,
for kvraft's statement). What an instance needs beyond them (a directory
that is empty, its addresses) stays the instance's.

The statement says nothing of what the programs compute. A property of a system (its clients'
history is linearizable) is a theorem of this form about a deployment that includes a program
checking it and panicking if it fails, e.g. a client on a machine that does not crash, which
keeps its history: the property is then written in Go, where it is tested, and not in a trusted
Lean definition over traces.

**An exit is a safe run, so a checker must panic.** Perennial models Go's process exit
(`syscall.Exit`, which `os.Exit` and the loggers' `Fatal` call; Perennial's
`TrustedCode/syscall.lean`, and this repository's) as `AngelicExit`: the exiting goroutine steps to
itself forever, neither stuck nor panicking, and the machine's other goroutines keep running (in Go
the process ends). An execution in which a program exits, with any status, is thus one this statement
counts as safe: a check that ends its program with `os.Exit(1)` or `log.Fatal` on a violation is
checked by nothing. A Go run of a machine that exits is, up to the exit, an execution of this
statement, and after it is as a machine the scheduler stops picking; the statement also covers the
model's executions in which the other goroutines run on. `etc/exit-check.py` (a gate) keeps exits out
of the own code of the programs the robustness theorems are about (the user's approval of the model on
this condition, 2026-11-24; `notes/decisions.md`, "Go's process exit stays angelic, and checkers
panic").

**Environment assumptions** (`RobustWithAssumption`, 2026-12-04, #50; section "Environment
assumptions" below): a theorem that assumes the environment behaves (no file I/O error where a success
exists, a crash keeps a meta page whole) is stated over the real semantics, every extension's own, for
the executions every step of which satisfies its assumption (its covered executions), with `Robust`'s
conclusion (`NoPanics`) judged against the real semantics.

The step bound is the proofs' (time receipts, as the closed adequacy theorems' `n < 2^61`).

**The thread bound is an assumption about the execution, not about the program**, and independent of
the step bound (until 2026-11-20 `Robust` had none, and an instance's step bound had to stay below
the thread bound its proof needed: `2^28 - 1` steps for the etcd examples). What it excludes: an
execution in which some machine reaches `threads` live threads is covered up to the configuration
before, not after; the bound is over every machine, so one machine's runaway goroutines also end
the coverage of another machine's later steps. A machine's count (`state.threads`) is its forks
minus the `ThreadExit` steps it has taken: Goose's output runs `ThreadExit` only as a forked
thread's last step, so for it the count is the forked threads not yet retired, which includes a
thread that has returned or panicked and not yet taken that step (a count above the live
goroutines, which only excludes more). An instance with no thread bound of its own states
`threads := bound + 1`, which is the statement without it (`Robust.toAll`, and from fresh machines
fewer than `bound` steps never reach `bound + 1` threads).
-/
module

public import Perennial.GooseLang.DistLang
public import Perennial.GooseLang.CrashLang
public import Perennial.GooseLang.AdequacyAlong

@[expose] public section

noncomputable section

namespace Perennial
namespace Robustness

open Iris.ProgramLogic

section statement
variable [GooseExts] [GooseSemantics] [GoGlobalContext]

/-- The machine with the local state `σ` is a fresh Go process with the Go context `lctx`: no
package initialized, its main thread only. -/
def Fresh (lctx : GoLocalContext) (σ : state) : Prop :=
  σ.goState.goLctx = lctx ∧ σ.goState.packageState = ∅ ∧ σ.threads = 1

/-- **No thread of the configuration `c` is stuck or has a panic**: on every machine, every thread
is a value or can take a step of the semantics in scope (`RealNotStuck`: it is **not stuck**; an
invalid operation of GooseLang, its builtin `Panic` among them, is stuck), and none has a panic that
nothing recovered (`UnrecoveredPanic`: a top-level panic). The conclusion of `Robust` and
`RobustWithAssumption`, at the last configuration of an execution. -/
abbrev NoPanics (c : DistCfg) : Prop :=
  ∀ (i : Nat) (tp : List Expr) (σ : state), c.nodes[i]? = some (tp, σ) →
    ∀ e, e ∈ tp → RealNotStuck e (σ, c.global) ∧ ¬ UnrecoveredPanic e

/-- **A robustness statement** (see the file header): in every execution of fewer than `bound`
steps along which every machine keeps fewer than `threads` live threads, of the machines
`crashing` (which may crash and restart) and `stable` (which never crash), each running its
program from its local state, a fresh Go process with the context `lctx` in its extensions'
initial state, on the shared state `g`, in its extensions' initial state, no thread of any machine
is stuck or has an unrecovered panic (`NoPanics`).

A process exit is a safe run (see the file header): Go's `os.Exit`/`syscall.Exit` (and so a
logger's `Fatal`), of any status, is Perennial's `AngelicExit`, under which the exiting goroutine
steps to itself forever while the machine's other goroutines keep running; so a program that
checks a property must report a violation by panicking, never by exiting. -/
def Robust [lctx : GoLocalContext] (crashing stable : List (Expr × state)) (g : GlobalState)
    (threads bound : Nat) : Prop :=
  (∀ m, m ∈ crashing ++ stable → Fresh lctx m.2) →
  extsInitGlobal g →
  (∀ m, m ∈ crashing ++ stable → extsInitLocal m.2 g) →
  ∀ (n : Nat) (κs : List Observation) (c : DistCfg),
    DistCrashNstepsBelow (crashing.map Prod.fst) threads n (distInit (crashing ++ stable) g) κs
      c →
    n < bound → NoPanics c

end statement

/-! ## Environment assumptions

A theorem may cover only the executions in which the environment behaves as it assumes: no file
operation returns an I/O error where it could succeed, a crash keeps a sector whole, ... Such an
**environment assumption** (`Assumption`) has two parts, one for each kind of step of Perennial's
distributed semantics (`DistCrashStep`, `DistLang.lean`): `step c c'`, a condition on each thread step
`c → c'` of a machine (a `DistStep`), and `crash σ σ'`, a condition on each crash of a machine, on its
local state before the crash (`σ`) and after it (`σ'`). Both are read off the semantics in scope: the real
semantics, every extension's own, with no step removed. The executions a theorem covers (its **covered
executions**, `DistCrashNstepsBelowWith`) are those every thread step and every crash of which satisfies
the assumption, and the theorem's conclusion, `NoPanics`, is judged against the real semantics (a thread
is stuck if no step of the real semantics is possible). An execution that takes a step the assumption
excludes is covered up to the configuration before that step, not after.

`ExtStepAssumption extA` builds a step part from a condition on extension steps. **A thread step that
leaves the configuration unchanged** (a waiting lock request, a stalled `mmap`, an exiting goroutine's
step to itself) satisfies it: it reaches no configuration the execution had not reached. Any other thread
step `c → c'` must satisfy the condition under each way it can be read as a step of an extension's
operation by a thread (`TakesExtStep`), which names the step of the extension's semantics itself
(`extStep`) and how it changes the configuration. A changing step is read as an extension step of a thread
only if that thread takes it (another thread's step that changes something leaves this thread's
expression as it was, which an extension step of this thread to something other than its own redex would
not). -/

section env
variable [GooseExts] [GooseSemantics] [GoGlobalContext]

/-- The expression `e` in the evaluation context `K` (its innermost frame first): GooseLang's filling
of a context by a list of frames, as the real semantics' thread steps decompose a thread (a step of
the thread `fillCtx K e` is a head step of `e`). -/
def fillCtx (K : List EctxItem) (e : Expr) : Expr :=
  K.foldl (fun x Ki => fillItem Ki x) e

/-- **The step `c → c'` read as an extension step**: a thread `j` of the machine `i`, whose thread
pool is `tp` and local state `σ`, is the redex `ExternalOp ext op (Val v)` in a context `K`; the
extension's semantics steps that operation from `σ` (with the shared state `c.global`) to `e'`, the
local state `σ'` and the shared state `c'.global` (`extStep`); and `c'` is `c` with that thread
replaced by `e'` in the same context and the machine's local state by `σ'`. -/
def TakesExtStep (c c' : DistCfg) (ext op : String) (v : val) (σ : state) (e' : Expr) (σ' : state) :
    Prop :=
  ∃ (i j : Nat) (tp : List Expr) (K : List EctxItem),
    c.nodes[i]? = some (tp, σ) ∧ tp[j]? = some (fillCtx K (ExternalOp ext op (Val v))) ∧
    extStep ext op v (σ, c.global) e' (σ', c'.global) ∧
    c'.nodes = c.nodes.set i (tp.set j (fillCtx K e'), σ')

/-- **An environment assumption** (see the section header): `step c c'`, a condition on each thread
step `c → c'` of a machine (Perennial's `DistStep`), and `crash σ σ'`, a condition on each crash of a
machine, from its local state `σ` before the crash to `σ'` after it. -/
structure Assumption where
  step : DistCfg → DistCfg → Prop
  crash : state → state → Prop

/-- **The step part of an environment assumption from a condition on extension steps**: the thread
step `c → c'` leaves the configuration unchanged, or under every reading of it as an extension step
(`TakesExtStep`) it satisfies `extA ext op v σ e' σ'` (the operation `op` of the extension named `ext`
on `v`, from the local state `σ` to `σ'` with the result `e'`). -/
def ExtStepAssumption (extA : String → String → val → state → Expr → state → Prop)
    (c c' : DistCfg) : Prop :=
  c' = c ∨ ∀ ext op v σ e' σ', TakesExtStep c c' ext op v σ e' σ' → extA ext op v σ e' σ'

/-- **The covered executions**: Perennial's `DistCrashNstepsBelow` (`DistLang.lean`), `n` steps of
the machines with the boot programs `boots`, crashes included, along which every machine keeps fewer
than `T` live threads, restricted to the executions every step of which satisfies the environment
assumption `A`. Perennial's relation has one constructor for both kinds of step (`cons`, over
`DistCrashStep`); here each kind of `DistCrashStep` is its own constructor, with one hypothesis more:
`step` is `cons` at `DistCrashStep.step` with `A.step c₁ c₂`, and `crash` is `cons` at
`DistCrashStep.crash` (machine `i`, with the boot program `boots[i]`, crashes from `σ` to `σ'` and
restarts with it alone; the other machines and the shared state unchanged; no observation) with
`A.crash σ σ'`. -/
inductive DistCrashNstepsBelowWith (A : Assumption) (boots : List Expr) (T : Nat) :
    Nat → DistCfg → List Observation → DistCfg → Prop
  | refl (c : DistCfg) : DistCfgThreadsBelow T c → DistCrashNstepsBelowWith A boots T 0 c [] c
  | step {n : Nat} {c₁ c₂ c₃ : DistCfg} {κ κs : List Observation} :
      DistCfgThreadsBelow T c₁ → DistStep c₁ κ c₂ → A.step c₁ c₂ →
      DistCrashNstepsBelowWith A boots T n c₂ κs c₃ →
      DistCrashNstepsBelowWith A boots T (n + 1) c₁ (κ ++ κs) c₃
  | crash {n : Nat} {nodes : List (List Expr × state)} {g : GlobalState} {i : Nat} {tp : List Expr}
      {σ : state} {e : Expr} {σ' : state} {κs : List Observation} {c₃ : DistCfg} :
      DistCfgThreadsBelow T ⟨nodes, g⟩ → nodes[i]? = some (tp, σ) → boots[i]? = some e →
      Crash σ σ' → A.crash σ σ' →
      DistCrashNstepsBelowWith A boots T n ⟨nodes.set i ([e], σ'), g⟩ κs c₃ →
      DistCrashNstepsBelowWith A boots T (n + 1) ⟨nodes, g⟩ ([] ++ κs) c₃

/-- **A robustness statement under an environment assumption** (see the section header): `Robust`,
for the executions it covers, those every thread step and every crash of which (of the semantics in
scope) satisfies `A`. In every covered execution of fewer than `bound` steps along which every machine
keeps fewer than `threads` live threads, of the machines `crashing` (which may crash and restart) and
`stable` (which never crash), each running its program from its local state, a fresh Go process with
the context `lctx` in its extensions' initial state, on the shared state `g`, in its extensions' initial
state, no thread of any machine is stuck or has an unrecovered panic (`NoPanics`, against the semantics
in scope). An execution that takes a step the assumption excludes is covered up to the configuration
before that step. A process exit is a safe run, as in `Robust`. -/
def RobustWithAssumption [lctx : GoLocalContext] (A : Assumption) (crashing stable : List (Expr × state))
    (g : GlobalState) (threads bound : Nat) : Prop :=
  (∀ m, m ∈ crashing ++ stable → Fresh lctx m.2) →
  extsInitGlobal g →
  (∀ m, m ∈ crashing ++ stable → extsInitLocal m.2 g) →
  ∀ (n : Nat) (κs : List Observation) (c : DistCfg),
    DistCrashNstepsBelowWith A (crashing.map Prod.fst) threads n
      (distInit (crashing ++ stable) g) κs c →
    n < bound → NoPanics c

end env

/-! ## Sanity -/

section facts
variable [GooseExts] [GooseSemantics] [GoGlobalContext]

/-- A step of the executions is a step of a thread, or a crash of one of the first
`boots.length` machines: a machine after them never crashes. -/
theorem distCrashStep_cases {boots : List Expr} {c c' : DistCfg} {κ : List Observation}
    (h : DistCrashStep boots c κ c') :
    DistStep c κ c' ∨
      ∃ i tp σ e σ', i < boots.length ∧ c.nodes[i]? = some (tp, σ) ∧ boots[i]? = some e ∧
        Crash σ σ' ∧ c' = ⟨c.nodes.set i ([e], σ'), c.global⟩ := by
  cases h with
  | step h => exact .inl h
  | @crash nodes g i tp σ e σ' hi hb hc =>
    exact .inr ⟨i, tp, σ, e, σ', (List.getElem?_eq_some_iff.mp hb).1, hi, hb, hc, rfl⟩

/-- Letting more machines crash only adds executions. -/
theorem distCrashNsteps_more_boots {boots : List Expr} (rest : List Expr) {n : Nat}
    {c c' : DistCfg} {κs : List Observation} (h : DistCrashNsteps boots n c κs c') :
    DistCrashNsteps (boots ++ rest) n c κs c' := by
  induction h with
  | refl c => exact .refl c
  | cons hs _ ih =>
    refine .cons ?_ ih
    cases hs with
    | step hs => exact .step hs
    | crash hi hb hc =>
      refine .crash hi ?_ hc
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hb).1]
      exact hb

/-- Letting more machines crash only adds executions, the thread bound kept. -/
theorem distCrashNstepsBelow_more_boots {boots : List Expr} (rest : List Expr) {T n : Nat}
    {c c' : DistCfg} {κs : List Observation} (h : DistCrashNstepsBelow boots T n c κs c') :
    DistCrashNstepsBelow (boots ++ rest) T n c κs c' := by
  induction h with
  | refl c hc => exact .refl c hc
  | cons hc hs _ ih =>
    refine .cons hc ?_ ih
    cases hs with
    | step hs => exact .step hs
    | crash hi hb hcr =>
      refine .crash hi ?_ hcr
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hb).1]
      exact hb

/-- A deployment that is robust when every machine may crash is robust when only some may: the
distributed crash adequacy theorem (`goose_dist_crash_adequacy`, about executions in which every
node may crash) proves statements of this form. -/
theorem Robust.of_all_crashing [GoLocalContext] {crashing stable : List (Expr × state)}
    {g : GlobalState} {threads bound : Nat} (h : Robust (crashing ++ stable) [] g threads bound) :
    Robust crashing stable g threads bound := by
  intro hfresh hig hil n κs c hsteps hn
  refine h (by simpa using hfresh) hig (by simpa using hil) n κs c ?_ hn
  rw [List.map_append, List.append_nil]
  exact distCrashNstepsBelow_more_boots _ hsteps

/-- One machine with no boot program runs as a single process: its executions are the real
thread-pool executions (`RealNsteps`) of its threads. -/
theorem distCrashNsteps_single {n : Nat} {tp : List Expr} {σ : state} {g : GlobalState}
    {κs : List Observation} {c : DistCfg}
    (h : DistCrashNsteps [] n ⟨[(tp, σ)], g⟩ κs c) :
    ∃ tp' σ' g', c = ⟨[(tp', σ')], g'⟩ ∧ RealNsteps n (tp, (σ, g)) κs (tp', (σ', g')) := by
  generalize hc₀ : (⟨[(tp, σ)], g⟩ : DistCfg) = c₀ at h
  induction h generalizing tp σ g with
  | refl c => subst hc₀; exact ⟨tp, σ, g, rfl, @Language.NSteps.refl _ _ _ _ gooseRealLang _⟩
  | @cons n c₁ c₂ c₃ κ κs hstep _ ih =>
    subst hc₀
    cases hstep with
    | crash _ hb _ => simp at hb
    | step hstep =>
      cases hstep with
      | @node nodes g i tp₀ σ₀ κ tp₁ σ₁ g₁ hi hs =>
        obtain rfl : i = 0 := by
          have := (List.getElem?_eq_some_iff.mp hi).1
          simp only [List.length_singleton] at this
          omega
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi
        obtain ⟨tp', σ', g', rfl, hrest⟩ := ih (tp := tp₁) (σ := σ₁) (g := g₁) rfl
        exact ⟨tp', σ', g', rfl, @Language.NSteps.cons _ _ _ _ gooseRealLang _ _ _ _ _ _ hs hrest⟩

/-- **A single process that never crashes**: the conclusion of the single-node adequacy theorem
(`goose_adequacy`: no thread stuck, none with an unrecovered panic, in every real execution of the
program of fewer than `bound` steps) is the robustness statement of the program alone on a
machine that does not crash, a fresh Go process (`Fresh`), at any thread bound. -/
theorem Robust.of_single [lctx : GoLocalContext] {e : Expr} {σ : state} {g : GlobalState}
    {threads bound : Nat}
    (h : Fresh lctx σ →
      ∀ (n : Nat) (κs : List Observation) (t2 : List Expr) (σ2 : CfgState), n < bound →
      RealNsteps n ([e], ((σ, g) : CfgState)) κs (t2, σ2) →
      (∀ e2, e2 ∈ t2 → RealNotStuck e2 σ2) ∧ (∀ e2, e2 ∈ t2 → ¬ UnrecoveredPanic e2)) :
    Robust [] [(e, σ)] g threads bound := by
  intro hfresh _ _ n κs c hsteps hn i tp' σ' hi e' he'
  obtain ⟨tp₁, σ₁, g₁, rfl, hreal⟩ := distCrashNsteps_single (tp := [e]) hsteps.nsteps
  obtain ⟨hns, hnp⟩ := h (hfresh (e, σ) (by simp)) n κs tp₁ (σ₁, g₁) hn hreal
  obtain rfl : i = 0 := by
    have := (List.getElem?_eq_some_iff.mp hi).1
    simp only [List.length_singleton] at this
    omega
  simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
  obtain ⟨rfl, rfl⟩ := hi
  exact ⟨hns e' he', hnp e' he'⟩

/-- Every machine may crash: the hypothesis is the distributed crash adequacy theorem's
conclusion as it stands (`goose_dist_crash_adequacy`), for the machines `es`. -/
theorem Robust.of_all [lctx : GoLocalContext] {es : List (Expr × state)} {g : GlobalState}
    {threads bound : Nat}
    (h : (∀ m, m ∈ es → Fresh lctx m.2) →
      ∀ (n : Nat) (κs : List Observation) (c : DistCfg),
        DistCrashNsteps (es.map Prod.fst) n (distInit es g) κs c → n < bound →
        ∀ (i : Nat) (tp : List Expr) (σ : state), c.nodes[i]? = some (tp, σ) →
          (∀ e, e ∈ tp → RealNotStuck e (σ, c.global)) ∧ (∀ e, e ∈ tp → ¬ UnrecoveredPanic e)) :
    Robust es [] g threads bound := by
  intro hf _ _ n κs c hs hn i tp σ hi e he
  simp only [List.append_nil] at hf hs
  obtain ⟨h₁, h₂⟩ := h hf n κs c hs.nsteps hn i tp σ hi
  exact ⟨h₁ e he, h₂ e he⟩

/-- A real step before an execution with crashes of one process. -/
theorem realCrashNsteps_step {boot : Expr} {m : Nat} {ρ₁ ρ₂ ρ' : List Expr × CfgState}
    {κ κs : List Observation} {b : Bool}
    (hs : @Language.Step _ _ _ _ gooseRealLang ρ₁ κ ρ₂) (h : RealCrashNsteps boot m ρ₂ κs ρ' b) :
    RealCrashNsteps boot (m + 1) ρ₁ (κ ++ κs) ρ' b := by
  cases h with
  | done h =>
    exact .done (@Language.NSteps.cons _ _ _ _ gooseRealLang _ _ _ _ _ _ hs h)
  | @crash n₁ m₂ _ κs₁ t σ g σ' κs₂ _ b' h₁ hc h₂ =>
    have h₃ := RealCrashNsteps.crash (boot := boot)
      (@Language.NSteps.cons _ _ _ _ gooseRealLang _ _ _ _ _ _ hs h₁) hc h₂
    rw [List.append_assoc] at h₃
    rw [show n₁ + m₂ + 1 = n₁ + 1 + m₂ by omega]
    exact h₃

/-- One machine with a boot program runs as a single process with crashes: its executions are
`RealCrashNsteps`'s (which does not count a crash as a step, so of at most as many steps). -/
theorem distCrashNsteps_single_crashing {boot : Expr} {n : Nat} {tp : List Expr} {σ : state}
    {g : GlobalState} {κs : List Observation} {c : DistCfg}
    (h : DistCrashNsteps [boot] n ⟨[(tp, σ)], g⟩ κs c) :
    ∃ tp' σ' g' m b, m ≤ n ∧ c = ⟨[(tp', σ')], g'⟩ ∧
      RealCrashNsteps boot m (tp, (σ, g)) κs (tp', (σ', g')) b := by
  generalize hc₀ : (⟨[(tp, σ)], g⟩ : DistCfg) = c₀ at h
  induction h generalizing tp σ g with
  | refl c =>
    subst hc₀
    exact ⟨tp, σ, g, 0, false, Nat.le_refl _, rfl,
      .done (@Language.NSteps.refl _ _ _ _ gooseRealLang _)⟩
  | @cons n c₁ c₂ c₃ κ κs hstep _ ih =>
    subst hc₀
    cases hstep with
    | @crash nodes g i tp₀ σ₀ e σ₁ hi hb hcr =>
      obtain rfl : i = 0 := by
        have := (List.getElem?_eq_some_iff.mp hi).1
        simp only [List.length_singleton] at this
        omega
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi hb
      obtain ⟨rfl, rfl⟩ := hi
      subst hb
      obtain ⟨tp', σ', g', m, b, hm, rfl, hrest⟩ := ih (tp := [boot]) (σ := σ₁) (g := g) rfl
      refine ⟨tp', σ', g', 0 + m, true, by omega, rfl, ?_⟩
      exact .crash (@Language.NSteps.refl _ _ _ _ gooseRealLang _) hcr hrest
    | step hstep =>
      cases hstep with
      | @node nodes g i tp₀ σ₀ κ tp₁ σ₁ g₁ hi hs =>
        obtain rfl : i = 0 := by
          have := (List.getElem?_eq_some_iff.mp hi).1
          simp only [List.length_singleton] at this
          omega
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi
        obtain ⟨tp', σ', g', m, b, hm, rfl, hrest⟩ := ih (tp := tp₁) (σ := σ₁) (g := g₁) rfl
        exact ⟨tp', σ', g', m + 1, b, by omega, rfl, realCrashNsteps_step hs hrest⟩

/-- **A single process that crashes and restarts**: the conclusion of the single-node crash
adequacy theorem (no thread stuck, none with an unrecovered panic, in every real execution with
crashes of the program of fewer than `bound` steps) is the robustness statement of the program
alone on a machine that may crash, a fresh Go process (`Fresh`). -/
theorem Robust.of_single_crashing [lctx : GoLocalContext] {e : Expr} {σ : state}
    {g : GlobalState} {threads bound : Nat}
    (h : Fresh lctx σ →
      ∀ (n : Nat) (κs : List Observation) (t2 : List Expr) (σ2 : CfgState) (b : Bool),
      n < bound → RealCrashNsteps e n ([e], ((σ, g) : CfgState)) κs (t2, σ2) b →
      (∀ e2, e2 ∈ t2 → RealNotStuck e2 σ2) ∧ (∀ e2, e2 ∈ t2 → ¬ UnrecoveredPanic e2)) :
    Robust [(e, σ)] [] g threads bound := by
  intro hfresh _ _ n κs c hsteps hn i tp' σ' hi e' he'
  obtain ⟨tp₁, σ₁, g₁, m, b, hm, rfl, hreal⟩ :=
    distCrashNsteps_single_crashing (boot := e) (tp := [e]) hsteps.nsteps
  obtain ⟨hns, hnp⟩ := h (hfresh (e, σ) (by simp)) m κs tp₁ (σ₁, g₁) b (by omega) hreal
  obtain rfl : i = 0 := by
    have := (List.getElem?_eq_some_iff.mp hi).1
    simp only [List.length_singleton] at this
    omega
  simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
  obtain ⟨rfl, rfl⟩ := hi
  exact ⟨hns e' he', hnp e' he'⟩

/-- One machine with no boot program, with the thread bound: its executions are the real
thread-pool executions of its threads with the same bound (`RealNstepsBelow`). -/
theorem distCrashNstepsBelow_single {T n : Nat} {tp : List Expr} {σ : state} {g : GlobalState}
    {κs : List Observation} {c : DistCfg}
    (h : DistCrashNstepsBelow [] T n ⟨[(tp, σ)], g⟩ κs c) :
    ∃ tp' σ' g', c = ⟨[(tp', σ')], g'⟩ ∧ RealNstepsBelow T n (tp, (σ, g)) κs (tp', (σ', g')) := by
  generalize hc₀ : (⟨[(tp, σ)], g⟩ : DistCfg) = c₀ at h
  induction h generalizing tp σ g with
  | refl c hc =>
    subst hc₀
    exact ⟨tp, σ, g, rfl, .refl _ (hc 0 tp σ rfl)⟩
  | @cons n c₁ c₂ c₃ κ κs hc hstep _ ih =>
    subst hc₀
    cases hstep with
    | crash _ hb _ => simp at hb
    | step hstep =>
      cases hstep with
      | @node nodes g i tp₀ σ₀ κ tp₁ σ₁ g₁ hi hs =>
        obtain rfl : i = 0 := by
          have := (List.getElem?_eq_some_iff.mp hi).1
          simp only [List.length_singleton] at this
          omega
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi
        obtain ⟨tp', σ', g', rfl, hrest⟩ := ih (tp := tp₁) (σ := σ₁) (g := g₁) rfl
        exact ⟨tp', σ', g', rfl, .cons (hc 0 _ _ rfl) hs hrest⟩

/-- **A single process that never crashes, with its thread bound**: the conclusion of
`goose_adequacy_below` (Perennial's `AdequacyAlong.lean`: in every real execution of fewer than
`bound` steps along which fewer than `threads` threads are live, no thread stuck, none with an
unrecovered panic) is the robustness statement at that thread bound. -/
theorem Robust.of_single_below [lctx : GoLocalContext] {e : Expr} {σ : state} {g : GlobalState}
    {threads bound : Nat}
    (h : Fresh lctx σ →
      ∀ (n : Nat) (κs : List Observation) (t2 : List Expr) (σ2 : CfgState), n < bound →
      RealNstepsBelow threads n ([e], ((σ, g) : CfgState)) κs (t2, σ2) →
      (∀ e2, e2 ∈ t2 → RealNotStuck e2 σ2) ∧ (∀ e2, e2 ∈ t2 → ¬ UnrecoveredPanic e2)) :
    Robust [] [(e, σ)] g threads bound := by
  intro hfresh _ _ n κs c hsteps hn i tp' σ' hi e' he'
  obtain ⟨tp₁, σ₁, g₁, rfl, hreal⟩ := distCrashNstepsBelow_single (tp := [e]) hsteps
  obtain ⟨hns, hnp⟩ := h (hfresh (e, σ) (by simp)) n κs tp₁ (σ₁, g₁) hn hreal
  obtain rfl : i = 0 := by
    have := (List.getElem?_eq_some_iff.mp hi).1
    simp only [List.length_singleton] at this
    omega
  simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
  obtain ⟨rfl, rfl⟩ := hi
  exact ⟨hns e' he', hnp e' he'⟩

/-- The machines of a deployment of fresh processes start with one thread each. -/
theorem distInit_threads [lctx : GoLocalContext] {es : List (Expr × state)} {g : GlobalState}
    (hf : ∀ m, m ∈ es → Fresh lctx m.2) :
    ∀ (i : Nat) (tp : List Expr) (σ : state), (distInit es g).nodes[i]? = some (tp, σ) →
      σ.threads = 1 := by
  intro i tp σ hi
  simp only [distInit, List.getElem?_map, Option.map_eq_some_iff] at hi
  obtain ⟨m, hm, hmeq⟩ := hi
  cases hmeq
  exact (hf m (List.mem_of_getElem? hm)).2.2

/-- **What a robustness statement says without its thread bound**: from fresh machines, an
execution of `n` steps never has more than `n + 1` threads on a machine, so `Robust … threads
bound` covers every execution (`DistCrashNsteps`, no thread bound) of fewer than
`min bound (threads - 1)` steps. An instance with `threads := bound + 1` thus says exactly what
the statement without a thread bound said (the converse being `Robust.of_single` and its
siblings, which take that statement's hypothesis). -/
theorem Robust.toAll [lctx : GoLocalContext] {crashing stable : List (Expr × state)}
    {g : GlobalState} {threads bound : Nat} (h : Robust crashing stable g threads bound)
    (hf : ∀ m, m ∈ crashing ++ stable → Fresh lctx m.2) (hig : extsInitGlobal g)
    (hil : ∀ m, m ∈ crashing ++ stable → extsInitLocal m.2 g) (n : Nat) (κs : List Observation)
    (c : DistCfg)
    (hs : DistCrashNsteps (crashing.map Prod.fst) n (distInit (crashing ++ stable) g) κs c)
    (hn : n < min bound (threads - 1)) :
    ∀ (i : Nat) (tp : List Expr) (σ : state), c.nodes[i]? = some (tp, σ) →
      ∀ e, e ∈ tp → RealNotStuck e (σ, c.global) ∧ ¬ UnrecoveredPanic e :=
  h hf hig hil n κs c ((DistCrashNstepsBelow.of_single hs (distInit_threads hf)).mono (by omega))
    (by omega)

end facts

end Robustness
end Perennial
