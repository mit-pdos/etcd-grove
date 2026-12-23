/- Lean-first (no Rocq counterpart).

# The store's closed adequacy theorem, linked (2026-10-19)

`kv_adequate`: `Adequacy.lean`'s `kv_adequate_of` applied to the linked result `raft_kvwitness.wp_Main`
(`Link.lean`: `Main`'s proof with every callee's linked, the store's, raft's, lintest's and
porcupine's); `raft_kvwitness_adequate`, the same for `MainWitness` (2026-10-21, W4). A separate
file so that `Adequacy.lean` builds without the store's proofs.
-/
module

public import RaftWitness.Proof.github_com.mit_pdos.etcd_grove.examples.raft.kvwitness.Adequacy
public import RaftWitness.Proof.github_com.mit_pdos.etcd_grove.examples.raft.kvwitness.Link

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

attribute [local instance] trivialExts trivialExtsSemantics trivialExtsInterp trivialExts_hasReflect trivialExts_hasClock

section adequacy
variable [go_gctx : GoGlobalContext]

/-- `Main`'s linked result at `kvGF` (whose `NaInvG` slot porcupine's results take). -/
theorem kv_wp_Main_kvGF [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : kvMainSpec := by
  intros
  exact raft_kvwitness.wp_Main

/-- **Porcupine never rejects the store's trace** (`kv_adequate_of`, `Adequacy.lean`, with
`Main`'s linked result): every real execution of `kvProgram` (the store package's
initialization, then `Main()`, which starts the 3-node raft cluster, runs the randomized
linearizability test and panics unless porcupine answers `Ok`) from a fresh state with one
thread, of `n < 2^63` steps: the main thread's result, if any, is `#()`; no thread is stuck; no
thread has ended in a panic. -/
theorem kv_adequate [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [lctx : GoLocalContext] [sem : go.Semantics]
    [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.kvwitness.Assumptions]
    (hfips : crypto.fips140.godebugFips140 = go!"" ∨ crypto.fips140.godebugFips140 = go!"off")
    (σ : state) (g : GlobalState) (Hlctx : σ.goState.goLctx = lctx) (Hinit : IsInit σ)
    (Hthreads : σ.threads = 1)
    (n : Nat) (Hn : n < 2 ^ 63) (κs : List Observation) (t2 : List Expr) (σ2 : CfgState)
    (Hsteps : RealNsteps n ([kvProgram], ((σ, g) : CfgState)) κs (t2, σ2)) :
    (∀ v t2', t2 = Val v :: t2' → v = #()) ∧
    (∀ e2, e2 ∈ t2 → RealNotStuck e2 σ2) ∧
    (∀ e2, e2 ∈ t2 → ¬ UnrecoveredPanic e2) :=
  kv_adequate_of kv_wp_Main_kvGF hfips σ g Hlctx Hinit Hthreads n Hn κs t2 σ2 Hsteps

/-- `MainWitness`'s linked result at `kvGF`. -/
theorem kv_wp_MainWitness_kvGF [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : kvMainWitnessSpec := by
  intros
  exact raft_kvwitness.wp_MainWitness

/-- **Porcupine never rejects the trace of the store with a witness** (`kv_witness_adequate_of`,
`Adequacy.lean`, with `MainWitness`'s linked result): every real execution of
`kvProgramWitness` (the store package's initialization, then `MainWitness()`, which starts the
cluster of two voters and a witness, runs the randomized linearizability test and panics unless
porcupine answers `Ok`) from a fresh state with one thread, of `n < 2^63` steps: the main
thread's result, if any, is `#()`; no thread is stuck; no thread has ended in a panic. -/
theorem raft_kvwitness_adequate [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [lctx : GoLocalContext] [sem : go.Semantics]
    [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.kvwitness.Assumptions]
    (hfips : crypto.fips140.godebugFips140 = go!"" ∨ crypto.fips140.godebugFips140 = go!"off")
    (σ : state) (g : GlobalState) (Hlctx : σ.goState.goLctx = lctx) (Hinit : IsInit σ)
    (Hthreads : σ.threads = 1)
    (n : Nat) (Hn : n < 2 ^ 63) (κs : List Observation) (t2 : List Expr) (σ2 : CfgState)
    (Hsteps : RealNsteps n ([kvProgramWitness], ((σ, g) : CfgState)) κs (t2, σ2)) :
    (∀ v t2', t2 = Val v :: t2' → v = #()) ∧
    (∀ e2, e2 ∈ t2 → RealNotStuck e2 σ2) ∧
    (∀ e2, e2 ∈ t2 → ¬ UnrecoveredPanic e2) :=
  kv_witness_adequate_of kv_wp_MainWitness_kvGF hfips σ g Hlctx Hinit Hthreads n Hn κs t2 σ2 Hsteps

end adequacy

end EtcdGrove
end Perennial

#print axioms Perennial.EtcdGrove.kv_adequate
#print axioms Perennial.EtcdGrove.raft_kvwitness_adequate
