/- Lean-first (no Rocq counterpart).

# `raft/kvwitness`: the top-level robustness results, stated

`kv_porcupine_robust`, `raft_kvwitness_porcupine_robust`: the example's closed theorems as instances of the generic robustness statement
(`Robustness/Statement.lean`, `Robust crashing stable g threads bound`: in every execution of the
machines that may crash and restart and of those that never crash, each a fresh Go process, of
fewer than `bound` steps along which every machine keeps fewer than `threads` threads,
no thread is stuck and none has an unrecovered panic). This file only
states them (to audit); the proofs are in
`RaftWitness/Proof/github_com/mit_pdos/etcd_grove/examples/raft/kvwitness/TopLevelRobustness.lean`.

**The `fips140` setting** (a premise on the machines' initial state, the plain line before the
conclusion): every process is launched with `GODEBUG`'s `fips140` setting unset or `off`
(`crypto.fips140.godebugFips140`, Perennial's opaque text of the setting). The model has one
`godebugFips140` for all machines, which is the same condition on each of them. Go reads the setting
once, at `crypto/internal/fips140`'s `init` (which the program runs: raft imports `crypto/rand`), and it
cannot change afterwards. Any value other than `on`, `only`, `debug`, `off` or `""` panics there;
`on`, `only` and `debug` turn on FIPS 140-3 mode, which the models do not describe.
-/
module

public import RaftWitness.Proof.github_com.mit_pdos.etcd_grove.examples.raft.kvwitness.TopLevelDefs
public import Robustness.Statement

@[expose] public section

noncomputable section

set_option pp.fullNames true

set_option linter.unusedSectionVars false

namespace Perennial

namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section closed

attribute [local instance] trivialExts trivialExtsSemantics trivialExtsInterp trivialExts_hasClock

variable [go_gctx : GoGlobalContext]

/-- **`kv_porcupine_safe` as a robustness statement** (`Robustness.Robust`,
`Robustness/Statement.lean`): the program alone on one machine that never crashes,
a fresh Go process (`Robust`'s premise), under `kv_porcupine_safe`'s other hypotheses: in every
execution of fewer than `2 ^ 63` steps no thread is stuck and none has an unrecovered panic. -/
def kv_porcupine_robust.spec : Prop :=
  ∀ [lctx : GoLocalContext] [sem : go.Semantics]
    [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.kvwitness.Assumptions]
    (σ : state) (g : GlobalState),
    (crypto.fips140.godebugFips140 = go!"" ∨ crypto.fips140.godebugFips140 = go!"off") →
    Robustness.Robust [] [(kvProgram, σ)] g (threads := 2 ^ 63 + 1)
      (bound := 2 ^ 63)

/-- **`raft_kvwitness_porcupine_safe` as a robustness statement** (`Robustness.Robust`,
`Robustness/Statement.lean`): the program alone on one machine that never crashes,
a fresh Go process (`Robust`'s premise), under `raft_kvwitness_porcupine_safe`'s other hypotheses: in every
execution of fewer than `2 ^ 63` steps no thread is stuck and none has an unrecovered panic. -/
def raft_kvwitness_porcupine_robust.spec : Prop :=
  ∀ [lctx : GoLocalContext] [sem : go.Semantics]
    [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.kvwitness.Assumptions]
    (σ : state) (g : GlobalState),
    (crypto.fips140.godebugFips140 = go!"" ∨ crypto.fips140.godebugFips140 = go!"off") →
    Robustness.Robust [] [(kvProgramWitness, σ)] g (threads := 2 ^ 63 + 1)
      (bound := 2 ^ 63)

end closed
end EtcdGrove
end Perennial

end
