/-
**`ETCD_VERIFY` is off** (sweep repairs 1, B4, 2026-11-07; the user's narrowing (b) via
etcd-grove-82; restated over a concrete reading of the environment, the owner's decision of
2026-11-25). Lean-first.

etcd's `verify` package reads the environment variable `ETCD_VERIFY` at every call
(`verify.IsVerificationEnabled`, `client/pkg/verify/verify.go`): with it set to `all`, `assert` or
`lock` (case-insensitive), the backend's lock checks (`ValidateCalledInsideApply`,
`ValidateCalledOutSideApply`, `ValidateCalledInsideUnittest`) and `VerifyBackendConsistency` run
their checks, which panic outside the apply loop or on an inconsistent backend. Production leaves
it unset; only etcd's test helpers (`client/pkg/testutil/before.go`,
`tests/framework/integration/testing.go`) set it.

An initial-state assumption, over the process environment (#80, env80 2026-12-02: Perennial's `state.env`,
`goEnv`):

* `EtcdVerifyOff` (a definition, of a process: it takes the process's `HeapGS`): the process's value
  of `ETCD_VERIFY` (`goEnv`, `""` when unset), which `os.Getenv("ETCD_VERIFY")` returns
  (`Spec/os/Getenv.lean`), enables no check (`etcdVerifyOffValue`). The closed theorems that start a
  server state the plain per-machine initial-state assumption `σ.env go!"ETCD_VERIFY" = go!""`; each node's proof derives
  `EtcdVerifyOff` from it (the adequacy theorems' `goose_env = σ.env`, `etcdVerifyOff_of_env`). The
  checks (`verify.IsVerificationEnabled`, the backend's lock checks, `VerifyBackendConsistency`) are
  proved under it, and the specs that need it carry it as `⌜EtcdVerifyOff⌝`.
* `etcdVerifyOffValue_unset`: the value of an unset variable, `""`, enables no check.

Until 2026-12-02: `EtcdVerifyOff` was over the opaque `etcdVerifyEnv`, one value for every read of a run
and every machine, which the axiom `os.Getenv.wp_proof` returned (offness only).
Until 2026-11-25: an axiomatized proposition of the program, `verifyEnvOff e`, and its token in the
logic, the axiomatized `envVerifyOffTok` (`envVerifyOff := □ envVerifyOffTok`), handed out by program
start (`goose_adequacy_start`) under `verifyEnvOff e`; no witness could satisfy an axiom constant
(`notes/decisions.md`, "`ETCD_VERIFY` as an environment premise over its value").
-/
module

public import Perennial.GooseLang.Lang
public import Perennial.GooseLang.Lifting
public import Perennial.ProgramLogic.Bounds
public import Proof.strings.Lower

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

/-- **A value of `ETCD_VERIFY` that enables no check** (etcdstorage, 2026-11-20): its lower-case form
(`strings.ToLower`, as `verify.getEnvVerify` takes it; `strings.lowersTo`) is none of `all`,
`assert`, `lock`. -/
def etcdVerifyOffValue (v : GoString) : Prop :=
  strings.lowersTo v go!"all" = false ∧ strings.lowersTo v go!"assert" = false ∧
    strings.lowersTo v go!"lock" = false

/-- **`ETCD_VERIFY` disables etcd's runtime checks in this process** (#80, env80 2026-12-02): the
process's value of the variable (`goEnv`, `""` when unset; its machine's `state.env`) enables no check.
Go evidence: `examples/sweeprepairs/b1` (`TestB4Startup`, `TestB4Off`, `TestB4On`). -/
def EtcdVerifyOff {GF : Iris.BundledGFunctors} {hlc : Iris.HasLC} [GooseExts] [GooseSemantics] [GooseInterp]
    [hG : HeapGS hlc GF] : Prop :=
  etcdVerifyOffValue (goEnv (GF := GF) go!"ETCD_VERIFY")

/-- **The initial-state assumption is satisfiable**: the variable unset (`os.Getenv` returns `""`) enables no
check. -/
theorem etcdVerifyOffValue_unset : etcdVerifyOffValue go!"" := by
  unfold etcdVerifyOffValue; decide

/-- **`EtcdVerifyOff` from the statements' initial-state assumption**: a process whose environment leaves
`ETCD_VERIFY` empty (the closed theorems' `σ.env go!"ETCD_VERIFY" = go!""`, through the adequacy
theorems' `goose_env = σ.env`). -/
theorem etcdVerifyOff_of_env {GF : Iris.BundledGFunctors} {hlc : Iris.HasLC} [GooseExts] [GooseSemantics]
    [GooseInterp] [hG : HeapGS hlc GF] (h : goEnv (GF := GF) go!"ETCD_VERIFY" = go!"") :
    EtcdVerifyOff (GF := GF) := by
  unfold EtcdVerifyOff; rw [h]; exact etcdVerifyOffValue_unset

end EtcdGrove
end Perennial
