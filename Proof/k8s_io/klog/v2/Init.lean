/-
Package initialization of `k8s_io.klog.v2`
(item 8, 2026-10-17): its facts and trust-boundary axioms; its `wp_initialize'` is in
`InitLinked.lean` (2026-11-19: the proof applies other packages' `wp_initialize'` and
functions' proofs, so it is a linking module, CLAUDE.md "Import tiers").

Its fact (`klogInit`, `storage/etcd3/Base.lean`): of the global `logging`, `verbosity` and
`filterLength` are 0, `logger` is `nil` and `loggerOptions.contextualLogger` is `false`, read-only for good, and
`klogLogger` holds a fixed logger. Its initializer
initializes its imports, allocates `logging` and `commandLine` (zero: they have no initializer), runs `klogLogger`'s
translated initializer, `logr.New(&klogger{})` (2026-12-28), stepping into `logr.New`, `Logger.setSink` and
`klogger.Init`, and runs its `init` functions: the translated `init.0` (`klog.go:426`: the settings and the flags;
2026-12-28, until then a model that did nothing), by its spec (`Spec/k8s_io/klog/v2/init__0.lean`), and `init.1`
(`klog_file.go:52`: the host's name), a trusted no-op (`TrustedCode/k8s_io/klog/v2.lean`).
-/
module

public import Proof.k8s_io.apiserver.pkg.storage.etcd3.Base
public import Perennial.Proof.bytes.Link
public import Perennial.Proof.fmt.Link
public import Perennial.Proof.io.Link
public import Perennial.Proof.strconv.Link
public import Perennial.Proof.strings.Link
public import Perennial.Proof.sync.Link
public import Perennial.Proof.sync.atomic.Link
public import Perennial.Proof.time.Link
public import Proof.flag.Init
public import Proof.github_com.go_logr.logr.Init
public import Proof.k8s_io.klog.v2.internal.buffer.Init
public import Proof.k8s_io.klog.v2.internal.clock.Init
public import Proof.k8s_io.klog.v2.internal.severity.Init
public import Proof.runtime.Init

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option linter.iris.dupNamespace false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial

/-- `x ∈ [a, ..., x, ...]`, linear in the list (`simp` overflows on the long ones). -/
local macro "mem_tac" : tactic =>
  `(tactic| repeat (first | exact List.Mem.head _ | apply List.Mem.tail))

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

end Perennial
