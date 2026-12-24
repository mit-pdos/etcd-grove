/-
Package initialization of `go_opentelemetry_io.otel.sdk.resource`
(item 8, 2026-10-17): its facts and trust-boundary axioms; its `wp_initialize'` is in
`InitLinked.lean` (2026-11-19: the proof applies other packages' `wp_initialize'` and
functions' proofs, so it is a linking module, CLAUDE.md "Import tiers").

Its fact is `True`. Its initializer allocates its variables, initializes its imports and runs
their translated initializers: error variables
(`errors.New`, and `fmt.Errorf` with one `%w`), the interface assertions, the function values its detectors
call (none is called here) and `platformHostIDReader`, whose method value `read` it takes.
-/
module

public import Proof.go_opentelemetry_io.otel.sdk.resource.Base
public import Perennial.Proof.context.Link
public import Perennial.Proof.errors.Link
public import Perennial.Proof.fmt.Link
public import Perennial.Proof.io.Link
public import Perennial.Proof.strings.Link
public import Perennial.Proof.sync.Link
public import Proof.github_com.google.uuid.Init
public import Proof.go_opentelemetry_io.otel.attribute.Init
public import Proof.go_opentelemetry_io.otel.sdk.Init
public import Proof.go_opentelemetry_io.otel.sdk.internal.attrnorm.Init
public import Proof.go_opentelemetry_io.otel.sdk.internal.x.Init
public import Proof.golang_org.x.sys.unix.Init
public import Proof.net.url.Init
public import Proof.os.Init
public import Proof.os.user.Init
public import Proof.path.filepath.Init
public import Proof.regexp.Init
public import Proof.runtime.Init
public import Proof.fmt.ErrorfWrapVar
public import Perennial.Proof.errors.NewVar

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
