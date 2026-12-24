/-
Package initialization of `google_golang_org.protobuf.reflect.protoregistry`
(item 8, 2026-10-17): its facts and trust-boundary axioms; its `wp_initialize'` is in
`InitLinked.lean` (2026-11-19: the proof applies other packages' `wp_initialize'` and
functions' proofs, so it is a linking module, CLAUDE.md "Import tiers").

Its fact is `True`. Its initializer initializes its imports, allocates its variables and runs their
translated initializers: the string `conflictPolicy`, the
function value `ignoreConflict` (built, not called), the two empty registries `GlobalFiles` and `GlobalTypes`, and
`NotFound = errors.New("not found")` of protobuf's `internal/errors`, whose real code is proved.
-/
module

public import Proof.google_golang_org.protobuf.reflect.protoregistry.Base
public import Perennial.Proof.fmt.Link
public import Perennial.Proof.strings.Link
public import Perennial.Proof.sync.Link
public import Proof.google_golang_org.protobuf.internal.errors.Init
public import Proof.google_golang_org.protobuf.reflect.protoreflect.Init
public import Proof.os.Init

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
