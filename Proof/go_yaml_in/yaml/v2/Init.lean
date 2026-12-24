/-
Package initialization of `go_yaml_in.yaml.v2`
(item 8, 2026-10-17): its facts and trust-boundary axioms; its `wp_initialize'` is in
`InitLinked.lean` (2026-11-19: the proof applies other packages' `wp_initialize'` and
functions' proofs, so it is a linking module, CLAUDE.md "Import tiers").

Its fact is `True`. Its initializer initializes its imports, allocates its variables and runs their
translated initializers (`reflect.TypeOf`s, slice
literals, two maps), then its translated `init()` (`resolve.go`), which fills `resolveTable` and `resolveMap`.
`base60float` (`encode.go:298`) and `yamlStyleFloat` (`resolve.go:84`), `regexp.MustCompile` of constant patterns, are
goose `[[skip]]`s.
-/
module

public import Proof.go_yaml_in.yaml.v2.Base
public import Perennial.Proof.bytes.Link
public import Perennial.Proof.errors.Link
public import Perennial.Proof.fmt.Link
public import Perennial.Proof.io.Link
public import Perennial.Proof.math.Link
public import Perennial.Proof.reflect.Link
public import Perennial.Proof.sort.Link
public import Perennial.Proof.strconv.Link
public import Perennial.Proof.strings.Link
public import Perennial.Proof.sync.Link
public import Perennial.Proof.time.Link
public import Perennial.Proof.unicode.Link
public import Perennial.Proof.unicode.utf8.Link
public import Proof.encoding.base64.Init
public import Proof.regexp.Init
public import Proof.go_yaml_in.yaml.v2.Resolve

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
