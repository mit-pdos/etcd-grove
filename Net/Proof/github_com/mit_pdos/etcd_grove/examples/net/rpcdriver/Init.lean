/-
Package initialization of `github_com.mit_pdos.etcd_grove.examples.net.rpcdriver`
(item 8, 2026-10-17): its facts and trust-boundary axioms; its `wp_initialize'` is in
`InitLinked.lean` (2026-11-19: the proof applies other packages' `wp_initialize'` and
functions' proofs, so it is a linking module, CLAUDE.md "Import tiers").

Its fact is `True`. Its initializer allocates its variables, initializes its imports (net/http's
by its interim axiom, `Net/Proof/net/http/Init.lean`; net/rpc's by its proof,
`Net/Proof/net/rpc/InitLinked.lean`) and stores
`reached`'s function value and `failMsgs`'s slice literal.
-/
module

public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.net.rpcdriver.Base
public import Perennial.Proof.errors.Link
public import Perennial.Proof.github_com.goose_lang.primitive.Link
public import Net.Proof.net.http.Init
public import Perennial.Proof.strings.Link
public import Perennial.Proof.sync.Link
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.net.rpcdriver.service.Init
public import Proof.net.Init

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
