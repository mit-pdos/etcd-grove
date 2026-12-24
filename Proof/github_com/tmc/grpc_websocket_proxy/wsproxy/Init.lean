/-
Package initialization of `github_com.tmc.grpc_websocket_proxy.wsproxy`
(item 8, 2026-10-17): its facts and trust-boundary axioms; its `wp_initialize'` is in
`InitLinked.lean` (2026-11-19: the proof applies other packages' `wp_initialize'` and
functions' proofs, so it is a linking module, CLAUDE.md "Import tiers").

Its fact is `True`. Its initializer initializes its imports, allocates its variables and runs their
translated initializers: two strings, the map
literal `defaultHeadersToForward` and `upgrader`, a struct literal with a function literal (built, not called).
-/
module

public import Proof.github_com.tmc.grpc_websocket_proxy.wsproxy.Base
public import Perennial.Proof.fmt.Link
public import Perennial.Proof.io.Link
public import Perennial.Proof.strings.Link
public import Perennial.Proof.time.Link
public import Proof.bufio.Init
public import Proof.github_com.gorilla.websocket.Init
public import Proof.github_com.sirupsen.logrus.Init
public import Proof.golang_org.x.net.context.Init
public import Proof.net.http.Init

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
