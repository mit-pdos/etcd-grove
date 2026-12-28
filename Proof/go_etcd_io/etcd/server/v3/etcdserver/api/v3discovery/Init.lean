/-
Package initialization of `go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery`
(item 8, 2026-10-17): its facts and trust-boundary axioms; its `wp_initialize'` is in
`InitLinked.lean` (2026-11-19: the proof applies other packages' `wp_initialize'` and
functions' proofs, so it is a linking module, CLAUDE.md "Import tiers").

Its fact (`discInit`, `v3discovery/PkgInit.lean`; discovery, 2026-12-28, `True` until then): its error
variables hold their `errors.New` errors, and the retry bounds their values. Its initializer initializes its
imports, allocates its variables and runs their translated initializers (`discovery.go`: `errors.New` calls, and
`nRetries = uint(math.MaxUint32)` and `maxExponentialRetries = uint(8)`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.PkgInit
public import Perennial.Proof.context.Link
public import Perennial.Proof.errors.Link
public import Perennial.Proof.math.Link
public import Perennial.Proof.sort.Link
public import Perennial.Proof.strconv.Link
public import Perennial.Proof.strings.Link
public import Perennial.Proof.time.Link
public import Proof.github_com.jonboulle.clockwork.Init
public import Proof.go_etcd_io.etcd.client.pkg.v3.types.Init
public import Proof.go_etcd_io.etcd.client.v3.Init
public import Proof.go_uber_org.zap.Init
public import Proof.path.Init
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
