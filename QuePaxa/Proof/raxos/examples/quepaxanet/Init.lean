/-
Package initialization of `raxos.examples.quepaxanet`
(item 8, 2026-10-17): its facts and trust-boundary axioms; its `wp_initialize'` is in
`InitLinked.lean` (2026-11-19: the proof applies other packages' `wp_initialize'` and
functions' proofs, so it is a linking module, CLAUDE.md "Import tiers").

Its fact is `True`. Its initializer initializes its imports (it has no initialized
variable).
-/
module

public import QuePaxa.Proof.raxos.examples.quepaxanet.Base
public import Perennial.Proof.encoding.binary.Link
public import Perennial.Proof.io.Link
public import Perennial.Proof.log.Link
public import Perennial.Proof.math.rand.Link
public import Perennial.Proof.strings.Link
public import Perennial.Proof.sync.Link
public import Perennial.Proof.time.Link
public import Proof.bufio.Init
public import Proof.github_com.anishathalye.porcupine.Init
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.Init
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.scw.Init
public import Proof.net.Init
public import QuePaxa.Proof.raxos.configuration.Init
public import QuePaxa.Proof.raxos.proto.client.Init
public import QuePaxa.Proof.raxos.replica.src.Init
public import QuePaxa.Proof.gopkg_in.yaml_v2.Init
public import Proof.github_com.go_redis.redis.v8.Init
public import Proof.encoding.gob.Init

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
