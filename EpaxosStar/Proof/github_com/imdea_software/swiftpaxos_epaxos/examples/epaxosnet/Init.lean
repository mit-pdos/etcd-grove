/-
Package initialization of `github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet`
(item 8, 2026-10-17): its facts and trust-boundary axioms; its `wp_initialize'` is in
`InitLinked.lean` (2026-11-19: the proof applies other packages' `wp_initialize'` and
functions' proofs, so it is a linking module, CLAUDE.md "Import tiers").

Its fact is `True`. Its initializer initializes its imports (it has no initialized
variable).
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.Base
public import Perennial.Proof.encoding.binary.Link
public import Perennial.Proof.errors.Link
public import Perennial.Proof.github_com.goose_lang.primitive.Link
public import Perennial.Proof.math.rand.Link
public import Net.Proof.net.http.Init
public import Perennial.Proof.time.Link
public import Proof.bufio.Init
public import Proof.github_com.anishathalye.porcupine.Init
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.config.Init
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.dlog.Init
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.epaxos.Init
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.master.Init
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.replica.defs.Init
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.state.Init
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.Init
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.scw.Init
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
