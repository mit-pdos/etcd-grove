/-
**`os/signal.Notify` over an `opaque` body** (etcd-grove#94 N10, 2026-12-15; coordinator-E's batch plan
7742304004). `Notify`, names-only, whose axioms named the table entry (`Notify.lean`), is goose `trusted`
(`Code/os/signal.toml`): its body is an `opaque Notify.impl` (`TrustedCode/os/signal.lean`), the same in
every semantics instance, to which the package's `Assumptions` pin the entry (`FuncUnfold`).
`NotifyQuiet.implSpec impl sigs` is `NotifyQuiet.spec sigs` with the body `impl` in place of the entry;
the two axioms are it for `Notify.impl` at the two signal lists, the environment claims of `Notify.lean`'s
header; `Notify.lean`'s `wp_proof*` are theorems from them. Witness: `ImplOkWitness.lean`.
-/
module

public import Proof.os.signal.Spec

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial.os.signal

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section stmts
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]

/-- `NotifyQuiet.spec sigs` of the body `impl` in place of the table entry (etcd-grove#94 N10). -/
abbrev NotifyQuiet.implSpec (impl : val) (sigs : List os.Signal) : Prop :=
  sigs ≠ [] → ∀ (c : GoChan) (sig : GoSlice) (dq : DFrac), c ≠ chan.nil →
    {{ isPkgInit (PROP := IProp GF) pkg_id.os.signal ∗ sig ↦*{dq} sigs }}
      (App (App (Val impl) (Val #c)) (Val #sig))
    {{ RET #(); sig ↦*{dq} sigs }}

end stmts

section axioms
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]

include sem in
/-- **Trust-boundary axiom, environment claim** (`Notify.lean`'s header; until etcd-grove#94 N10 the
axiom `os.signal.Notify.wp_proofQuietSigs`, over the table entry): nobody sends SIGINT or SIGTERM. -/
axiom Notify.implOkQuietSigs [_root_.Perennial.os.signal.Assumptions] : NotifyQuiet.implSpec (GF := GF) Notify.impl quietSigs

include sem in
/-- **Trust-boundary axiom, environment claim** (`Notify.lean`'s header; until etcd-grove#94 N10 the
axiom `os.signal.Notify.wp_proofUsr1Sigs`, over the table entry): nobody sends SIGUSR1. -/
axiom Notify.implOkUsr1Sigs [_root_.Perennial.os.signal.Assumptions] : NotifyQuiet.implSpec (GF := GF) Notify.impl usr1Sigs

end axioms

end Perennial.os.signal
