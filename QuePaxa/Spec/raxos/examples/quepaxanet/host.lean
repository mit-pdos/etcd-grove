/- Lean-first (no Rocq counterpart).

`quepaxanet.host`'s spec: `strings.Split(addr, ":")[0]`, what precedes the first `:` (`hostOf`), on
every string (`strings.Split` returns at least one field).
-/
module

public import QuePaxa.Proof.raxos.examples.quepaxanet.DeployRepr

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : raxos.examples.quepaxanet.Assumptions]

open raxos.examples.quepaxanet quepaxa_dist

/-- `host(addr)` returns what precedes the first `:` (`hostOf`). -/
abbrev raxos.examples.quepaxanet.host.spec : Prop :=
  ∀ (a : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.raxos.examples.quepaxanet }}
    (App (Val (@! raxos.examples.quepaxanet.host)) (Val #a))
  {{ RET #(hostOf a); True }}

end spec

end Perennial
