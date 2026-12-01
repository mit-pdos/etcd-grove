/- Lean-first (no Rocq counterpart).

`rabianet.AddrOk`'s spec: whether `a` is a valid address (`Net.addrOk`; hraftnet's and etcd/dist's code).
-/
module

public import Rabia.Proof.rabia.examples.rabianet.DeployRepr
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.Addrs

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : rabia.examples.rabianet.Assumptions]

open rabia.examples.rabianet rabia_dist

/-- See the file header. -/
abbrev rabia.examples.rabianet.AddrOk.spec : Prop :=
  ∀ (a : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.rabia.examples.rabianet }}
    (App (Val (@! rabia.examples.rabianet.AddrOk)) (Val #a))
  {{ RET #(Net.addrOk a); True }}

end spec

end Perennial
