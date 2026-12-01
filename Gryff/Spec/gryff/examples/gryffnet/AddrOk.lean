/- Lean-first (no Rocq counterpart).

`gryffnet.AddrOk`'s spec: whether `a` is a valid address (`Net.addrOk`; hraftnet's, vsrnet's and
etcd/dist's code).
-/
module

public import Gryff.Proof.gryff.examples.gryffnet.DeployRepr
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.Addrs

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : gryff.examples.gryffnet.Assumptions]

open gryff.examples.gryffnet gryff_dist

/-- See the file header. -/
abbrev gryff.examples.gryffnet.AddrOk.spec : Prop :=
  ∀ (a : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.gryff.examples.gryffnet }}
    (App (Val (@! gryff.examples.gryffnet.AddrOk)) (Val #a))
  {{ RET #(Net.addrOk a); True }}

end spec

end Perennial
