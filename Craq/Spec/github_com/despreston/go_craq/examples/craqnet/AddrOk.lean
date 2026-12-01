/- Lean-first (no Rocq counterpart).

`craqnet.AddrOk`'s spec: whether `a` is a valid address (`Net.addrOk`; hraftnet's and etcd/dist's code).
-/
module

public import Craq.Proof.github_com.despreston.go_craq.examples.craqnet.DeployRepr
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
variable [package_sem : github_com.despreston.go_craq.examples.craqnet.Assumptions]

open github_com.despreston.go_craq.examples.craqnet craq_dist

/-- See the file header. -/
abbrev github_com.despreston.go_craq.examples.craqnet.AddrOk.spec : Prop :=
  ∀ (a : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.despreston.go_craq.examples.craqnet }}
    (App (Val (@! github_com.despreston.go_craq.examples.craqnet.AddrOk)) (Val #a))
  {{ RET #(Net.addrOk a); True }}

end spec

end Perennial
