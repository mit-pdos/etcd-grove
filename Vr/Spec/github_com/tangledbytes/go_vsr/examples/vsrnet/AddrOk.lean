/- Lean-first (no Rocq counterpart).

`vsrnet.AddrOk`'s spec: whether `a` is a valid address (`Net.addrOk`; hraftnet's and etcd/dist's code).
-/
module

public import Vr.Proof.github_com.tangledbytes.go_vsr.examples.vsrnet.DeployRepr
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
variable [package_sem : github_com.tangledbytes.go_vsr.examples.vsrnet.Assumptions]

open github_com.tangledbytes.go_vsr.examples.vsrnet vr_dist

/-- See the file header. -/
abbrev github_com.tangledbytes.go_vsr.examples.vsrnet.AddrOk.spec : Prop :=
  ∀ (a : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.tangledbytes.go_vsr.examples.vsrnet }}
    (App (Val (@! github_com.tangledbytes.go_vsr.examples.vsrnet.AddrOk)) (Val #a))
  {{ RET #(Net.addrOk a); True }}

end spec

end Perennial
