/- Lean-first (no Rocq counterpart).

`scw.AddrOk`'s spec: whether `a` is a valid address (`Net.addrOk`; etcd/dist's code). The callee spec of
every self-checking workload's deployment check (notes/scw.md).
-/
module

public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.scw.Base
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
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.scw.Assumptions]

open github_com.mit_pdos.etcd_grove.examples.lib.scw

/-- See the file header. -/
abbrev github_com.mit_pdos.etcd_grove.examples.lib.scw.AddrOk.spec : Prop :=
  ∀ (a : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.scw }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.scw.AddrOk)) (Val #a))
  {{ RET #(Net.addrOk a); True }}

end spec

end Perennial
