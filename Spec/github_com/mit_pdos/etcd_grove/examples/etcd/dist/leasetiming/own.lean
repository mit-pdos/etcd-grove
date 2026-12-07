/- Lean-first (no Rocq counterpart).

`own(key)` (`examples/etcd/dist/leasetiming`): key's ownership key, `key + "/own"`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Assumptions]

/-- See the file header. -/
abbrev own.spec : Prop :=
  ∀ (key : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.own)) (Val #key))
  {{ RET #(key ++ go!"/own"); True }}

end spec

end leasetiming
end EtcdGrove
end Perennial
