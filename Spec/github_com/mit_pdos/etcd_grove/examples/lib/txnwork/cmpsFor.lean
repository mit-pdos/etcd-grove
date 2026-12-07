/- Lean-first (no Rocq counterpart).

`cmpsFor(cmps)` (txnwork.go): the client's comparisons of `cmps`, in order (`cmpM`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.ClientOps

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI github_com.mit_pdos.etcd_grove.examples.lib.txnwork

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

/-- See the file header. -/
abbrev cmpsFor.spec : Prop :=
  ∀ (sl : GoSlice) (cs : List Cmp),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ sl ↦*□ cs }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.cmpsFor)) (Val #sl))
  {{ (out : GoSlice), RET #out; cmpsAt out (cs.map cmpM) }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
