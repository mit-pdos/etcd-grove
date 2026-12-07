/- Lean-first (no Rocq counterpart).

`isWrite(in)` (txnwork.go): whether an operation may write (`isWriteL`: a put, a delete, a transaction with a write at any depth).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Defs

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
abbrev isWrite.spec : Prop :=
  ∀ (x : Input) (m : InM),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗ inOwn x m }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.isWrite)) (Val #x))
  {{ RET #(isWriteL m); True }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
