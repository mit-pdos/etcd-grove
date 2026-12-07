/- Lean-first (no Rocq counterpart).

`rangeOpts(end, o)` (txnwork.go): the client's options of a range `[key, end)` with the options `o`
(`rangeOptsM`), each closure needing the resource `R` it returns (`optsAtRes`): `WithSort(SortByKey,
SortAscend)`'s closure writes the order it captured (`WithFirstKey`'s case). New.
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
abbrev rangeOpts.spec : Prop :=
  ∀ (e : GoString) (o : ROpt),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.rangeOpts)) (Val #e)) (Val #o))
  {{ (sl : GoSlice), RET #sl; ∃ R : IProp GF, R ∗ optsAtRes sl (rangeOptsM e o) R }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
