/- Lean-first (no Rocq counterpart).

`sortKVs(kvs, target, ord)` (txnwork.go): `kvs` merge-sorted (`sortKVsL`); it may return `kvs` itself (one element or none), so it takes it whole. New.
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
abbrev sortKVs.spec : Prop :=
  ∀ (sl : GoSlice) (kvs : List KV) (t o : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗ sl ↦* kvs ∗ ownSliceCap KV sl (DFrac.own 1) }}
    (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.sortKVs)) (Val #sl)) (Val #t)) (Val #o))
  {{ (out : GoSlice), RET #out; out ↦* sortKVsL kvs t o ∗ ownSliceCap KV out (DFrac.own 1) }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
