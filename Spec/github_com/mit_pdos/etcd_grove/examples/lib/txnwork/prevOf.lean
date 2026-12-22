/- Lean-first (no Rocq counterpart).

`prevOf(in, kvs, end)` (txnwork.go): a put's (`end` empty) or a delete's previous key-values on the store
`kvs` before it (`prevOfL`: with `in.Prev`, the key-values of its key or range, in key order; none
without). New (#101 item 11).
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
abbrev prevOf.spec : Prop :=
  ∀ (x : Input) (m : InM) (sl : GoSlice) (es : List entry) (dq : DFrac) (e : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗ inOwn x m ∗ sl ↦*{dq} es }}
    (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.prevOf)) (Val #x)) (Val #sl)) (Val #e))
  {{ (out : GoSlice), RET #out; sl ↦*{dq} es ∗ out ↦*□ prevOfL m es e }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
