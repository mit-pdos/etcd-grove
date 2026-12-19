/-
`(*kvPrefix).prefixOp(op)` (`client/v3/namespace/kv.go`, #100). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.namespace.Base
public import Proof.go_etcd_io.etcd.client.v3.namespace.Pfx

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI client

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.client.v3.«namespace».Assumptions]

/-- `kv.prefixOp(op)` returns the operation tree under the prefix `q` (`OpT.pfx`: a plain operation's key and
range end prefixed, a nested transaction rebuilt by `OpTxn` of its comparisons and branches prefixed), for a prefix
`prefixInterval` handles (`nsPfxOk`) and an operation whose prefixed requests are of bounded size
(`OpT.lenBnd`: `make`'s length). -/
abbrev kvPrefix.prefixOp.spec : Prop :=
  ∀ (kv : Loc) (q : GoString) (op : go_etcd_io.etcd.client.v3.Op) (t : OpT),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.«namespace» ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      structFieldRef go_etcd_io.etcd.client.v3.«namespace».kvPrefix go!"pfx" kv ↦□ q ∗ opTAtC false op t ∗
      ⌜nsPfxOk q ∧ OpT.lenBnd q.length t⌝ }}
    (App (Val (kv @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.«namespace».kvPrefix.ty @!!
      go!"prefixOp")) (Val #op))
  {{ (op' : go_etcd_io.etcd.client.v3.Op), RET #op'; opTAtC false op' (t.pfx q) }}

end spec

end EtcdGrove
end Perennial
