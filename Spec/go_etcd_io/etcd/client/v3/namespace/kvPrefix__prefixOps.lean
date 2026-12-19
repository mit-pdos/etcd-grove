/-
`(*kvPrefix).prefixOps(ops)` (`client/v3/namespace/kv.go`, #100). Lean-first (no Rocq counterpart).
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

/-- `kv.prefixOps(ops)` returns a fresh slice of the operation trees under the prefix `q` (`OpT.pfxL`,
`prefixOp` of each). -/
abbrev kvPrefix.prefixOps.spec : Prop :=
  ∀ (kv : Loc) (q : GoString) (sl : GoSlice) (ts : List OpT),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.«namespace» ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      structFieldRef go_etcd_io.etcd.client.v3.«namespace».kvPrefix go!"pfx" kv ↦□ q ∗ opsTAt sl ts ∗
      ⌜nsPfxOk q ∧ OpT.lenBndL q.length ts⌝ }}
    (App (Val (kv @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.«namespace».kvPrefix.ty @!!
      go!"prefixOps")) (Val #sl))
  {{ (sl' : GoSlice), RET #sl'; opsTAt sl' (OpT.pfxL q ts) }}

end spec

end EtcdGrove
end Perennial
