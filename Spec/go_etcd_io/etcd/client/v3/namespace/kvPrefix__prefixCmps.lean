/-
`(*kvPrefix).prefixCmps(cs)` (`client/v3/namespace/kv.go`, #100). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.namespace.Base
public import Proof.go_etcd_io.etcd.client.v3.namespace.KVView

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

/-- `kv.prefixCmps(cs)` returns fresh comparisons, each the caller's under the prefix `q`
(`CmpModel.pfx`: the key prefixed, a non-empty range end prefixed or, for the from-key end, the end of `q`'s
range), for a prefix `prefixInterval` handles (`nsPfxOk`) and keys and ends whose prefixed lengths fit Go's
`int` (`make`'s). The caller's comparisons are unchanged. -/
abbrev kvPrefix.prefixCmps.spec : Prop :=
  ∀ (kv : Loc) (q : GoString) (csl : GoSlice) (ms : List CmpModel),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.«namespace» ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      structFieldRef go_etcd_io.etcd.client.v3.«namespace».kvPrefix go!"pfx" kv ↦□ q ∗ cmpsAt csl ms ∗
      ⌜nsPfxOk q ∧ ∀ m ∈ ms, q.length + m.key.length < 2 ^ 63 ∧ q.length + m.rangeEnd.length < 2 ^ 63⌝ }}
    (App (Val (kv @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.«namespace».kvPrefix.ty @!!
      go!"prefixCmps")) (Val #csl))
  {{ (sl : GoSlice), RET #sl; cmpsAt sl (ms.map (CmpModel.pfx q)) }}

end spec

end EtcdGrove
end Perennial
