/-
`(*kvPrefix).unprefixGetResponse(resp)` (`client/v3/namespace/kv.go`, #100). Lean-first (no Rocq counterpart).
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

/-- `kv.unprefixGetResponse(resp)` drops the prefix `q`'s length from every key of the range response it owns
the keys of (`rangeRespMsgK`), each at least that long (`Key[len(kv.pfx):]` does not panic). -/
abbrev kvPrefix.unprefixGetResponse.spec : Prop :=
  ∀ (kv resp : Loc) (q : GoString) (m : RangeRespM),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.«namespace» ∗
      structFieldRef go_etcd_io.etcd.client.v3.«namespace».kvPrefix go!"pfx" kv ↦□ q ∗
      rangeRespMsgK resp m ∗ ⌜∀ v ∈ m.kvs, q.length ≤ v.key.length⌝ }}
    (App (Val (kv @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.«namespace».kvPrefix.ty @!!
      go!"unprefixGetResponse")) (Val #resp))
  {{ RET #(); rangeRespMsgK resp (m.unpfx q.length) }}

end spec

end EtcdGrove
end Perennial
