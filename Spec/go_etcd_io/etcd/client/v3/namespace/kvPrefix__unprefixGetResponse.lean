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

open Iris Iris.BI go_etcd_io.etcd.api.v3 client

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.client.v3.«namespace».Assumptions]

/-- `kv.unprefixGetResponse(resp)` drops the prefix `q`'s length from every key of the range response's `Kvs`,
whose `Key` fields it owns (`kvsIsK`), each key at least that long (`Key[len(kv.pfx):]` does not panic). The
rest of the response is untouched (a transaction's nested range response, `unprefixTxnResponse`, has the
same `Kvs`). -/
abbrev kvPrefix.unprefixGetResponse.spec : Prop :=
  ∀ (kv resp : Loc) (q : GoString) (sl : GoSlice) (ps : List Loc) (kvs : List EtcdKv),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.«namespace» ∗
      structFieldRef go_etcd_io.etcd.client.v3.«namespace».kvPrefix go!"pfx" kv ↦□ q ∗
      structFieldRef etcdserverpb.RangeResponse go!"Kvs" resp ↦□ sl ∗ sl ↦*□ ps ∗ kvsIsK ps kvs ∗
      ⌜∀ v ∈ kvs, q.length ≤ v.key.length⌝ }}
    (App (Val (kv @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.«namespace».kvPrefix.ty @!!
      go!"unprefixGetResponse")) (Val #resp))
  {{ RET #(); kvsIsK ps (kvs.map (EtcdKv.unpfx q.length)) }}

end spec

end EtcdGrove
end Perennial
