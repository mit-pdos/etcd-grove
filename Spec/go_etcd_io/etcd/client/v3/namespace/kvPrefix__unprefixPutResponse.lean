/-
`(*kvPrefix).unprefixPutResponse(resp)` (`client/v3/namespace/kv.go`, #100). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.namespace.Base
public import Proof.go_etcd_io.etcd.client.v3.namespace.Unpfx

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

/-- `kv.unprefixPutResponse(resp)` drops the prefix `q`'s length from the key of the put response's `PrevKv`, if
any, whose `Key` field it owns (`prevKvK`), the key at least that long. -/
abbrev kvPrefix.unprefixPutResponse.spec : Prop :=
  ∀ (kv resp : Loc) (q : GoString) (pk : Loc) (prev : Option EtcdKv),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.«namespace» ∗
      structFieldRef go_etcd_io.etcd.client.v3.«namespace».kvPrefix go!"pfx" kv ↦□ q ∗
      structFieldRef etcdserverpb.PutResponse go!"PrevKv" resp ↦□ pk ∗ prevKvK pk prev ∗
      ⌜∀ v ∈ prev, q.length ≤ v.key.length⌝ }}
    (App (Val (kv @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.«namespace».kvPrefix.ty @!!
      go!"unprefixPutResponse")) (Val #resp))
  {{ RET #(); prevKvK pk (prev.map (EtcdKv.unpfx q.length)) }}

end spec

end EtcdGrove
end Perennial
