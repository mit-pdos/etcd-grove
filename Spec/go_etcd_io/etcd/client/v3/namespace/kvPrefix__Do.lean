/-
`(*kvPrefix).Do(ctx, op)` (`client/v3/namespace/kv.go`, #100). Lean-first (no Rocq counterpart).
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

/-- A `*kvPrefix` `kv` of prefix `q` over a `KV` `v` whose `Do` is the view's at `p` (`kvViewDo`) has the
view's `Do` at `p ++ q` (`kvViewDo`): the inner `Do` of the operation prefixed (`prefixOp`), then by the reply's
non-nil field (the others nil: `doOthersNil`) its keys stripped of `q` (`unprefixGetResponse`,
`unprefixPutResponse`, `unprefixDeleteResponse`), for a prefix `prefixInterval` handles (`nsPfxOk q`). -/
abbrev kvPrefix.Do.spec : Prop :=
  ∀ (kv : Loc) (v : GoInterfaceOk) (p q : GoString) (γ : KVNames) (wl : Option KVWl) (dup : Bool),
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.«namespace» ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      structFieldRef go_etcd_io.etcd.client.v3.«namespace».kvPrefix go!"KV" kv ↦□ GoInterface.ok v ∗
      structFieldRef go_etcd_io.etcd.client.v3.«namespace».kvPrefix go!"pfx" kv ↦□ q ∗
      kvViewDo v p γ wl dup ∗ ⌜nsPfxOk q⌝ ⊢
    kvViewDo ⟨go.GoType.PointerType go_etcd_io.etcd.client.v3.«namespace».kvPrefix.ty, #kv⟩ (p ++ q) γ wl dup

end spec

end EtcdGrove
end Perennial
