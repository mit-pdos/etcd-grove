/-
`namespace.NewKV(kv, prefix)` (`client/v3/namespace/kv.go`, #100). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.namespace.Base
public import Proof.go_etcd_io.etcd.client.v3.namespace.KVView

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace «namespace»

open Iris Iris.BI client

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.client.v3.«namespace».Assumptions]

/-- `NewKV(kv, q)` of a view at `p` is the view at `p ++ q` (`kvViewAt`), for a prefix `prefixInterval`
handles (`nsPfxOk q`: `issues/etcd-namespace-prefix-ff-fromkey-panic.md`) and that is not empty
(`q ≠ []`: the wrapper forwards a request for the empty key, which an option may produce, as `q ++ []`;
the inner view needs a non-empty key). -/
abbrev NewKV.spec : Prop :=
  ∀ (v : GoInterfaceOk) (p q : GoString) (γ : KVNames) (wl : Option KVWl) (dup : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.«namespace» ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      kvViewAt v p γ wl dup ∗ ⌜nsPfxOk q⌝ ∗ ⌜q ≠ []⌝ }}
    (App (App (Val (@! go_etcd_io.etcd.client.v3.«namespace».NewKV)) (Val #(GoInterface.ok v))) (Val #q))
  {{ (r : GoInterfaceOk), RET #(GoInterface.ok r); kvViewAt r (p ++ q) γ wl dup }}

end spec

end «namespace»
end EtcdGrove
end Perennial
