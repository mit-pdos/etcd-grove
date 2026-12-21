/-
`ordering.NewKV(kv, orderViolationFunc)` (`client/v3/ordering/kv.go`; #101 item 8, 2026-12-21). Lean-first (no Rocq
counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.ordering.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace ordering

open Iris Iris.BI go_etcd_io.etcd.api.v3 client

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.client.v3.ordering.Assumptions]

/-- `NewKV(kv, vf)` of a view `v` at `p` (`kvViewAt`, #100) is an ordering view at `p` (`kvOrdAt`, see
`Proof/go_etcd_io/etcd/client/v3/ordering/Defs.lean`): its `Put`, `Delete`, `Do` the inner view's, its `Get` and
`Commit` checked against the revision floor `R` (which the caller gives at `0`, the wrapper's first `prevRev`), the
violation function `vf` called only with its precondition `V` (`ordVfOk`). At most `2^30` live threads
(`ThreadBoundLe GF (2 ^ 30)`: the pool of `revMu`'s reader tokens, `notes/bounds-plan.md` B2; #101 item 8, ord-pr). -/
abbrev NewKV.spec : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 30)] (v : GoInterfaceOk) (p : GoString) (γ : KVNames) (wl : Option KVWl) (dup : Bool) (vf : GoFunc)
    (R : Int → IProp GF) (V : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.ordering ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      kvViewAt v p γ wl dup ∗ ordVfOk vf V ∗ □ R 0 }}
    (App (App (Val (@! go_etcd_io.etcd.client.v3.ordering.NewKV)) (Val #(GoInterface.ok v))) (Val #vf))
  {{ (r : GoInterfaceOk), RET #(GoInterface.ok r); kvOrdAt r p γ wl dup R V }}

end spec

end ordering
end EtcdGrove
end Perennial
