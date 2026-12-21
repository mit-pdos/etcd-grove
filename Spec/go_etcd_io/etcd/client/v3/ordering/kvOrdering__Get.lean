/-
`(*kvOrdering).Get(ctx, key, opts...)` (`client/v3/ordering/kv.go`; #101 item 8, 2026-12-21). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.ordering.Obj

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 client ordering

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.client.v3.ordering.Assumptions]

/-- The `*kvOrdering` `kv` over the view `v` at `p` (`ordObj`) has the ordering view's `Get` (`kvOrdGet`): `getPrevRev`,
`OpGet`, then the inner `Do` with the update checked at the answer's revision (`ordQ`); an answer at or above
`prevRev` is returned (a higher one recorded, `setPrevRev`), one below it calls the violation function, whose error
is returned. -/
abbrev kvOrdering.Get.spec : Prop :=
  ∀ (kv : Loc) (v : GoInterfaceOk) (p : GoString) (γ : KVNames) (wl : Option KVWl) (dup : Bool)
    (R : Int → IProp GF) (V : IProp GF),
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.ordering ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      ordObj kv v p γ wl dup R V ⊢
    kvOrdGet ⟨go.GoType.PointerType go_etcd_io.etcd.client.v3.ordering.kvOrdering.ty, #kv⟩ p γ R V

end spec

end EtcdGrove
end Perennial
