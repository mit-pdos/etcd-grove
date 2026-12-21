/-
`(*kvOrdering).getPrevRev()` (`client/v3/ordering/kv.go`; #101 item 8, 2026-12-21). Lean-first (no Rocq counterpart).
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

/-- `kv.getPrevRev()`: read-locks `revMu` with a reader token borrowed from its pool with the caller's `levelTok 0`
(given back after `RUnlock`), and returns `prevRev`, at a revision of the floor `R`. -/
abbrev kvOrdering.getPrevRev.spec : Prop :=
  ∀ (kv : Loc) (R : Int → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.ordering ∗
      ordRevLk kv R ∗ levelTok 0 }}
    (App (Val (kv @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.ordering.kvOrdering.ty @!! go!"getPrevRev")) (Val #()))
  {{ (r : w64), RET #r; levelTok 0 ∗ □ R (sint.Z r) }}

end spec

end EtcdGrove
end Perennial
