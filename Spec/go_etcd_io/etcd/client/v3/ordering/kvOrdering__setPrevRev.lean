/-
`(*kvOrdering).setPrevRev(currRev)` (`client/v3/ordering/kv.go`; #101 item 8, 2026-12-21). Lean-first (no Rocq counterpart).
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

/-- `kv.setPrevRev(currRev)`: write-locks `revMu` (through its guard) and raises `prevRev` to `currRev`, a revision of
the floor `R`. -/
abbrev kvOrdering.setPrevRev.spec : Prop :=
  ∀ (kv : Loc) (R : Int → IProp GF) (cur : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.ordering ∗
      ordRevLk kv R ∗ □ R (sint.Z cur) }}
    (App (Val (kv @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.ordering.kvOrdering.ty @!! go!"setPrevRev")) (Val #cur))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
