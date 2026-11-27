/-
`tl.Pending()` (`wait_time.go`, etcd-io/etcd#22495). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.pkg.v3.wait.TimeList

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI _root_.Perennial.go_etcd_io.etcd.pkg.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `tl.Pending()`: some `int` (`len(tl.m)` under the lock; its value is not stated: the
server only exports it as a metric). -/
abbrev wait.timeList.Pending.spec : Prop :=
  ∀ (tl : Loc) (P : w64 → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.wait ∗ isTimeList tl P }}
    (App (Val (tl @!! go.GoType.PointerType wait.timeList.ty @!! go!"Pending")) (Val #()))
  {{ (n : w64), RET #n; True }}

end spec

end EtcdGrove
end Perennial
