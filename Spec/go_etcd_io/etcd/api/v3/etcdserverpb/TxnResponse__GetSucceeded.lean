/-
`etcdserverpb.TxnResponse.GetSucceeded()` (`api/etcdserverpb/rpc.pb.go`, translated for v3rpc's `logUnaryRequestStats`,
2026-12-22). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.cache.v3.Base

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

/-- `r.GetSucceeded()` of a non-nil `*TxnResponse`: its `Succeeded` (read-only). -/
abbrev TxnResponse.GetSucceeded.spec : Prop :=
  ∀ (r : Loc) (v : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗ ⌜r ≠ null⌝ ∗
      structFieldRef etcdserverpb.TxnResponse go!"Succeeded" r ↦□ v }}
    (App (Val (r @!! go.GoType.PointerType etcdserverpb.TxnResponse.ty @!! go!"GetSucceeded"))
      (Val #()))
  {{ RET #v; True }}

end spec

end EtcdGrove
end Perennial
