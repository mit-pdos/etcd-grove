/-
`etcdserverpb.TxnResponse.GetSucceeded()` (`api/etcdserverpb/rpc.pb.go`), which `v3rpc.logUnaryRequestStats` reads.
-/
module

public import Proof.go_etcd_io.etcd.cache.v3.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `p.GetSucceeded()` of a non-nil `*TxnResponse`: its outcome. -/
abbrev TxnResponse.GetSucceeded.spec : Prop :=
  ∀ (p : Loc) (v : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗ ⌜p ≠ null⌝ ∗
      structFieldRef etcdserverpb.TxnResponse go!"Succeeded" p ↦□ v }}
    (App (Val (p @!! go.GoType.PointerType etcdserverpb.TxnResponse.ty @!! go!"GetSucceeded")) (Val #()))
  {{ RET #v; True }}

end spec

end EtcdGrove
end Perennial
