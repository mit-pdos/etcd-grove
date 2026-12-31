/-
`etcdserverpb.DeleteRangeResponse.GetDeleted()` (`api/etcdserverpb/rpc.pb.go`), which `v3rpc.logUnaryRequestStats` reads.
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

/-- `p.GetDeleted()` of a non-nil `*DeleteRangeResponse`: its number of deleted keys. -/
abbrev DeleteRangeResponse.GetDeleted.spec : Prop :=
  ∀ (p : Loc) (v : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗ ⌜p ≠ null⌝ ∗
      structFieldRef etcdserverpb.DeleteRangeResponse go!"Deleted" p ↦□ v }}
    (App (Val (p @!! go.GoType.PointerType etcdserverpb.DeleteRangeResponse.ty @!! go!"GetDeleted")) (Val #()))
  {{ RET #v; True }}

end spec

end EtcdGrove
end Perennial
