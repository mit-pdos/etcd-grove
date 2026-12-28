/-
`NewLoggablePutRequest(request)` (`raft_internal_stringer.go`): a put with its value replaced by its size, as a
`proto.Message`.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbText.Redact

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

/-- See the file header. -/
abbrev NewLoggablePutRequest.spec : Prop :=
  ∀ (r : Loc) (k : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗ PutRequest.redactRoK r k }}
    (App (Val (@! etcdserverpb.NewLoggablePutRequest)) (Val #r))
  {{ (l : Loc), RET #(interface.mkOk (go.GoType.PointerType etcdserverpb.loggablePutRequest.ty) #l);
      loggablePutRequest.textRoK l k }}

end spec

end EtcdGrove
end Perennial
