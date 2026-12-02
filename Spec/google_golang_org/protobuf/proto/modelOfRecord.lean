/-
`proto.modelOf(m)` (the protobuf model's dispatch, `models/protobuf-go/proto/model.go`) at a
`*walpb.Record`: the type assertion to the methods' interface (`pbModelMessage`) succeeds (the
generated `PbModel*` methods are in `*Record`'s method set, `walpb.Assumptions`), so it returns `m`
itself, as that interface's value. #37 stage S3c2; Lean-first.
-/
module

public import Proof.google_golang_org.protobuf.proto.InvProto
public import Code.go_etcd_io.etcd.server.v3.storage.wal.walpb

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]

/-- See the file header. -/
abbrev proto.modelOfRecord.spec : Prop :=
  ∀ (l : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto }}
    (App (Val (@! google_golang_org.protobuf.proto.modelOf))
      (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty) #l)))
  {{ RET #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty) #l);
      True }}

end spec

end EtcdGrove
end Perennial
