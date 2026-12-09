/-
`json.Marshal` of a `*version.DowngradeInfo` (boxed in `any`): `schema.MustSaveDowngradeToBackend`'s
`json.Marshal(downgrade)` (`server/storage/schema/membership.go:158`; cluster-writers, 2026-12-08). No error; the
fresh bytes `version.downgradeJson v` of the pointee (the encoding/json model's dispatch to the
generated `JSONModelMarshalPtr`), the record read at any fraction and given back. Proved in
`Proof/encoding/json/MarshalDowngradeInfoPtr.lean`. Lean-first.
-/
module

public import Proof.encoding.json.Base
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.version.Json
public import GeneratedProof.go_etcd_io.etcd.server.v3.etcdserver.version

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev encoding.json.MarshalDowngradeInfoPtr.spec : Prop :=
  ∀ (l : Loc) (q : DFrac) (v : go_etcd_io.etcd.server.v3.etcdserver.version.DowngradeInfo),
  {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.json ∗ l ↦{q} v }}
    (App (Val (@! _root_.Perennial.encoding.json.Marshal))
      (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.version.DowngradeInfo.ty) #l)))
  {{ (sl : GoSlice), RET (PairV #sl #GoInterface.nil);
      l ↦{q} v ∗ sl ↦* version.downgradeJson v }}

end spec

end EtcdGrove
end Perennial
