/-
`(*Update).JSONModelMarshalPtr(v)` at `v` a non-nil `*Update` with a nil `Metadata` (the encoding/json
model's per-type route; jsongen's same-package method, `json_model_gen.go`; #102 item 7): fresh bytes
`updateJson` of the pointee, no error.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.naming.endpoints.internal.Json
public import GeneratedProof.go_etcd_io.etcd.client.v3.naming.endpoints.internal

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.naming.endpoints.internal.Assumptions]

open go_etcd_io.etcd.client.v3.naming.endpoints in
/-- See the file header. -/
abbrev internal.Update.JSONModelMarshalPtr.spec : Prop :=
  ∀ (jr l : Loc) (q : DFrac) (v : internal.Update), v.Metadata' = GoInterface.nil →
  {{ (l ↦{q} v : IProp GF) }}
    (App (Val (jr @!! go.GoType.PointerType internal.Update.ty @!! go!"JSONModelMarshalPtr"))
      (Val #(interface.mkOk (go.GoType.PointerType internal.Update.ty) #l)))
  {{ (s : GoSlice), RET (PairV #s #GoInterface.nil);
      s ↦* internal.updateJson v.Op' v.Addr' ∗ ownSliceCap w8 s (DFrac.own 1) ∗ l ↦{q} v }}

end spec

end EtcdGrove
end Perennial
