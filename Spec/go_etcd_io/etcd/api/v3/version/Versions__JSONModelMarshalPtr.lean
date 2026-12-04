/-
`(*Versions).JSONModelMarshalPtr(v)` at `v` a non-nil `*Versions` (the encoding/json model's per-type
route; jsongen's same-package method, `json_model_gen.go`; #85, 2026-12-04): fresh bytes
`versionsJson` of the pointee, no error.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.version.Json
public import GeneratedProof.go_etcd_io.etcd.api.v3.version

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
variable [package_sem : go_etcd_io.etcd.api.v3.version.Assumptions]

open go_etcd_io.etcd.api.v3 in
/-- See the file header. -/
abbrev version.Versions.JSONModelMarshalPtr.spec : Prop :=
  ∀ (jr l : Loc) (q : DFrac) (v : version.Versions),
  {{ (l ↦{q} v : IProp GF) }}
    (App (Val (jr @!! go.GoType.PointerType version.Versions.ty @!! go!"JSONModelMarshalPtr"))
      (Val #(interface.mkOk (go.GoType.PointerType version.Versions.ty) #l)))
  {{ (s : GoSlice), RET (PairV #s #GoInterface.nil);
      s ↦* version.versionsJson v ∗ ownSliceCap w8 s (DFrac.own 1) ∗ l ↦{q} v }}

end spec

end EtcdGrove
end Perennial
