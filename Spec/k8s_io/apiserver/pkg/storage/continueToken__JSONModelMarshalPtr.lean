/-
`(*continueToken).JSONModelMarshalPtr(v)` at `v` a non-nil `*continueToken` (the encoding/json model's per-type
route; jsongen's same-package method, `json_model_gen.go`; 2026-12-23): fresh bytes
`tokenJson` of the pointee, no error.
-/
module

public import Proof.k8s_io.apiserver.pkg.storage.TokenJson
public import GeneratedProof.k8s_io.apiserver.pkg.storage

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
variable [package_sem : k8s_io.apiserver.pkg.storage.Assumptions]

open k8s_io.apiserver.pkg in
/-- See the file header. -/
abbrev storage.continueToken.JSONModelMarshalPtr.spec : Prop :=
  ∀ (jr l : Loc) (q : DFrac) (v : storage.continueToken),
  {{ (l ↦{q} v : IProp GF) }}
    (App (Val (jr @!! go.GoType.PointerType storage.continueToken.ty @!! go!"JSONModelMarshalPtr"))
      (Val #(interface.mkOk (go.GoType.PointerType storage.continueToken.ty) #l)))
  {{ (s : GoSlice), RET (PairV #s #GoInterface.nil);
      s ↦* storage.tokenJson v ∗ ownSliceCap w8 s (DFrac.own 1) ∗ l ↦{q} v }}

end spec

end EtcdGrove
end Perennial
