/-
`jencAny(b, v, d)` (jsongen's encoder of an `any` by its dynamic type, client/v3/naming/endpoints/internal's
`json_model_gen.go`) at a nil `v`: `b` with `null` after it, no error. (A non-nil `Metadata` is not
specified: no caller has one, #102 item 7.)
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
abbrev internal.jencAny.spec : Prop :=
  ∀ (b : GoSlice) (bs : List w8) (d : w64),
  {{ (b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) : IProp GF) }}
    (App (App (App (Val (@! internal.jencAny)) (Val #b)) (Val #GoInterface.nil)) (Val #d))
  {{ (b' : GoSlice), RET (PairV #b' #GoInterface.nil);
      b' ↦* (bs ++ go!"null") ∗ ownSliceCap w8 b' (DFrac.own 1) }}

end spec

end EtcdGrove
end Perennial
