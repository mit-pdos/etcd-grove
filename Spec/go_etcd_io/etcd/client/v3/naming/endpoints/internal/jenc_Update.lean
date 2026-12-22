/-
`jenc_Update(b, v, d)` (jsongen's encoder of an `internal.Update`, `json_model_gen.go`; #102 item 7) at a nil
`Metadata` and a depth below the codec's limit: `b` with `updateJson` after it, no error.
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
abbrev internal.jenc_Update.spec : Prop :=
  ∀ (b : GoSlice) (bs : List w8) (v : internal.Update) (d : w64),
  v.Metadata' = GoInterface.nil → uint.Z d < 10000 →
  {{ (b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) : IProp GF) }}
    (App (App (App (Val (@! internal.jenc_Update)) (Val #b)) (Val #v)) (Val #d))
  {{ (b' : GoSlice), RET (PairV #b' #GoInterface.nil);
      b' ↦* (bs ++ internal.updateJson v.Op' v.Addr') ∗ ownSliceCap w8 b' (DFrac.own 1) }}

end spec

end EtcdGrove
end Perennial
