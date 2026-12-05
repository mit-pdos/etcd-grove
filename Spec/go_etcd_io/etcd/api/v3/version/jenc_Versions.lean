/-
`jenc_Versions(b, v, d)` (jsongen's encoder of a `version.Versions`, `json_model_gen.go`; #85,
2026-12-04), at a depth below the codec's limit: `b` with `versionsJson v` after it, no error.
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
abbrev version.jenc_Versions.spec : Prop :=
  ∀ (b : GoSlice) (bs : List w8) (v : version.Versions) (d : w64),
  uint.Z d < 10000 →
  {{ (b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) : IProp GF) }}
    (App (App (App (Val (@! version.jenc_Versions)) (Val #b)) (Val #v)) (Val #d))
  {{ (b' : GoSlice), RET (PairV #b' #GoInterface.nil);
      b' ↦* (bs ++ version.versionsJson v) ∗ ownSliceCap w8 b' (DFrac.own 1) }}

end spec

end EtcdGrove
end Perennial
