/-
`jenc_continueToken(b, v, d)` (jsongen's encoder of a `storage.continueToken`, `json_model_gen.go`; 2026-12-23), at a depth below the codec's limit: `b` with `tokenJson v` after it, no error.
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
abbrev storage.jenc_continueToken.spec : Prop :=
  ∀ (b : GoSlice) (bs : List w8) (v : storage.continueToken) (d : w64),
  uint.Z d < 10000 →
  {{ (b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) : IProp GF) }}
    (App (App (App (Val (@! storage.jenc_continueToken)) (Val #b)) (Val #v)) (Val #d))
  {{ (b' : GoSlice), RET (PairV #b' #GoInterface.nil);
      b' ↦* (bs ++ storage.tokenJson v) ∗ ownSliceCap w8 b' (DFrac.own 1) }}

end spec

end EtcdGrove
end Perennial
