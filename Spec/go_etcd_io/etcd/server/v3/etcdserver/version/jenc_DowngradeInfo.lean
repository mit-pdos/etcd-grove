/-
`jenc_DowngradeInfo(b, v, d)` (jsongen's encoder of a `version.DowngradeInfo`, `json_model_gen.go`; cluster-writers,
2026-12-08), at a depth below the codec's limit: `b` with `downgradeJson v` after it, no error.
-/
module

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
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.version.Assumptions]

open go_etcd_io.etcd.server.v3.etcdserver in
/-- See the file header. -/
abbrev version.jenc_DowngradeInfo.spec : Prop :=
  ∀ (b : GoSlice) (bs : List w8) (v : version.DowngradeInfo) (d : w64),
  uint.Z d < 10000 →
  {{ (b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) : IProp GF) }}
    (App (App (App (Val (@! version.jenc_DowngradeInfo)) (Val #b)) (Val #v)) (Val #d))
  {{ (b' : GoSlice), RET (PairV #b' #GoInterface.nil);
      b' ↦* (bs ++ version.downgradeJson v) ∗ ownSliceCap w8 b' (DFrac.own 1) }}

end spec

end EtcdGrove
end Perennial
