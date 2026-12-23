/-
`jenc_Health(b, v, d)` (jsongen's encoder of a `Health`, `json_model_gen.go`), at a depth below the codec's limit:
`b` with `healthJson v` after it, no error.
Lean-first (#102 item 9, 2026-12-22).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Base
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Json

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]

/-- See the file header. -/
abbrev etcdhttp.jenc_Health.spec : Prop :=
  ∀ (b : GoSlice) (bs : List w8) (v : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Health) (d : w64),
  uint.Z d < 10000 →
  {{ (b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) : IProp GF) }}
    (App (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.jenc_Health)) (Val #b)) (Val #v)) (Val #d))
  {{ (b' : GoSlice), RET (PairV #b' #GoInterface.nil);
      b' ↦* (bs ++ etcdhttp.healthJson v) ∗ ownSliceCap w8 b' (DFrac.own 1) }}

end spec

end EtcdGrove
end Perennial
