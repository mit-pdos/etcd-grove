/-
`(Health).JSONModelMarshal(v)` at `v` a `Health` (the encoding/json model's per-type route; jsongen's same-package
method, `json_model_gen.go`): fresh bytes `healthJson v`, no error.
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
abbrev etcdhttp.Health.JSONModelMarshal.spec : Prop :=
  ∀ (jr v : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Health),
  {{ (True : IProp GF) }}
    (App (Val (jr @!! go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Health.ty @!! go!"JSONModelMarshal"))
      (Val #(interface.mkOk go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Health.ty #v)))
  {{ (s : GoSlice), RET (PairV #s #GoInterface.nil);
      s ↦* etcdhttp.healthJson v ∗ ownSliceCap w8 s (DFrac.own 1) }}

end spec

end EtcdGrove
end Perennial
