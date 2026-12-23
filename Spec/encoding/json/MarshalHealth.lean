/-
`json.Marshal` of an etcdhttp `Health` passed by value (`NewHealthHandler`'s `json.Marshal(h)`; #102 item 9,
2026-12-22): no error; the fresh bytes `etcdhttp.healthJson h` (`Proof/.../etcdhttp/Json.lean`), those of the
encoding/json model's codec (`models/encoding/json`, jsongen), as `json.Marshal(&Versions)` (`MarshalVersionsPtr`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Base
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Json

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev encoding.json.MarshalHealth.spec : Prop :=
  ∀ (h : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Health),
  {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.json }}
    (App (Val (@! _root_.Perennial.encoding.json.Marshal))
      (Val #(interface.mkOk go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Health.ty #h)))
  {{ (sl : GoSlice), RET (PairV #sl #GoInterface.nil); sl ↦* etcdhttp.healthJson h }}

end spec

end EtcdGrove
end Perennial
