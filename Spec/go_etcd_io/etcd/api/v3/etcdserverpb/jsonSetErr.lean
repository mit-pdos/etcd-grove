/-
`jsonSetErr(e)` (jsongen's error recorder, etcdserverpb's `json_model_gen.go`): `*e` set to an error if it
was nil, else kept; either way `etcdserverpb.errOwn e true` (an error recorded). #85 hashkv2, 2026-12-04
(as membership's).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.JsonDecHashKV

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
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

open go_etcd_io.etcd.api.v3 in
/-- See the file header. -/
abbrev etcdserverpb.jsonSetErr.spec : Prop :=
  ∀ (e : Loc) (set : Bool),
  {{ (etcdserverpb.errOwn e set : IProp GF) }}
    (App (Val (@! etcdserverpb.jsonSetErr)) (Val #e))
  {{ RET #(); etcdserverpb.errOwn e true }}

end spec

end EtcdGrove
end Perennial
