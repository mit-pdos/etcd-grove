/-
`jsonSetErr(e)` (jsongen's, version's `json_model_gen.go`): records an error in the decoder's slot `*e`, keeping
the first (`etcdserverpb.errOwn e true` after). #102 item 11, 2026-12-22.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.version.JsonDec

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
abbrev version.jsonSetErr.spec : Prop :=
  ∀ (e : Loc) (set : Bool),
  {{ (etcdserverpb.errOwn e set : IProp GF) }}
    (App (Val (@! version.jsonSetErr)) (Val #e))
  {{ RET #(); etcdserverpb.errOwn e true }}

end spec

end EtcdGrove
end Perennial
