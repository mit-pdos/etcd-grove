/-
`(*Member).JSONModelScan(b, eof)` (jsongen's same-package scanner method, membership's
`json_model_gen.go`; the encoding/json model's element dispatch calls it through `modelElem`):
`jsoncodec.Scan(b, eof)`, which computes `JsonScan.scanF`.
-/
module

public import Net.Proof.models_lab.jsoncodec.Scan.Def
public import GeneratedProof.go_etcd_io.etcd.server.v3.etcdserver.api.membership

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
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.membership.Assumptions]

open go_etcd_io.etcd.server.v3.etcdserver.api in
/-- See the file header. -/
abbrev membership.Member.JSONModelScan.spec : Prop :=
  ∀ (jr : Loc) (b : GoSlice) (dq : DFrac) (bs : List w8) (eof : Bool),
  {{ (b ↦*{dq} bs : IProp GF) }}
    (App (App (Val (jr @!! go.GoType.PointerType membership.Member.ty @!! go!"JSONModelScan"))
      (Val #b)) (Val #eof))
  {{ RET (PairV #(JsonScan.scanF bs eof).1 #(JsonScan.scanF bs eof).2); b ↦*{dq} bs }}

end spec

end EtcdGrove
end Perennial
