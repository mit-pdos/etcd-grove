/-
Proof of `Spec/go_etcd_io/etcd/client/v3/naming/endpoints/internal/jencAny.lean` (jsongen's generated code): the
nil test comes first.
-/
module

public import Spec.go_etcd_io.etcd.client.v3.naming.endpoints.internal.jencAny
public import Net.Spec.models_lab.jsoncodec.AppendRaw

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode models_lab.jsoncodec

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.naming.endpoints.internal.Assumptions]

set_option goose.wp.extras true

open go_etcd_io.etcd.client.v3.naming.endpoints in
theorem internal.jencAny.wp_proof
    (wp_AppendRaw : models_lab.jsoncodec.AppendRaw.spec (GF := GF) (hG := hG)) :
    internal.jencAny.spec (GF := GF) (hG := hG) := by
  intro b bs d
  wp_start as ⟨Hb, Hcap⟩
  wp_auto
  wp_apply wp_AppendRaw $$ [$Hb $Hcap] as %b' ⟨Hb, Hcap⟩
  try wp_auto
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial
