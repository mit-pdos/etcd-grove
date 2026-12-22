/-
The proof of `Spec/google_golang_org/protobuf/proto/UnmarshalPbReuse.lean` (#37 S4.0, 2026-12-03):
`Unmarshal(b, m)` is `UnmarshalOptions{RecursionLimit: DefaultRecursionLimit}.modelUnmarshal(b, m)`, the
default options, so `modelOf(m).PbModelUnmarshal(b)` (`models/protobuf-go/proto/model.go`), whose contract
on an owned message in any state is `PbOwnedOk`'s. As `proto.UnmarshalPb`'s. No axiom.
-/
module

public import Spec.google_golang_org.protobuf.proto.UnmarshalPbReuse
public import Proof.google_golang_org.protobuf.proto.PbOwnedWp

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [google_golang_org.protobuf.proto.Assumptions]

set_option goose.wp.extras true

theorem proto.UnmarshalPbReuse.wp_proof : proto.UnmarshalPbReuse.spec (GF := GF) (hG := hG) := by
  intro I hok O hown b bs dq l
  have hty := hok.1
  have wp_Unmarshal := hown.2.2.2.2.2.2.2.2.2.2.1
  wp_start as ⟨Hb, Hl⟩
  wp_auto
  wp_method_call
  wp_call
  wp_auto
  wp_apply (modelOf.wp_proofPb I hty l)
  wp_apply (wp_Unmarshal b bs dq l) $$ [$Hl $Hb] as %err Hr
  iapply HΦ
  iexact Hr

end proof

end EtcdGrove
end Perennial
