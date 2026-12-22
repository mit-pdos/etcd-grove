/-
The proof of `Spec/google_golang_org/protobuf/proto/SizePbOwned.lean` (#37 S4.0, 2026-12-03): `Size(m)` is
`MarshalOptions{}.Size(m)`, the message's `PbModelSize(false)` (`models/protobuf-go/proto/size.go`), whose
contract on an owned message is `PbOwnedOk`'s (`PbOwned.lean`); the dispatch `modelOf` from `PbCodecOk`.
No axiom.
-/
module

public import Spec.google_golang_org.protobuf.proto.SizePbOwned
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

theorem proto.SizePbOwned.wp_proof : proto.SizePbOwned.spec (GF := GF) (hG := hG) := by
  intro I hok O hown l c hs
  have hty := hok.1
  obtain ⟨-, -, -, -, -, wp_Size, -⟩ := hown
  wp_start as Hown
  ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
  · iPkgInit
  wp_auto
  wp_method_call
  wp_call
  wp_auto
  wp_apply (modelOf.wp_proofPb I hty l)
  wp_apply (wp_Size l c (by omega)) $$ [$Hat $Hown] as %n ⟨%Hn, Hown⟩
  iapply HΦ
  iframe Hown
  ipureintro
  exact Hn

end proof

end EtcdGrove
end Perennial
