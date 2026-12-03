/-
The proof of `Spec/google_golang_org/protobuf/proto/SizeMessage.lean`, over the protobuf model's code
(#37 stage S3d; until 2026-12-03 the trust boundary, an axiom, D21 M2): `Size(m)` is
`MarshalOptions{}.Size(m)`, which dispatches through `modelOf` (`proto.modelOfTyped`) to the message's
`PbModelSize(false)` (`models/protobuf-go/proto/size.go`): a message without responses at its content
(`msgPtsCC`, which is then `msgOwnCC`: `msgOwnCC_nil`) is sized at `msgSize` below `2^63`
(`Message.PbModelSize`). Today's form is the content form at some content with its model, and back
(`msgPtsC_iff_CC`), the model's responses those of the content.
-/
module

public import Spec.google_golang_org.protobuf.proto.SizeMessage
public import Spec.google_golang_org.protobuf.proto.modelOfTyped
public import Spec.go_etcd_io.raft.v3.raftpb.Message__PbModelSize

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

set_option goose.wp.extras true

theorem proto.SizeMessage.wp_proof
    (wp_modelOf : proto.modelOfTyped.spec (GF := GF) (hG := hG))
    (wp_Size : raftpb.Message.PbModelSize.spec (GF := GF) (hG := hG)) :
    proto.SizeMessage.spec (GF := GF) (hG := hG) := by
  have hT : go.typeSetContains (go.GoType.PointerType raftpb.Message.ty)
      google_golang_org.protobuf.proto.pbModelMessage.ty = true := by go_type_set
  have core : ∀ (l : Loc) (dq dqe : DFrac) (cap : Bool) (c : MsgC), c.resps = [] →
      {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗ msgPtsCC l dq dqe cap c }}
        (App (Val (@! google_golang_org.protobuf.proto.Size))
          (Val #(interface.mkOk (go.GoType.PointerType raftpb.Message.ty) #l)))
      {{ (n : w64), RET #n; msgPtsCC l dq dqe cap c ∗ ⌜msgSize c < 2 ^ 63 → sint.Z n = msgSize c⌝ }} := by
    intro l dq dqe cap c hr
    wp_start as Hc
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave Hc := (msgOwnCC_nil l dq dqe cap c hr).2 $$ Hc
    wp_auto
    wp_method_call
    wp_call
    wp_auto
    wp_apply (wp_modelOf _ _ hT)
    wp_apply (wp_Size l dq dqe cap c false false (fun h => by cases h)) $$ [$Hat $Hc] as %n ⟨Hc, %Hn, -⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    ihave Hc := (msgOwnCC_nil l dq dqe cap c hr).1 $$ Hc
    try wp_auto
    iapply HΦ
    iframe
    ipureintro
    exact Hn
  refine ⟨?_, core⟩
  intro l dq dqe cap ms hr
  iintro %Φ ⟨#Hpkg, H⟩ HΦ
  ihave ⟨%c, Hc, %hc⟩ := (msgPtsC_iff_CC l dq dqe cap ms).1 $$ H
  have hcr : c.resps = [] := by
    have h1 := congrArg MsgSt.resps hc.1
    simp only [MsgC.model, hr, List.map_eq_nil_iff] at h1
    exact h1
  iapply (core l dq dqe cap c hcr) $$ [Hc]
  · iframe; iexact Hpkg
  inext
  iintro %n ⟨Hc, -⟩
  iapply HΦ
  iapply (msgPtsC_iff_CC l dq dqe cap ms).2
  iexists c
  iframe
  ipureintro; exact hc

end proof

end EtcdGrove
end Perennial
