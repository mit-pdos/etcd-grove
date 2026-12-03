/-
The proof of `Spec/google_golang_org/protobuf/proto/CloneConfState.lean`, over the protobuf model's code
(#37 stage S3d; until 2026-12-03 the trust boundary, an axiom): `Clone` dispatches through `modelOf`
(`proto.modelOfTyped`: `*raftpb.ConfState` has the model's methods) to `PbModelClone`. A nil conf state
is returned as is; otherwise the source's content (`csPts_csPtsCC`: no unknown fields) is merged into a
fresh `ConfState{}`, which is frozen into its hidden-field invariant (`csDecSt_freeze`) and read back as
today's form (`csPtsCC_csPts`). The source is only read.
-/
module

public import Spec.google_golang_org.protobuf.proto.CloneConfState
public import Spec.google_golang_org.protobuf.proto.modelOfTyped
public import Spec.go_etcd_io.raft.v3.raftpb.ConfState__PbModelClone
public import Proof.go_etcd_io.raft.v3.PbMsgDec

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

theorem proto.CloneConfState.wp_proof
    (wp_modelOf : proto.modelOfTyped.spec (GF := GF) (hG := hG))
    (wp_Clone : raftpb.ConfState.PbModelClone.spec (GF := GF) (hG := hG)) :
    proto.CloneConfState.spec (GF := GF) (hG := hG) := by
  have hT : go.typeSetContains (go.GoType.PointerType raftpb.ConfState.ty)
      google_golang_org.protobuf.proto.pbModelMessage.ty = true := by go_type_set
  have hM : go.typeSetContains (go.GoType.PointerType raftpb.ConfState.ty)
      google_golang_org.protobuf.proto.Message.ty = true := by go_type_set
  constructor
  · intro p dq c
    wp_start as Hc
    ihave ⟨%cc, Hcc, %hcc⟩ := csPts_csPtsCC p dq c false $$ Hc
    ihave %Hpn := csPtsCC_ne_null p dq cc false $$ Hcc
    wp_auto
    wp_apply (wp_modelOf _ _ hT)
    wp_apply (wp_Clone p dq cc false) $$ [Hcc] as %i Hi
    · iright; iexact Hcc
    simp only [Hpn, ↓reduceIte]
    icases Hi with ⟨%l', %hi, Hdec, Hcc⟩
    subst hi
    imod csDecSt_freeze l' cc (by rw [hcc.2]; exact ufWire_nil _) ⊤ $$ Hdec with Hown
    wp_auto
    simp only [hM, ↓reduceIte]
    wp_auto
    iapply HΦ
    rw [← hcc.1]
    isplitl [Hcc]
    · iapply csPtsCC_csPts p dq cc false hcc.2 $$ Hcc
    · iapply csPtsCC_csPts l' (DFrac.own 1) cc false hcc.2 $$ Hown
  · wp_start
    wp_auto
    wp_apply (wp_modelOf _ _ hT)
    wp_apply (wp_Clone null (DFrac.own 1) ⟨[], [], [], [], none, []⟩ false) as %i Hi
    · ileft; ipureintro; rfl
    icases Hi with %hi
    subst hi
    wp_auto
    simp only [hM, ↓reduceIte]
    wp_auto
    iapply HΦ
    itrivial

end proof

end EtcdGrove
end Perennial
