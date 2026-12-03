/-
The proof of `Spec/google_golang_org/protobuf/proto/CloneSnapshot.lean`, over the protobuf model's code
(#37 stage S3d; until 2026-12-03 the trust boundary, an axiom): `Clone` dispatches through `modelOf`
(`proto.modelOfTyped`) to `PbModelClone`, which merges the snapshot into a fresh `Snapshot{}` (its
metadata into a fresh `SnapshotMetadata{}`, its conf state into a fresh `ConfState{}`), frozen into each
level's hidden-field invariant (`snapDecSt_freeze`): a snapshot at its content `sc` is cloned at the same
content, owned (`core`, below). Each of today's forms is the content form at some `sc` with the form's
pointers set, and back (`CloneSnapshotLemmas.lean`), so the clone has the source's form. A nil snapshot
is returned as is.
-/
module

public import Spec.google_golang_org.protobuf.proto.CloneSnapshot
public import Spec.google_golang_org.protobuf.proto.modelOfTyped
public import Spec.go_etcd_io.raft.v3.raftpb.Snapshot__PbModelClone
public import Proof.google_golang_org.protobuf.proto.CloneSnapshotLemmas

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

theorem proto.CloneSnapshot.wp_proof
    (wp_modelOf : proto.modelOfTyped.spec (GF := GF) (hG := hG))
    (wp_Clone : raftpb.Snapshot.PbModelClone.spec (GF := GF) (hG := hG)) :
    proto.CloneSnapshot.spec (GF := GF) (hG := hG) := by
  have hT : go.typeSetContains (go.GoType.PointerType raftpb.Snapshot.ty)
      google_golang_org.protobuf.proto.pbModelMessage.ty = true := by go_type_set
  have hM : go.typeSetContains (go.GoType.PointerType raftpb.Snapshot.ty)
      google_golang_org.protobuf.proto.Message.ty = true := by go_type_set
  have core : ∀ (p : Loc) (dq : DFrac) (sc : SnapC),
      {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗ ownSnapCC p dq sc }}
        (App (Val (@! google_golang_org.protobuf.proto.Clone))
          (Val #(interface.mkOk (go.GoType.PointerType raftpb.Snapshot.ty) #p)))
      {{ (p' : Loc), RET #(interface.mkOk (go.GoType.PointerType raftpb.Snapshot.ty) #p');
          ownSnapCC p dq sc ∗ ownSnapCC p' (DFrac.own 1) sc }} := by
    intro p dq sc
    wp_start as Hc
    ihave %Hpn := ownSnapCC_ne_null p dq sc $$ Hc
    ihave %Hu := ownSnapCC_ufOk p dq sc $$ Hc
    wp_auto
    wp_apply (wp_modelOf _ _ hT)
    wp_apply (wp_Clone p dq sc) $$ [Hc] as %i Hi
    · iright; iexact Hc
    simp only [Hpn, ↓reduceIte]
    icases Hi with ⟨%l', %hi, Hdec, Hc⟩
    subst hi
    imod snapDecSt_freeze l' sc Hu ⊤ $$ Hdec with Hown
    wp_auto
    simp only [hM, ↓reduceIte]
    wp_auto
    iapply HΦ
    iframe
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p dq s
    iintro %Φ ⟨#Hpkg, H⟩ HΦ
    ihave ⟨%sc, Hc, %hc⟩ := ownSnapM_cc p dq s $$ H
    iapply (core p dq sc) $$ [Hc]
    · iframe; iexact Hpkg
    inext
    iintro %p' ⟨Hc, Hc'⟩
    iapply HΦ
    rw [← hc.1]
    isplitl [Hc]
    · iapply cc_ownSnapM p dq sc hc.2 $$ Hc
    · iapply cc_ownSnapM p' (DFrac.own 1) sc hc.2 $$ Hc'
  · wp_start
    wp_auto
    wp_apply (wp_modelOf _ _ hT)
    wp_apply (wp_Clone null (DFrac.own 1) ⟨none, none, []⟩) as %i Hi
    · ileft; ipureintro; rfl
    icases Hi with %hi
    subst hi
    wp_auto
    simp only [hM, ↓reduceIte]
    wp_auto
    iapply HΦ
    itrivial
  · intro p dq s
    iintro %Φ ⟨#Hpkg, H⟩ HΦ
    ihave ⟨%sc, Hc, %hc⟩ := ownSnapW_cc p dq s $$ H
    iapply (core p dq sc) $$ [Hc]
    · iframe; iexact Hpkg
    inext
    iintro %p' ⟨Hc, Hc'⟩
    iapply HΦ
    rw [← hc.1]
    isplitl [Hc]
    · iapply cc_ownSnapW p dq sc hc.2.1 hc.2.2 $$ Hc
    · iapply cc_ownSnapW p' (DFrac.own 1) sc hc.2.1 hc.2.2 $$ Hc'
  · intro p dq s
    iintro %Φ ⟨#Hpkg, H⟩ HΦ
    ihave ⟨%sc, Hc, %hc⟩ := ownSnapS_cc p dq s $$ H
    iapply (core p dq sc) $$ [Hc]
    · iframe; iexact Hpkg
    inext
    iintro %p' ⟨Hc, Hc'⟩
    iapply HΦ
    rw [← hc.1]
    isplitl [Hc]
    · iapply cc_ownSnapS p dq sc hc.2.1 hc.2.2 $$ Hc
    · iapply cc_ownSnapS p' (DFrac.own 1) sc hc.2.1 hc.2.2 $$ Hc'
  · intro p dq s
    iintro %Φ ⟨#Hpkg, H⟩ HΦ
    ihave ⟨%sc, Hc, %hc⟩ := ownSnapV_cc p dq s $$ H
    iapply (core p dq sc) $$ [Hc]
    · iframe; iexact Hpkg
    inext
    iintro %p' ⟨Hc, Hc'⟩
    iapply HΦ
    rw [← hc.1]
    isplitl [Hc]
    · iapply cc_ownSnapV p dq sc hc.2.1 hc.2.2 $$ Hc
    · iapply cc_ownSnapV p' (DFrac.own 1) sc hc.2.1 hc.2.2 $$ Hc'

end proof

end EtcdGrove
end Perennial
