/-
**`proto.Marshal` of a `*raftpb.ConfChangeV2` at its content** (#37 S5, 2026-12-03, helper pb37-h-cc2), over
the protobuf model's code, as `ConfChange`'s (`MarshalConfChangeLemma.lean`): `Marshal` dispatches through
`modelOf` (`proto.modelOfTyped`) to the model's `modelMarshal`, which sizes the message (`PbModelSize`,
uncached: below `2^63`, it leaves each change's size cache fresh, `cc2PtsCF … true`), preallocates (`growcap`,
`make`, `copy`) when the size is positive, appends its encoding (`PbModelAppend`, cached: each change's length
prefix is its cached size, exact under the witness, so the append succeeds) and checks it initialized
(`PbModelIsInit`, `true`); an empty encoding is `modelEmptyBytes`' `emptyBuf[:]` (`PbModelIsNil`, `false`), an
empty slice either way. The result holds `cc2EncC c`. A lemma over the callees' specs, not a function's proof.
Lean-first.
-/
module

public import Spec.google_golang_org.protobuf.proto.modelOfTyped
public import Spec.google_golang_org.protobuf.proto.growcap
public import Spec.go_etcd_io.raft.v3.raftpb.ConfChangeV2__PbModelSize
public import Spec.go_etcd_io.raft.v3.raftpb.ConfChangeV2__PbModelAppend
public import Spec.go_etcd_io.raft.v3.raftpb.ConfChangeV2__PbModelIsInit
public import Spec.go_etcd_io.raft.v3.raftpb.ConfChangeV2__PbModelIsNil
public import Proof.go_etcd_io.raft.v3.ApiVocab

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

theorem proto.wp_MarshalCC2
    (wp_modelOf : proto.modelOfTyped.spec (GF := GF) (hG := hG))
    (wp_growcap : proto.growcap.spec (GF := GF) (hG := hG))
    (wp_Size : raftpb.ConfChangeV2.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : raftpb.ConfChangeV2.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : raftpb.ConfChangeV2.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : raftpb.ConfChangeV2.PbModelIsNil.spec (GF := GF) (hG := hG))
    (p : Loc) (dq : DFrac) (c : CC2C) (hs : cc2Size c < 2 ^ 63) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗ cc2PtsC p dq c }}
      (App (Val (@! google_golang_org.protobuf.proto.Marshal))
        (Val #(interface.mkOk (go.GoType.PointerType raftpb.ConfChangeV2.ty) #p)))
    {{ (d : GoSlice), RET (PairV #d #interface.nil); cc2PtsC p dq c ∗ d ↦* cc2EncC c }} := by
  have hT : go.typeSetContains (go.GoType.PointerType raftpb.ConfChangeV2.ty)
      google_golang_org.protobuf.proto.pbModelMessage.ty = true := by go_type_set
  have hd : decide (false = false ∧ cc2Size c < 2 ^ 63) = true := decide_eq_true ⟨rfl, hs⟩
  wp_start as Hm
  ihave %Hpn := cc2PtsC_ne_null p dq c $$ Hm
  ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
  · iPkgInit
  wp_auto
  wp_apply (wp_modelOf _ _ hT)
  wp_method_call; wp_call
  wp_auto
  wp_apply (wp_Size p dq c false) $$ [$Hat $Hm] as %n ⟨Hm, %Hn⟩
  ihave Hb : (slice.nil ↦* ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  ihave Hcap : ownSliceCap w8 slice.nil (DFrac.own 1) $$ []
  · iapply ownSliceCap_nil
  have h00 : (0 : w64) + n = n := by simp
  by_cases hg : sint.Z (0 : w64) < sint.Z ((0 : w64) + n)
  all_goals first
    | (rw [decide_eq_true hg]
       wp_auto
       wp_apply (wp_growcap 0 (0 + n) (by decide) hg) as %nc %Hnc
       wp_apply (wp_slice_make3 (V := w8) (0 : w64) nc ⟨by decide, by omega⟩) as %nb ⟨Hnb, Hnbcap, %Hnbc⟩
       wp_apply wp_slice_copy nb _ slice.nil ([] : List w8) (DFrac.own 1) $$ [$Hnb $Hb] as %k ⟨-, Hnb, -⟩
       try wp_auto
       simp only [List.replicate_zero, List.length_nil, List.take_zero, List.drop_zero, List.nil_append]
       wp_apply (wp_Append p dq c nb [] true _ hs) $$ [$Hat $Hm $Hnb $Hnbcap] as %b' %err ⟨Hm, Hres⟩)
    | (rw [decide_eq_false hg]
       wp_auto
       wp_apply (wp_Append p dq c slice.nil [] true _ hs) $$ [$Hat $Hm $Hb $Hcap] as %b' %err ⟨Hm, Hres⟩)
  all_goals
    icases Hres with (⟨%He, Hb', Hcap', -⟩ | %Hbad)
    rotate_left
    · exfalso; simp [hs] at Hbad
    subst He
    ihave Hm := cc2PtsCF_cc2PtsC p dq c _ $$ Hm
    wp_auto
    wp_apply (wp_IsInit p)
    simp only [List.nil_append]
    ihave %Hbl := ownSlice_len _ _ _ $$ Hb'
    by_cases he : cc2EncC c = []
    · have h0 : b'.len = W64 0 := by rw [he] at Hbl; simp at Hbl; word
      simp only [h0]
      wp_auto
      wp_func_call; wp_call
      wp_auto
      wp_apply (wp_IsNil p)
      simp only [decide_eq_false Hpn]
      wp_auto
      iapply HΦ
      iframe Hm
      rw [he]
      by_cases hn : arrayIndexRef w8 (sint.Z (W64 0))
          (globalAddr google_golang_org.protobuf.proto.emptyBuf) = null
      · rw [hn]
        have hz : slice.mk null (W64 0 - W64 0) (W64 0 - W64 0) = slice.nil := by
          simp [slice.nil]
        rw [hz]
        iapply ownSlice_nil
      · iapply ownSlice_empty (DFrac.own 1) _ (by rfl) (by simp only; word)
        iapply array_empty _ _ hn
    · have h0 : b'.len ≠ W64 0 := by
        intro h; apply he; apply List.eq_nil_of_length_eq_zero; rw [Hbl.1, h]; rfl
      simp only [decide_eq_false h0]
      wp_auto
      iapply HΦ
      iframe

end proof

end EtcdGrove
end Perennial
