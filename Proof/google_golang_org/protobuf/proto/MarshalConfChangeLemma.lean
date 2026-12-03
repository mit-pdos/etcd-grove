/-
**`proto.Marshal` of a `*raftpb.ConfChange` at its content** (#37 stage S3d), over the protobuf model's
code: `Marshal` dispatches through `modelOf` (`proto.modelOfTyped`) to the model's `modelMarshal`, which
sizes the message (`PbModelSize`, uncached), preallocates (`growcap`, `make`, `copy`) when the size is
positive, appends its encoding (`PbModelAppend`: a `ConfChange` has no message field, so the cached
append reads no size cache) and checks it initialized (`PbModelIsInit`, `true`); an empty encoding is
`modelEmptyBytes`' `emptyBuf[:]` (`PbModelIsNil`, `false`), an empty slice either way. The result holds
`cc1EncC c`. What `proto.MarshalConfChange` and `proto.MarshalBootConfChange` are proved from: a lemma
over the callees' specs, not a function's proof. Lean-first.
-/
module

public import Spec.google_golang_org.protobuf.proto.modelOfTyped
public import Spec.google_golang_org.protobuf.proto.growcap
public import Spec.go_etcd_io.raft.v3.raftpb.ConfChange__PbModelSize
public import Spec.go_etcd_io.raft.v3.raftpb.ConfChange__PbModelAppend
public import Spec.go_etcd_io.raft.v3.raftpb.ConfChange__PbModelIsInit
public import Spec.go_etcd_io.raft.v3.raftpb.ConfChange__PbModelIsNil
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

theorem proto.wp_MarshalCC1
    (wp_modelOf : proto.modelOfTyped.spec (GF := GF) (hG := hG))
    (wp_growcap : proto.growcap.spec (GF := GF) (hG := hG))
    (wp_Size : raftpb.ConfChange.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : raftpb.ConfChange.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : raftpb.ConfChange.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : raftpb.ConfChange.PbModelIsNil.spec (GF := GF) (hG := hG))
    (p : Loc) (dq : DFrac) (c : CC1C) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗ cc1PtsC p dq c }}
      (App (Val (@! google_golang_org.protobuf.proto.Marshal))
        (Val #(interface.mkOk (go.GoType.PointerType raftpb.ConfChange.ty) #p)))
    {{ (d : GoSlice), RET (PairV #d #interface.nil); cc1PtsC p dq c ∗ d ↦* cc1EncC c }} := by
  have hT : go.typeSetContains (go.GoType.PointerType raftpb.ConfChange.ty)
      google_golang_org.protobuf.proto.pbModelMessage.ty = true := by go_type_set
  wp_start as Hm
  ihave %Hpn := cc1PtsC_ne_null p dq c $$ Hm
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
       wp_apply (wp_Append p dq c nb [] true) $$ [$Hm $Hnb $Hnbcap] as %b' ⟨Hm, Hb', Hcap', -⟩)
    | (rw [decide_eq_false hg]
       wp_auto
       wp_apply (wp_Append p dq c slice.nil [] true) $$ [$Hm $Hb $Hcap] as %b' ⟨Hm, Hb', Hcap', -⟩)
  all_goals
    wp_apply (wp_IsInit p)
    simp only [List.nil_append]
    ihave %Hbl := ownSlice_len _ _ _ $$ Hb'
    by_cases he : cc1EncC c = []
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

section boot
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- **The content of a bootstrap conf change** (`bootConfChange`): `Type` and `NodeId` set, `Id` unset,
`Context` absent when empty, no unknown fields. -/
def bootCC (m : ConfChangeM) : CC1C :=
  ⟨none, some m.type, some m.nodeId, if m.context = [] then none else some m.context, []⟩

theorem bootCC_enc (m : ConfChangeM) (h : m.type = W32 0) :
    cc1EncC (bootCC m) = ccBootWire m.nodeId m.context := by
  simp [cc1EncC, bootCC, ccBootWire, h]

theorem bootConfChange_cc1PtsC (p : Loc) (dq : DFrac) (m : ConfChangeM) :
    bootConfChange (GF := GF) p dq m ⊢ cc1PtsC p dq (bootCC m) := by
  unfold bootConfChange
  iintro ⟨%pt, %pn, %cs, %Hnn, HT, #cT, HN, #cN, HI, HC, #Hcs, #Hpb⟩
  obtain ⟨hp, -, -, hcs⟩ := Hnn
  ihave %Hl := ownSlice_len _ _ _ $$ Hcs
  simp only [bootCC]
  iapply (cc1PtsC_fold p dq ⟨_, _, _, _, _⟩ null pt pn cs hp) $$ HI [] HT [] HN [] HC [] Hpb
  · simp only [bootCC, optCell]; ipureintro; trivial
  · simp only [bootCC, optCell]; iexact cT
  · simp only [bootCC, optCell]; iexact cN
  · by_cases h : m.context = []
    · simp only [bootCC, h, ↓reduceIte, bytesC]; ipureintro; exact hcs h
    · simp only [bootCC, h, ↓reduceIte, bytesC]
      iframe Hcs
      ipureintro
      intro hn; subst hn
      apply h
      apply List.eq_nil_of_length_eq_zero
      rw [Hl.1]; rfl

theorem cc1PtsC_bootConfChange (p : Loc) (dq : DFrac) (m : ConfChangeM) :
    cc1PtsC (GF := GF) p dq (bootCC m) ⊢ bootConfChange p dq m := by
  unfold cc1PtsC bootConfChange
  iintro ⟨%pi, %pt, %pn, %cs, %Hnn, HI, #HIc, HT, #HTc, HN, #HNc, HC, #HCc, #Hpb⟩
  simp only [bootCC, optCell]
  icases HIc with %Hpi
  subst Hpi
  ihave %Hpt := typedPointsto_not_null _ _ _ $$ HTc
  ihave %Hpn := typedPointsto_not_null _ _ _ $$ HNc
  ihave #Hd := bytesC_ro cs _ $$ HCc
  by_cases h : m.context = []
  · simp only [h, ↓reduceIte, bytesC, Option.getD_none]
    icases HCc with %Hcs
    iexists pt, pn, cs
    iframe
    iframe HTc HNc Hpb
    isplitr
    · ipureintro; exact ⟨Hnn, Hpt, Hpn, fun _ => Hcs⟩
    iexact Hd
  · simp only [h, ↓reduceIte, Option.getD_some]
    iexists pt, pn, cs
    iframe
    iframe HTc HNc Hd Hpb
    ipureintro; exact ⟨Hnn, Hpt, Hpn, fun e => by simp_all⟩

end boot

end EtcdGrove
end Perennial
