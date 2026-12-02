/- Lean-first (no Rocq counterpart).
`reconfigure`'s proof (kvsimple.go; its spec's file). Not yet proved.
-/
module

public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.reconfigure
public import KvRaft.Spec.go_etcd_io.raft.v3.raftpb.ConfChangeTransition__Enum
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Request
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.PutConfChange

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace raft_kvsimple

open Iris Iris.BI Iris.ProofMode Net kvraft go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [NetProtoGS]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.Assumptions]
variable [go.IntoValInj GoString]
variable [kvraft_sem : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions] [KdStor GF]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

attribute [local instance] kdStorageModel

/-- `(*ConfChangeTransition).Enum` (`c.transition.Enum()`): the value method on `*l`. -/
private theorem ConfChangeTransition.wp_ptr_Enum_of
    (wp_Enum : raftpb.ConfChangeTransition.Enum.spec (GF := GF) (hG := hG)) (l : Loc)
    (x : raftpb.ConfChangeTransition) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb ∗ (l ↦ x : IProp GF) }}
      (App (Val (l @!! go.GoType.PointerType raftpb.ConfChangeTransition.ty @!! go!"Enum"))
        (Val #()))
    {{ (p : Loc), RET #p; l ↦ x ∗ p ↦ x }} := by
  wp_start as Hl
  wp_auto
  haveI : go.NotInterface go.int32 := ⟨by unfold go.int32; trivial⟩
  wp_apply wp_Enum x
  iintro %p Hp
  iapply HΦ
  iframe

theorem reconfigure.wp_proof
    (wp_TransEnum : raftpb.ConfChangeTransition.Enum.spec (GF := GF) (hG := hG))
    (wp_PutConfChange : kvraft.PutConfChange.spec (GF := GF) (hG := hG))
    (wp_Request : kvraft.Request.spec (GF := GF) (hG := hG)) :
    reconfigure.spec (GF := GF) (hG := hG) := by
  haveI : go.NotInterface go.int32 := ⟨by unfold go.int32; trivial⟩
  intro F sl ls c HconfOk
  wp_start as ⟨#Hc, Hcfg⟩
  iunfold isClient at Hc
  icases Hc with ⟨#Hsl, %Hls, #Hap, #Hg⟩
  iunfold raft_kvcheck.connGlobals at Hg
  icases Hg with ⟨%eof, %ed, %et, #Heof, #Hed, #Het⟩
  iunfold configOk at Hcfg
  icases Hcfg with ⟨%chs, %Hto, Hst⟩
  iunfold stepsOk at Hst
  icases Hst with ⟨%ps, Hch, #Hccs⟩
  ihave #Hpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
  · iPkgInit
  ihave #Hkv : isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.raft.kvraft $$ []
  · iPkgInit
  try wp_auto
  icases typedPointsto_split _ _ _ $$ c with Hcf
  simp only [TypedPointsto.typedPointstoDef]
  icases Hcf with ⟨Hto, Hsteps, Htr, -⟩
  wp_apply ConfChangeTransition.wp_ptr_Enum_of wp_TransEnum _ _ $$ [$Hpb $Htr] as %ptr ⟨-, Hptr⟩
  try wp_auto
  imod cellRO_alloc _ _ $$ Hptr with #cT
  ihave #Hnilb : (slice.nil ↦*□ ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  imod ownConfChangeV2_of_struct «$r0_ptr»
    { state' := zeroValDef, Transition' := ptr, Changes' := c.steps', Context' := slice.nil,
      unknownFields' := slice.nil, sizeCache' := 0 }
    ⟨c.transition', chs, []⟩ ps ⊤ rfl $$ [«$r0» Hch] with Hv2
  · dsimp only
    iframe «$r0» Hch
    iframe cT Hccs Hnilb
  ihave Hcc : ownConfChangeI (interface.mkOk (go.GoType.PointerType raftpb.ConfChangeV2.ty) #«$r0_ptr»)
      (DFrac.own 1) (some (ConfChangeIM.v2 ⟨c.transition', chs, []⟩)) $$ [Hv2]
  · simp only [ownConfChangeI]
    iexists «$r0_ptr»
    iframe Hv2
    ipureintro; rfl
  ihave Hnil := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  ihave Hncap := ownSliceCap_nil (V := w8) (GF := GF)
  wp_apply wp_PutConfChange slice.nil [] _ (DFrac.own 1) _ $$ [$Hkv $Hnil $Hncap $Hcc]
    as %pl ⟨Hpl, -, -⟩
  -- the replica `c.to` is
  obtain ⟨i, Hi⟩ := List.mem_iff_getElem?.mp Hto.1
  iunfold raft_kvcheck.addrsProto at Hap
  ihave #Ha := BigSepL.bigSepL_lookup (Φ := fun i a =>
      iprop(⌜addrOk a = true⌝ ∗ addrProto a (kvP F (W64 (i + 1))) (kvQ F (W64 (i + 1))))) Hi $$ Hap
  icases Ha with ⟨%Hok, #Hpa⟩
  have Hlen : ((([] : List w8) ++ encCC (ConfChangeIM.v2 ⟨c.transition', chs, []⟩)).length : Int) + 17 < 2 ^ 63 := by
    have := encCC_length (ConfChangeIM.v2 ⟨c.transition', chs, []⟩)
    simp only [List.nil_append] at this ⊢
    simp only [raft_kvreconf.ccToV2] at this
    have := Hto.2
    omega
  have Hreq : (reqBytes (W8 3) (W64 300000000) ([] ++ encCC (ConfChangeIM.v2 ⟨c.transition', chs, []⟩))).length < 2 ^ 63 := by
    simp [reqBytes, u64Le_length] at Hlen ⊢; omega
  ihave #HT : ∀ cn, kvP F (W64 (i + 1)) cn
      (helloClientB :: putB (reqBytes (W8 3) (W64 300000000) ([] ++ encCC (ConfChangeIM.v2 ⟨c.transition', chs, []⟩)))) $$ []
  · iintro %cn
    iapply kvP_req F _ cn (W8 3) _ _ Hreq
    rw [reqOk_conf]
    ipureintro; exact HconfOk _
  wp_apply wp_Request c.to' (W8 3) (W64 300000000) pl _ (DFrac.own 1)
      (kvW F (W64 (i + 1))) (kvR F (W64 (i + 1))) iprop(True) eof ed et Hlen $$ [Hpl] as %b %ok -
  · iframe Hpl Heof Hed Het
    isplitr
    · ipureintro; exact Hok
    iapply kv_dial F _ c.to' _ $$ Hpa HT
  try wp_auto
  iapply HΦ
  itrivial

end proof

end raft_kvsimple
end EtcdGrove
end Perennial
