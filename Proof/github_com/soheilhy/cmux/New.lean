/-
The proof of `New`: the fields are never written again (`cmux.muxFields`); no listener yet.
-/
module

public import Spec.github_com.soheilhy.cmux.New

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net github_com.soheilhy

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.soheilhy.cmux.Assumptions]
variable [π : NetProtoGS]

theorem cmux.New.wp_proof :
    cmux.New.spec (GF := GF) (hG := hG) := by
  intro l la P Q
  wp_start as Hl
  iapply wp_fupd
  ihave #Hinit := github_com.soheilhy.cmux.cmuxInit_of_isPkgInit $$ Hpkg
  iunfold github_com.soheilhy.cmux.cmuxInit at Hinit
  icases Hinit with ⟨-, -, #Hnt⟩
  icases lisServe_closable _ _ $$ Hl with ⟨Hl, #Hcl⟩
  wp_auto
  wp_apply chan.wp_make1 (V := Unit) (t := go.GoType.StructType []) $$ [] as %donec %γd ⟨#Hch, -, Hoc⟩
  imod alloc_broadcast_chan (E := ⊤) iprop(True) γd donec $$ Hch Hoc with Hd
  imod ownTokAuth_alloc (GF := GF) with ⟨%γs, Ht⟩
  simp only [recv_eq_func_mk]
  wp_auto
  wp_alloc m as Hm
  wp_auto
  iStructNamed Hm
  ipersist root
  ipersist bufLen
  ipersist errh
  ipersist readTimeout
  ipersist donec
  imodintro
  iapply HΦ
  ihave #Hdu := ownBroadcastChan_Unknown $$ Hd
  unfold cmux.muxOpen
  iexists donec, slice.nil, [], γs
  iframe mu sls Hl Ht
  isplitr
  · unfold cmux.muxFields
    iexists _, γd
    iframe root bufLen errh readTimeout donec Hcl
    iframe Hdu
    iintro !> %e %Ψ HΨ
    wp_auto
    iapply HΨ
  isplitr
  · iapply ownSlice_nil
  isplitr
  · iapply ownSliceCap_nil
  isplitr
  · iapply BigSepL.bigSepL_nil.2; iempintro
  isplitl
  · unfold cmux.donecs
    simp only [List.map_nil]
    iapply BigSepL.bigSepL_singleton.2
    unfold cmux.donecSt
    iexists γd
    ileft
    iexact Hd
  · iapply BigSepL.bigSepL_nil.2; iempintro

end proof

end EtcdGrove
end Perennial
