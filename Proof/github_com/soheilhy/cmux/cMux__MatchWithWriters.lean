/-
The proof of `MatchWithWriters`: the new listener accepts from a channel of its own; its other methods are the root's.
-/
module

public import Spec.github_com.soheilhy.cmux.cMux__MatchWithWriters
public import Spec.github_com.soheilhy.cmux.muxListener__Accept
public import Proof.github_com.soheilhy.cmux.Connc
import all Proof.net.ListenerOk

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

theorem cmux.cMux.MatchWithWriters.wp_proof
    (hAccept : cmux.muxListener.Accept.spec (GF := GF) (hG := hG)) :
    cmux.cMux.MatchWithWriters.spec (GF := GF) (hG := hG) := by
  intro m l la P Q V M sl fs
  wp_start as ⟨Hm, Hsl, #Hfs, #HV⟩
  iapply wp_fupd
  iunfold cmux.muxOpen at Hm
  icases Hm with ⟨%donec, %sls, %es, %γs, #Hf, Hmu, Hsls, Hes, Hcap, #HE, Hds, Hcl, Ht, Hl⟩
  ihave #Hf' := Hf
  iunfold cmux.muxFields at Hf'
  icases Hf' with ⟨%errh, %γd, #Hroot, #Hbl, -, -, -, -, #Hlc, -⟩
  iunfold lisClosable at Hlc
  icases Hlc with ⟨%ii, %h, #Hsh⟩
  subst h
  ipersist Hsl
  wp_auto
  wp_apply chan.wp_make2 (V := GoInterface) (t := _root_.Perennial.net.Conn.ty) (W64 1024) $$ [] as %ch %γ ⟨#Hch, -, Hoc⟩
  · ipureintro; decide
  wp_apply chan.wp_make1 (V := Unit) (t := go.GoType.StructType []) $$ [] as %dn %γn ⟨#Hdch, -, Hdoc⟩
  imod alloc_broadcast_chan (E := ⊤) iprop(True) γn dn $$ Hdch Hdoc with Hdn
  ihave #Hdu := ownBroadcastChan_Unknown $$ Hdn
  imod cmux.connc_alloc ch γ γs (cmux.muxAccepted la P Q M) $$ [$Hch $Hoc] with ⟨%γc, #Hcc, Hct⟩
  imod ghostVar_alloc (GF := GF) () with ⟨%γa, HA⟩
  try wp_auto
  wp_apply wp_slice_literal (V := cmux.matchersListener) [_]
  isplitr
  · ipureintro; rfl
  iintro %s1 ⟨Hs1, -⟩
  wp_auto
  wp_apply wp_slice_append (V := cmux.matchersListener) $$ [$Hes $Hcap $Hs1] as %sls' ⟨Hes, Hcap, -⟩
  try wp_auto
  imodintro
  iapply HΦ
  generalize hv : ({ Listener' := GoInterface.ok ii, connc' := ch, donec' := dn } : cmux.muxListener) = v
  ihave #Hsh' : lisSharedOk ⟨cmux.muxListener.ty, #v⟩ $$ []
  · subst hv
    iapply lisSharedOk_fwd _ ii
    · method_set cmux.muxListener.ty go!"ServeConnFunc"
    · method_set cmux.muxListener.ty go!"SyscallConn"
    iframe Hsh
    isplit
    · method_fwd cmux.muxListener.ty
    isplit
    · method_fwd cmux.muxListener.ty
    iintro !> %Ψ HΨ
    iunfold lisSharedOk at Hsh
    icases Hsh with ⟨-, -, #Heq, -⟩
    generalize GoInterface.ok ii = li
    -- field by field; the root's comparison as `Heq`, before `wp_auto` unfolds it
    repeat (first
      | (wp_bind (App (Val (GoInstruction (GoOp GoEquals _root_.Perennial.net.Listener.ty))) (Val (PairV #li #li)))
         iapply Heq)
      | wp_pure)
    iapply HΨ
  isplitl [Hmu Hds Hcl Ht Hl Hct Hdn Hes Hcap Hsls]
  · unfold cmux.muxOpen
    iexists donec, sls', _, γs
    iframe Hf Hmu Hsls Hes Hcap Ht Hl
    isplit
    · iapply BigSepL.bigSepL_append.2
      iframe HE
      iapply BigSepL.bigSepL_singleton.2
      unfold cmux.isEntry
      iexists V, M, fs, γ, γc
      subst hv
      iframe Hcc Hsl Hfs HV
      ipureintro; rfl
    isplitl [Hds Hdn]
    · unfold cmux.donecs
      rw [List.map_append, ← List.cons_append]
      iapply BigSepL.bigSepL_append.2
      iframe Hds
      simp only [List.map_cons, List.map_nil]
      iapply BigSepL.bigSepL_singleton.2
      unfold cmux.donecSt
      subst hv
      iexists γn
      ileft; iexact Hdn
    · iapply BigSepL.bigSepL_append.2
      iframe Hcl
      iapply BigSepL.bigSepL_singleton.2
      unfold cmux.entryClose
      subst hv
      iexists M, γ, γc
      iframe Hcc Hct
  isplitl
  · unfold lisServe
    iexists ⟨cmux.muxListener.ty, #v⟩, iprop(ghostVar γa 1 ())
    iframe Hsh' HA
    isplit
    · ipureintro; rfl
    unfold lisAcceptOk
    iintro !> !> %Ψ HA HΨ
    wp_apply hAccept v γ γs γc _ γn $$ [] as %c %err H
    · subst hv
      iframe Hcc Hdu
      try iPkgInit
    iapply HΨ
    iframe HA H
  · unfold lisClosable
    iexists _
    iframe Hsh'
    ipureintro; rfl

end proof

end EtcdGrove
end Perennial
