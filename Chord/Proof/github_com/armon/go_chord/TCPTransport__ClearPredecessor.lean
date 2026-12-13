/- Lean-first (no Rocq counterpart).

The proof of `TCPTransport.ClearPredecessor.spec`, over its callees' specs: the request
`tcpClearPredReq` of the target and the vnode itself, `callNone`.
-/
module

public import Chord.Spec.github_com.armon.go_chord.TCPTransport__ClearPredecessor
public import Chord.Spec.github_com.armon.go_chord.TCPTransport__callNone
public import Chord.Spec.github_com.armon.go_chord.putInt
public import Chord.Spec.github_com.armon.go_chord.putVnode
public import Chord.Proof.github_com.armon.go_chord.ClientDefs
import all Chord.Proof.github_com.armon.go_chord.Api

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProofMode Net

namespace github_com.armon.go_chord

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.Assumptions]
variable [π : NetProtoGS]

theorem TCPTransport.ClearPredecessor.wp_proof
    (wp_callNone : TCPTransport.callNone.spec (GF := GF) (hG := hG))
    (wp_putInt : putInt.spec (GF := GF) (hG := hG))
    (wp_putVnode : putVnode.spec (GF := GF) (hG := hG)) :
    TCPTransport.ClearPredecessor.spec (GF := GF) (hG := hG) := by
  intro ok t target self
  wp_start as ⟨#Hout, #Htg, #Hself⟩
  ihave #Hout' : isTCPOut ok t $$ [Hout]
  · iexact Hout
  iunfold isTCPOut at Hout'
  icases Hout' with ⟨%sock, %tmo, %mi, -, -, -, -, -, #Hnet, %Hsmall⟩
  icases vnodePtr_is ok target $$ Htg with ⟨%vv, %id, %Hok, #Hvv, #Hvi⟩
  icases vnodePtr_is ok self $$ Hself with ⟨%sv, %sid, %Hsok, #Hsv, #Hsi⟩
  have hsz := Hsmall _ Hok
  have hssz := Hsmall _ Hsok
  simp only at hsz hssz
  ihave #Haddr := chordNet_addr ok ⟨id, vv.Host'⟩ Hok $$ Hnet
  iStructNamed Hvv
  wp_auto
  ihave Hn0 : slice.nil ↦* ([] : List w8) $$ []
  · iapply ownSlice_nil
  ihave Hc0 : ownSliceCap w8 slice.nil (DFrac.own 1) $$ []
  · iapply ownSliceCap_nil
  wp_apply wp_putInt slice.nil [] (W64 5) (by simp) $$ [Hn0 Hc0] as %b1 ⟨Hb, Hc⟩
  · iframe Hn0 Hc0
  wp_apply wp_putVnode b1 ([] ++ u64Le (W64 5)) (some ⟨id, vv.Host'⟩) target
      (by simp [encVnode, lp, u64Le_length]; omega)
    $$ [Hb Hc] as %b2 ⟨Hb, Hc⟩
  · iframe Hb Hc Hvi
  wp_apply wp_putVnode b2 ([] ++ u64Le (W64 5) ++ encVnode (some ⟨id, vv.Host'⟩))
      (some ⟨sid, sv.Host'⟩) self
      (by simp [encVnode, lp, u64Le_length]; omega)
    $$ [Hb Hc] as %b3 ⟨Hb, Hc⟩
  · iframe Hb Hc Hsi
  ipersist Hb
  wp_apply wp_callNone ok t vv.Host' b3 (.clearPred (some ⟨id, vv.Host'⟩) (some ⟨sid, sv.Host'⟩))
      (by intro o ho; simp [Req.vnodes] at ho; rcases ho with rfl | rfl <;> assumption)
      (by intro r hr; cases r <;> simp [repFor] at hr; exact ⟨_, rfl⟩)
    $$ [Hb] as %err #Herr
  · iframe Haddr Hout
    simp only [encReq, List.nil_append, List.append_assoc]
    iexact Hb
  iapply HΦ
  iexact Herr

end proof

end github_com.armon.go_chord

end Perennial
