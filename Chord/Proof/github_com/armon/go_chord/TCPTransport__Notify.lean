/- Lean-first (no Rocq counterpart).

The proof of `TCPTransport.Notify.spec`, over its callees' specs: the request `tcpNotifyReq` of
the target and the vnode itself, `callVnodes`; the reply's vnodes nil or `ok` (`repFor`).
-/
module

public import Chord.Spec.github_com.armon.go_chord.TCPTransport__Notify
public import Chord.Spec.github_com.armon.go_chord.TCPTransport__callVnodes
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

theorem TCPTransport.Notify.wp_proof
    (wp_callVnodes : TCPTransport.callVnodes.spec (GF := GF) (hG := hG))
    (wp_putInt : putInt.spec (GF := GF) (hG := hG))
    (wp_putVnode : putVnode.spec (GF := GF) (hG := hG)) :
    TCPTransport.Notify.spec (GF := GF) (hG := hG) := by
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
  wp_apply wp_putInt slice.nil [] (W64 3) (by simp) $$ [Hn0 Hc0] as %b1 ⟨Hb, Hc⟩
  · iframe Hn0 Hc0
  wp_apply wp_putVnode b1 ([] ++ u64Le (W64 3)) (some ⟨id, vv.Host'⟩) target
      (by simp [encVnode, lp, u64Le_length]; omega)
    $$ [Hb Hc] as %b2 ⟨Hb, Hc⟩
  · iframe Hb Hc Hvi
  wp_apply wp_putVnode b2 ([] ++ u64Le (W64 3) ++ encVnode (some ⟨id, vv.Host'⟩))
      (some ⟨sid, sv.Host'⟩) self
      (by simp [encVnode, lp, u64Le_length]; omega)
    $$ [Hb Hc] as %b3 ⟨Hb, Hc⟩
  · iframe Hb Hc Hsi
  ipersist Hb
  wp_apply wp_callVnodes ok t vv.Host' b3 (.notify (some ⟨id, vv.Host'⟩) (some ⟨sid, sv.Host'⟩))
      (by intro o ho; simp [Req.vnodes] at ho; rcases ho with rfl | rfl <;> assumption)
      (by intro r hr; cases r <;> simp [repFor] at hr; exact ⟨_, _, rfl⟩)
    $$ [Hb] as %sl %err ⟨#Herr, Hres⟩
  · iframe Haddr Hout
    simp only [encReq, List.nil_append, List.append_assoc]
    iexact Hb
  iapply HΦ
  iframe Herr
  icases Hres with (%Hne | ⟨%He, %ps, %vs, Hsl, %Hrf, Hps⟩)
  · ileft; ipureintro; exact Hne
  iright
  isplitr
  · ipureintro; exact He
  iexists ps
  iframe Hsl
  iapply vnodeIs_opts ok ps vs (by simpa [repFor] using Hrf) $$ Hps

end proof

end github_com.armon.go_chord

end Perennial
