/- Lean-first (no Rocq counterpart).

The proof of `TCPTransport.Ping.spec`, over its callees' specs: the request `tcpPing` of an `ok`
vnode, `call`, then the reply (`repFor`: a `.bool`) decoded.
-/
module

public import Chord.Spec.github_com.armon.go_chord.TCPTransport__Ping
public import Chord.Spec.github_com.armon.go_chord.TCPTransport__call
public import Chord.Spec.github_com.armon.go_chord.putInt
public import Chord.Spec.github_com.armon.go_chord.putVnode
public import Chord.Spec.github_com.armon.go_chord.newDecoder
public import Chord.Spec.github_com.armon.go_chord.decoder__getBool
public import Chord.Spec.github_com.armon.go_chord.decoder__getError
public import Chord.Spec.github_com.armon.go_chord.decoder__done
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

theorem TCPTransport.Ping.wp_proof
    (wp_call : TCPTransport.call.spec (GF := GF) (hG := hG))
    (wp_putInt : putInt.spec (GF := GF) (hG := hG))
    (wp_putVnode : putVnode.spec (GF := GF) (hG := hG))
    (wp_newDecoder : newDecoder.spec (GF := GF) (hG := hG))
    (wp_getBool : decoder.getBool.spec (GF := GF) (hG := hG))
    (wp_getError : decoder.getError.spec (GF := GF) (hG := hG))
    (wp_done : decoder.done.spec (GF := GF) (hG := hG)) :
    TCPTransport.Ping.spec (GF := GF) (hG := hG) := by
  intro ok t vn
  wp_start as ⟨#Hout, #Hvn⟩
  ihave #Hout' : isTCPOut ok t $$ [Hout]
  · iexact Hout
  iunfold isTCPOut at Hout'
  icases Hout' with ⟨%sock, %tmo, %mi, -, -, -, -, -, #Hnet, %Hsmall⟩
  icases vnodePtr_is ok vn $$ Hvn with ⟨%vv, %id, %Hok, #Hvv, #Hvi⟩
  have hsz := Hsmall _ Hok
  simp only at hsz
  ihave #Haddr := chordNet_addr ok ⟨id, vv.Host'⟩ Hok $$ Hnet
  iStructNamed Hvv
  wp_auto
  ihave Hn0 : slice.nil ↦* ([] : List w8) $$ []
  · iapply ownSlice_nil
  ihave Hc0 : ownSliceCap w8 slice.nil (DFrac.own 1) $$ []
  · iapply ownSliceCap_nil
  wp_apply wp_putInt slice.nil [] (W64 0) (by simp) $$ [Hn0 Hc0] as %b1 ⟨Hb, Hc⟩
  · iframe Hn0 Hc0
  wp_apply wp_putVnode b1 ([] ++ u64Le (W64 0)) (some ⟨id, vv.Host'⟩) vn
      (by simp [encVnode, lp, u64Le_length]; omega)
    $$ [Hb Hc] as %b2 ⟨Hb, Hc⟩
  · iframe Hb Hc Hvi
  ipersist Hb
  wp_apply wp_call ok t vv.Host' b2 (.ping (some ⟨id, vv.Host'⟩))
      (by intro o ho; simp [Req.vnodes] at ho; subst ho; exact Hok)
    $$ [Hb] as %resp %err ⟨#Herr, Hres⟩
  · iframe Haddr Hout
    simp only [encReq, List.nil_append]
    iexact Hb
  icases Hres with (%Hne | ⟨%He, %r, Hresp, %Hr⟩)
  · cases err with
    | nil => exact absurd rfl Hne
    | ok e =>
      wp_auto
      iapply HΦ
      iexact Herr
  subst He
  obtain ⟨Hrf, Hrl⟩ := Hr
  cases r with
  | bool bv e =>
    ipersist Hresp
    wp_auto
    wp_apply wp_newDecoder resp _ $$ [Hresp] as %d Hd
    · iframe Hresp
    simp only [encRep] at Hrl ⊢
    have hfm := frameMax_lt
    wp_apply wp_getBool d bv (encErr e) $$ [Hd] as Hd
    · iframe Hd
    rw [← List.append_nil (encErr e)]
    wp_apply wp_getError d e [] (by simp only [List.length_append] at Hrl; omega) $$ [Hd]
      as %rerr ⟨Hd, #Hre⟩
    · iframe Hd
    wp_apply wp_done d [] $$ [Hd] as Hd
    · iframe Hd
    cases e with
    | none =>
      iunfold errIs at Hre
      icases Hre with %Hre
      subst Hre
      wp_auto
      iapply HΦ
      iapply errOk_nil
    | some m =>
      iunfold errIs at Hre
      icases Hre with ⟨%Hne, #Hrerr⟩
      cases rerr with
      | nil => exact absurd rfl Hne
      | ok ri =>
        wp_auto
        iapply HΦ
        iexact Hrerr
  | vnode _ _ => simp [repFor] at Hrf
  | vnodes _ _ => simp [repFor] at Hrf
  | none _ => simp [repFor] at Hrf

end proof

end github_com.armon.go_chord

end Perennial
