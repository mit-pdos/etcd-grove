/- Lean-first (no Rocq counterpart).

The proof of `TCPTransport.FindSuccessors.spec`, over its callees' specs.
-/
module

public import Chord.Spec.github_com.armon.go_chord.TCPTransport__FindSuccessors

public import Chord.Spec.github_com.armon.go_chord.TCPTransport__callVnodes
public import Chord.Spec.github_com.armon.go_chord.putInt
public import Chord.Spec.github_com.armon.go_chord.putVnode
public import Chord.Spec.github_com.armon.go_chord.putBytes
public import Chord.Proof.github_com.armon.go_chord.Defs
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

theorem TCPTransport.FindSuccessors.wp_proof
    (wp_callVnodes : TCPTransport.callVnodes.spec (GF := GF) (hG := hG))
    (wp_putInt : putInt.spec (GF := GF) (hG := hG))
    (wp_putVnode : putVnode.spec (GF := GF) (hG := hG))
    (wp_putBytes : putBytes.spec (GF := GF) (hG := hG)) :
    TCPTransport.FindSuccessors.spec (GF := GF) (hG := hG) := by
  intro ok t vn n key kb dq
  wp_start as ⟨#Hout, #Hvn, Hkey⟩
  ihave #Hout' : isTCPOut ok t $$ [Hout]
  · iexact Hout
  iunfold isTCPOut at Hout'
  icases Hout' with ⟨%sock, %tmo, %mi, -, -, -, -, -, #Hnet, %Hsmall⟩
  iunfold vnodePtr at Hvn
  icases Hvn with ⟨%vv, %id, %Hnn, #Hvv, #Hid, %Hok⟩
  have hsz := Hsmall _ Hok
  simp only at hsz
  ihave #Haddr := chordNet_addr ok ⟨id, vv.Host'⟩ Hok $$ Hnet
  iStructNamed Hvv
  wp_auto
  ihave Hn0 : slice.nil ↦* ([] : List w8) $$ []
  · iapply ownSlice_nil
  ihave Hc0 : ownSliceCap w8 slice.nil (DFrac.own 1) $$ []
  · iapply ownSliceCap_nil
  wp_apply wp_putInt slice.nil [] (W64 4) (by simp) $$ [Hn0 Hc0] as %b1 ⟨Hb, Hc⟩
  · iframe Hn0 Hc0
  ihave #Hvi : vnodeIs (some ⟨id, vv.Host'⟩) vn $$ []
  · iunfold vnodeIs; iexists vv; iframe Hvv Hid; ipureintro; exact ⟨Hnn, rfl⟩
  have hev : (encVnode (some ⟨id, vv.Host'⟩)).length ≤ 24 + 2 ^ 21 := by
    simp only [encVnode, lp, List.length_append, u64Le_length]; omega
  wp_apply wp_putVnode b1 ([] ++ u64Le (W64 4)) (some ⟨id, vv.Host'⟩) vn (by simp [u64Le_length]; omega)
    $$ [Hb Hc] as %b2 ⟨Hb, Hc⟩
  · iframe Hb Hc Hvi
  wp_apply wp_putInt b2 ([] ++ u64Le (W64 4) ++ encVnode (some ⟨id, vv.Host'⟩)) n (by simp [u64Le_length]; omega) $$ [Hb Hc] as %b3 ⟨Hb, Hc⟩
  · iframe Hb Hc
  wp_apply wp_putBytes b3
    ([] ++ u64Le (W64 4) ++ encVnode (some ⟨id, vv.Host'⟩) ++ u64Le n) key kb dq (by simp [u64Le_length]; omega) $$ [Hb Hc Hkey]
    as %b4 ⟨Hb, Hc, Hkey⟩
  · iframe Hb Hc Hkey
  ipersist Hb
  wp_apply wp_callVnodes ok t vv.Host' b4 (.findSuc (some ⟨id, vv.Host'⟩) n kb)
      (by intro o ho; simp [Req.vnodes] at ho; subst ho; exact Hok)
      (by intro r hr; cases r <;> simp [repFor] at hr; exact ⟨_, _, rfl⟩)
    $$ [Hb] as %sl %err ⟨#Herr, Hres⟩
  · iframe Haddr
    iframe Hout
    simp only [encReq, List.nil_append, List.append_assoc]
    iexact Hb
  iapply HΦ
  iframe Hkey Herr
  icases Hres with (%Hne | ⟨%He, %ps, %vs, Hsl, %Hrf, Hps⟩)
  · ileft; ipureintro; exact Hne
  iright
  isplitr
  · ipureintro; exact He
  simp only [repFor] at Hrf
  ihave %Hl := BigSepL2.bigSepL2_length $$ Hps
  iexists ps
  iframe Hsl
  isplitr
  · ipureintro; omega
  iapply vnodeIs_ptrs ok ps vs Hrf.1 $$ Hps

end proof

end github_com.armon.go_chord

end Perennial
