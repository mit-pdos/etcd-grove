/- Lean-first (no Rocq counterpart).

The proof of `TCPTransport.ListVnodes.spec`, over its callees' specs.
-/
module

public import Chord.Spec.github_com.armon.go_chord.TCPTransport__ListVnodes

public import Chord.Spec.github_com.armon.go_chord.TCPTransport__callVnodes
public import Chord.Spec.github_com.armon.go_chord.putInt
public import Chord.Spec.github_com.armon.go_chord.putString
public import Chord.Proof.github_com.armon.go_chord.Defs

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

theorem TCPTransport.ListVnodes.wp_proof
    (wp_callVnodes : TCPTransport.callVnodes.spec (GF := GF) (hG := hG))
    (wp_putInt : putInt.spec (GF := GF) (hG := hG))
    (wp_putString : putString.spec (GF := GF) (hG := hG)) :
    TCPTransport.ListVnodes.spec (GF := GF) (hG := hG) := by
  intro ok t host
  wp_start as ⟨#Hout, #Haddr⟩
  wp_auto
  ihave Hn0 : slice.nil ↦* ([] : List w8) $$ []
  · iapply ownSlice_nil
  ihave Hc0 : ownSliceCap w8 slice.nil (DFrac.own 1) $$ []
  · iapply ownSliceCap_nil
  wp_apply wp_putInt slice.nil [] (W64 1) (by simp) $$ [Hn0 Hc0] as %b1 ⟨Hb, Hc⟩
  · iframe Hn0 Hc0
  wp_apply wp_putString b1 ([] ++ u64Le (W64 1)) host (by simp [u64Le_length]) $$ [Hb Hc]
    as %b2 ⟨Hb, Hc⟩
  · iframe Hb Hc
  ipersist Hb
  wp_apply wp_callVnodes ok t host b2 (.list host)
      (by intro o ho; simp [Req.vnodes] at ho)
      (by intro r hr; cases r <;> simp [repFor] at hr; exact ⟨_, _, rfl⟩)
    $$ [Hb] as %sl %err ⟨#Herr, Hres⟩
  · iframe Hout Haddr
    simp only [encReq, List.nil_append]
    iexact Hb
  iapply HΦ
  iframe Herr
  icases Hres with (%Hne | ⟨%He, %ps, %vs, Hsl, %Hrf, Hps⟩)
  · ileft; ipureintro; exact Hne
  iright
  isplitr
  · ipureintro; exact He
  simp only [repFor] at Hrf
  iexists ps
  iframe Hsl
  iapply vnodeIs_ptrs ok ps vs Hrf $$ Hps

end proof

end github_com.armon.go_chord

end Perennial
