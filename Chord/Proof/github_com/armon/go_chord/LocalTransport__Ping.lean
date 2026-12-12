/- Lean-first (no Rocq counterpart).

The proof of `LocalTransport.Ping.spec`: `get`; a local vnode is alive, another is pinged over TCP.
-/
module

public import Chord.Spec.github_com.armon.go_chord.LocalTransport__Ping
public import Chord.Spec.github_com.armon.go_chord.LocalTransport__get
public import Chord.Spec.github_com.armon.go_chord.TCPTransport__Ping
public import Chord.Proof.github_com.armon.go_chord.ClientDefs
import all Chord.Proof.github_com.armon.go_chord.Api

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Net

namespace github_com.armon.go_chord

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.Assumptions]
variable [π : NetProtoGS]

theorem LocalTransport.Ping.wp_proof
    (wp_get : LocalTransport.get.spec (GF := GF) (hG := hG))
    (wp_TPing : TCPTransport.Ping.spec (GF := GF) (hG := hG)) :
    LocalTransport.Ping.spec (GF := GF) (hG := hG) := by
  intro ok r lt t vn
  wp_start as ⟨#Hlt, #Hvn, Htok⟩
  ihave #Hlt' : isLocalTr ok r lt t $$ [Hlt]
  · iexact Hlt
  iunfold isLocalTr at Hlt'
  icases Hlt' with ⟨%lm, #Hrem, #Hlm, #Hout, -⟩
  ihave #Hrem' : lt.[LocalTransport, go!"remote"] ↦□
      interface.mkOk (go.GoType.PointerType github_com.armon.go_chord.TCPTransport.ty) #t $$ [Hrem]
  · unfold tcpTransportVal; iexact Hrem
  iclear Hrem
  wp_auto
  wp_apply wp_get ok r lt t vn $$ [Htok] as %obj %b ⟨Htok, Hres⟩
  · iframe Hlt Hvn Htok
  icases Hres with (%Hb | ⟨%Hb, %lv, %Hobj, #Hlv⟩)
  · subst Hb
    (try wp_auto)
    wp_apply wp_TPing ok t vn as %b' %err #Herr
    · iframe Hout Hvn
    (try wp_auto)
    iapply HΦ
    iframe Htok Herr
  · subst Hb
    wp_auto
    iapply HΦ
    iframe Htok
    iapply errOk_nil

end proof

end github_com.armon.go_chord

end Perennial
