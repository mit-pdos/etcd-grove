/- Lean-first (no Rocq counterpart).

The proof of `LocalTransport.GetPredecessor.spec`: `get`; a local vnode's `GetPredecessor`, or
the TCP transport's.
-/
module

public import Chord.Spec.github_com.armon.go_chord.LocalTransport__GetPredecessor
public import Chord.Spec.github_com.armon.go_chord.LocalTransport__get
public import Chord.Spec.github_com.armon.go_chord.TCPTransport__GetPredecessor
public import Chord.Spec.github_com.armon.go_chord.localVnode__GetPredecessor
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

theorem LocalTransport.GetPredecessor.wp_proof
    (wp_get : LocalTransport.get.spec (GF := GF) (hG := hG))
    (wp_V : localVnode.GetPredecessor.spec (GF := GF) (hG := hG))
    (wp_T : TCPTransport.GetPredecessor.spec (GF := GF) (hG := hG)) :
    LocalTransport.GetPredecessor.spec (GF := GF) (hG := hG) := by
  intro ok r lt t vn
  wp_start as ⟨#Hrs, #Hvn, Htok⟩
  ihave #Hrs' : isRingSharedAt ok r lt t $$ [Hrs]
  · iexact Hrs
  iunfold isRingSharedAt at Hrs'
  icases Hrs' with ⟨%cfg, %cv, -, -, -, -, -, #Hlt⟩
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
    wp_apply wp_T ok t vn as %p %err ⟨#Herr, #Hp⟩
    · iframe Hout Hvn 
    (try wp_auto)
    iapply HΦ
    iframe Htok
    iframe Herr Hp
  · subst Hb Hobj
    ihave #Hcore : isVnodeCore ok lv $$ []
    · unfold isVnodeCore isRingShared
      iexists r
      iframe Hlv
      iexists lt, t
      iexact Hrs
    (try wp_auto)
    wp_apply wp_V ok lv  as %p %err ⟨%He, #Hp⟩
    · iframe Hcore 
    (try wp_auto)
    iapply HΦ
    iframe Htok
    subst He
    iframe Hp
    iapply errOk_nil

end proof

end github_com.armon.go_chord

end Perennial
