/- Lean-first (no Rocq counterpart).

The proof of `LocalTransport.FindSuccessors.specL`: `get`; a local vnode answers by `FindSuccessorsI`,
another by `TCPTransport.FindSuccessors` (its answers are non-nil `ok` pointers).
-/
module

public import Chord.Spec.github_com.armon.go_chord.LocalTransport__FindSuccessors
public import Chord.Spec.github_com.armon.go_chord.LocalTransport__get
public import Chord.Spec.github_com.armon.go_chord.TCPTransport__FindSuccessors
import all Chord.Proof.github_com.armon.go_chord.Api

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace github_com.armon.go_chord

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.Assumptions]
variable [π : NetProtoGS]

theorem LocalTransport.FindSuccessors.wp_proofL
    (wp_get : LocalTransport.get.spec (GF := GF) (hG := hG))
    (wp_TFS : TCPTransport.FindSuccessors.spec (GF := GF) (hG := hG)) :
    LocalTransport.FindSuccessors.specL (GF := GF) (hG := hG) := by
  intro ok r lt t vn n key kb dq
  iintro #HI
  imodintro
  wp_start as ⟨#Hsh, #Hvn, Hkey, Htok⟩
  ihave #Hlt : isLocalTr ok r lt t $$ []
  · unfold isRingSharedAt at *
    icases Hsh with ⟨%cfg, %cv, -, -, -, -, -, Hl⟩
    iexact Hl
  wp_auto
  wp_apply wp_get ok r lt t vn $$ [Htok] as %obj %b ⟨Htok, Hres⟩
  · iframe Hlt Hvn Htok
  icases Hres with (%Hb | ⟨%Hb, %lv, %Hobj, #Hlv⟩)
  · -- not local: over TCP
    subst Hb
    ihave #Hlt' := Hlt
    iunfold isLocalTr at Hlt'
    icases Hlt' with ⟨%lm, #Hrem, -, #Hout, -⟩
    wp_auto
    wp_apply wp_TFS ok t vn n key kb dq $$ [Hkey] as %sl %err ⟨Hkey, #Herr, Hres⟩
    · iframe Hout Hvn Hkey
    (try wp_auto)
    iapply HΦ
    iframe Hkey Htok Herr
    icases Hres with (%Hne | ⟨%He, %ps, Hsl, %Hlen, #Hps, #Hpsort⟩)
    · ileft; ipureintro; exact Hne
    · iright
      ihave %Hnn := vnodePtrs_nonnull ok ps $$ Hps
      isplitr
      · ipureintro; exact He
      iexists ps
      iframe Hsl Hpsort
      isplitr
      · ipureintro
        refine ⟨Hlen, ?_⟩
        intro p hp
        exact Hnn p (List.mem_of_mem_head? hp)
      · unfold vnPrefix
        iexists ps, []
        iframe Hps
        ipureintro
        simp only [List.append_nil, List.not_mem_nil, false_implies, implies_true, and_true, true_and]
        exact Hnn
  · -- local: the vnode answers
    subst Hb Hobj
    ihave #Hcore : isVnodeCore ok lv $$ []
    · unfold isVnodeCore isRingShared
      iexists r
      iframe Hlv
      iexists lt, t
      iexact Hsh
    iunfold localVnode.FindSuccessorsI at HI
    wp_auto
    wp_apply HI $$ [Hkey Htok] as %sl %err ⟨Hkey, Htok, #Herr, Hres⟩
    · iframe Hcore Hkey Htok
    (try wp_auto)
    iapply HΦ
    iframe Hkey Htok Herr
    icases Hres with (%Hne | ⟨%He, %ps, Hsl, %Hlen, #Hps, #Hpsort⟩)
    · ileft; ipureintro; exact Hne.1
    · iright
      isplitr
      · ipureintro; exact He
      iexists ps
      iframe Hsl Hps Hpsort
      ipureintro
      have : sint.nat n ≤ uint.nat n := by word
      exact ⟨by omega, Hlen.2.2⟩

end proof

end github_com.armon.go_chord

end Perennial
