/- Lean-first (no Rocq counterpart).

The proof of `TCPTransport.callNone.spec`, over its callees' specs: `call`, then the reply (a
`.none`) decoded: its error.
-/
module

public import Chord.Spec.github_com.armon.go_chord.TCPTransport__callNone
public import Chord.Spec.github_com.armon.go_chord.TCPTransport__call
public import Chord.Spec.github_com.armon.go_chord.newDecoder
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

theorem TCPTransport.callNone.wp_proof
    (wp_call : TCPTransport.call.spec (GF := GF) (hG := hG))
    (wp_newDecoder : newDecoder.spec (GF := GF) (hG := hG))
    (wp_getError : decoder.getError.spec (GF := GF) (hG := hG))
    (wp_done : decoder.done.spec (GF := GF) (hG := hG)) :
    TCPTransport.callNone.spec (GF := GF) (hG := hG) := by
  intro ok t host req rq hok hkind
  wp_start as ⟨#Hout, #Haddr, #Hreq⟩
  wp_auto
  wp_apply wp_call ok t host req rq hok as %resp %err ⟨#Herr, Hres⟩
  · iframe Hout Haddr Hreq
  icases Hres with (%Hne | ⟨%He, %r, Hresp, %Hr⟩)
  · cases err with
    | nil => exact absurd rfl Hne
    | ok e =>
      wp_auto
      iapply HΦ
      iexact Herr
  subst He
  obtain ⟨Hrf, Hrl⟩ := Hr
  obtain ⟨e, rfl⟩ := hkind r Hrf
  ipersist Hresp
  wp_auto
  wp_apply wp_newDecoder resp _ $$ [Hresp] as %d Hd
  · iframe Hresp
  simp only [encRep] at Hrl ⊢
  have hfm := frameMax_lt
  rw [← List.append_nil (encErr e)]
  wp_apply wp_getError d e [] (by omega) $$ [Hd] as %rerr ⟨Hd, #Hre⟩
  · iframe Hd
  wp_apply wp_done d [] $$ [Hd] as Hd
  · iframe Hd
  cases e with
  | none =>
    iunfold errIs at Hre
    icases Hre with %Hre
    subst Hre
    (try wp_auto)
    iapply HΦ
    iapply errOk_nil
  | some m =>
    iunfold errIs at Hre
    icases Hre with ⟨%Hne, #Hrerr⟩
    (try wp_auto)
    iapply HΦ
    iexact Hrerr

end proof

end github_com.armon.go_chord

end Perennial
