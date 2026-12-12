/- Lean-first (no Rocq counterpart).

The proof of `TCPTransport.callVnodes.spec`, over its callees' specs.
-/
module

public import Chord.Spec.github_com.armon.go_chord.TCPTransport__callVnodes

public import Chord.Spec.github_com.armon.go_chord.TCPTransport__call
public import Chord.Spec.github_com.armon.go_chord.newDecoder
public import Chord.Spec.github_com.armon.go_chord.decoder__getVnodes
public import Chord.Spec.github_com.armon.go_chord.decoder__getError
public import Chord.Spec.github_com.armon.go_chord.decoder__done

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

theorem repFor_vnodes_err (ok : VnodeV → Prop) (rq : Req) (vs : List (Option VnodeV))
    (e e' : Option GoString) (h : repFor ok rq (.vnodes vs e)) : repFor ok rq (.vnodes vs e') := by
  cases rq <;> simp_all [repFor]

theorem TCPTransport.callVnodes.wp_proof (wp_call : TCPTransport.call.spec (GF := GF) (hG := hG))
    (wp_newDecoder : newDecoder.spec (GF := GF) (hG := hG))
    (wp_getVnodes : decoder.getVnodes.spec (GF := GF) (hG := hG))
    (wp_getError : decoder.getError.spec (GF := GF) (hG := hG))
    (wp_done : decoder.done.spec (GF := GF) (hG := hG)) :
    TCPTransport.callVnodes.spec (GF := GF) (hG := hG) := by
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
      iframe Herr
      ileft; ipureintro; intro h; cases h
  subst He
  obtain ⟨Hrf, Hrl⟩ := Hr
  obtain ⟨vs, e, rfl⟩ := hkind r Hrf
  ipersist Hresp
  wp_auto
  wp_apply wp_newDecoder resp _ $$ [Hresp] as %d Hd
  · iframe Hresp
  simp only [encRep] at Hrl ⊢
  have hfm := frameMax_lt
  wp_apply wp_getVnodes d vs (encErr e) (by omega) $$ [Hd] as %vsl ⟨Hd, %ps, Hvsl, #Hps⟩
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
    isplitr
    · iapply errOk_nil
    iright
    isplitr
    · ipureintro; rfl
    iexists ps, vs
    iframe Hvsl Hps
    ipureintro; exact Hrf
  | some m =>
    iunfold errIs at Hre
    icases Hre with ⟨%Hne, #Hrerr⟩
    cases rerr with
    | nil => exact absurd rfl Hne
    | ok ri =>
      wp_auto
      iapply HΦ
      iframe Hrerr
      ileft; ipureintro; intro h; cases h

end proof

end github_com.armon.go_chord

end Perennial
