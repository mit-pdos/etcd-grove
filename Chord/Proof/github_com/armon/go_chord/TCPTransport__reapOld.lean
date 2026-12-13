/- Lean-first (no Rocq counterpart).

The proof of `TCPTransport.reapOld.spec`, over its callees' specs: a loop that returns once the
atomic `shutdown` (in `isTCPOut`'s invariant) reads 1, and otherwise sleeps and reaps the pool once
(`reapOnce`).
-/
module

public import Chord.Spec.github_com.armon.go_chord.TCPTransport__reapOld
public import Chord.Spec.github_com.armon.go_chord.TCPTransport__reapOnce
public import Perennial.Spec.time.Sleep
public import Perennial.Spec.sync.atomic.LoadInt32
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

theorem TCPTransport.reapOld.wp_proof
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_Sleep : time.Sleep.spec (GF := GF) (hG := hG))
    (wp_reapOnce : TCPTransport.reapOnce.spec (GF := GF) (hG := hG)) :
    TCPTransport.reapOld.spec (GF := GF) (hG := hG) := by
  intro ok t
  wp_start as #Hout
  ihave #Hout' := Hout
  iunfold isTCPOut at Hout'
  icases Hout' with ⟨%sock, %tmo, %mi, #Hsock, #Htmo, #Hmi, #Hshut, #Hmu, #Hnet, %Hsmall⟩
  ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
  · iPkgInit
  (try wp_auto)
  ihave HI : (True : IProp GF) $$ []
  · itrivial
  wp_for HI
  wp_apply wp_LoadInt32
  iinv Hshut with ⟨%x, >Hx⟩ Hcl
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  iexists x
  iframe Hx
  iintro Hx
  imod Hmask
  imod Hcl $$ [Hx] with -
  · inext; iexists x; iexact Hx
  imodintro
  (try wp_auto)
  wp_if_destruct
  · (try wp_auto)
    wp_for_post
    (try wp_auto)
    iapply HΦ
    itrivial
  (try wp_auto)
  wp_apply wp_Sleep
  (try wp_auto)
  wp_apply (wp_reapOnce ok t)
  · iexact Hout
  (try wp_auto)
  wp_for_post
  iframe

end proof

end github_com.armon.go_chord

end Perennial
