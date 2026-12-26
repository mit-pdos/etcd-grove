/-
Proof of `Spec/google_golang_org/grpc/DialContext.lean` over the model's body (`models/grpc`, which
keeps grpc-go v1.84.0's `DialContext`, `clientconn.go:210-283`; quepaxa-dial, 2026-12-01, `grpc.Dial`
per option (b)): the two prepended options, `NewClient` (its axiom: no error on this dial, and the
connection's `dopts.block`, `false`), `exitIdleMode` (its axiom: no error on a passthrough dial), the
non-blocking return. The blocking loop is not reached (`block` is `false`: no option sets it), nor is
the deferred `Close` (the result's error is `nil`). Lean-first (no Rocq counterpart).
-/
module

public import Spec.google_golang_org.grpc.DialContext
public import Spec.google_golang_org.grpc.withDefaultScheme
public import Spec.google_golang_org.grpc.WithLocalDNSResolution
public import Spec.google_golang_org.grpc.NewClient
public import Spec.google_golang_org.grpc.ClientConn__exitIdleMode

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Net

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.Assumptions]
variable [HasExt netExt] [π : NetProtoGS]

/- Not this instance: `ClientConn`'s generated `IntoValTyped` is built from its fields', among them
`resolver.Target`'s, a type Goose does not translate (`sorry -- axiomatized type`). The `cc.dopts.block`
load needs only `TypeRepr ClientConn.ty ClientConn`, which instance search would otherwise take from
`IntoValTyped.type_repr` of this instance (so the proof reached `sorryAx`); without it, it is the
package's assumption `ClientConn.type_repr` (`go.type_repr_underlying`). No other use of the struct's
typed points-to here (quepaxa-recvown, 2026-12-02). -/
attribute [-instance] google_golang_org.grpc.ClientConn.ClientConn_into_val_typed

set_option goose.wp.extras true in
theorem grpc.DialContext.wp_proof
    (wp_withDefaultScheme : grpc.withDefaultScheme.spec (GF := GF) (hG := hG))
    (wp_WithLocalDNSResolution : grpc.WithLocalDNSResolution.spec (GF := GF) (hG := hG))
    (wp_NewClient : grpc.NewClient.spec (GF := GF) (hG := hG))
    (wp_exitIdleMode : grpc.ClientConn.exitIdleMode.spec (GF := GF) (hG := hG)) :
    grpc.DialContext.spec (GF := GF) (hG := hG) := by
  intro ctx target sl ds Ok
  wp_start as ⟨#Htracing, #Hds, %Hp, #Hdok, #Hdir⟩
  obtain ⟨hres, hsch, hins, hcreds, hbytes, hdig⟩ := Hp
  obtain ⟨hne, hdp⟩ := dialNoErr_dialContextPrefix ds target hres hsch hins hcreds hbytes hdig
  iunfold dialOptsAt at Hds
  icases Hds with ⟨%os, #Hos, #Hosd⟩
  ihave %Hlen := (BigSepL2.bigSepL2_length (Φ := fun _ o d => grpcDialOptIs (GF := GF) o d)
    (l1 := os) (l2 := ds)) $$ Hosd
  wp_auto
  wp_apply wp_with_defer as %defer defer
  wp_apply wp_withDefaultScheme go!"passthrough" $$ [$Hpkg] as %o0 #Ho0
  wp_apply wp_WithLocalDNSResolution $$ [$Hpkg] as %o1 #Ho1
  wp_apply wp_slice_literal (V := GoInterface) [o0, o1]
  isplitr
  · ipureintro; rfl
  iintro %pl ⟨Hpl, Hplc⟩
  (try wp_auto)
  wp_apply wp_slice_append_dfrac (V := GoInterface) _ [o0, o1] (DFrac.own 1) sl os DFrac.discard
    $$ [$Hpl $Hplc $Hos] as %sl' ⟨Hsl', Hsl'c, -⟩
  · ipureintro; exact DFrac.valid_own_one
  imod ownSlice_persist _ _ _ $$ Hsl' with #Hsl'
  ihave #Hds' : dialOptsAt (GF := GF) sl' (dialContextPrefix ++ ds) $$ []
  · iunfold dialOptsAt
    iexists [o0, o1] ++ os
    iframe Hsl'
    iapply (BigSepL2.bigSepL2_append (l1b := os) (l2b := ds) (Or.inr Hlen)).2
    isplitl []
    · simp only [dialContextPrefix]
      iapply BigSepL2.bigSepL2_cons.2
      iframe Ho0
      iapply BigSepL2.bigSepL2_singleton.2
      iexact Ho1
    · iexact Hosd
  (try wp_auto)
  wp_apply wp_NewClient target sl' (dialContextPrefix ++ ds) GoInterface.nil [] [target] Ok
      (fun _ => iprop(True)) $$ [$Hpkg $Htracing $Hds'] as %cc %err Hres
  · isplitr
    · ipureintro; exact dialCredsInsecure_of_dialInsecure _ hne.1
    isplitr
    · ipureintro
      intro s hs
      rcases List.mem_append.1 hs with h | h
      · simp [dialContextPrefix] at h
        subst h
        unfold grpcSchemeOk
        refine ⟨by simp, ?_, ?_⟩ <;> decide
      · exact absurd h (hsch s)
    isplitr
    · iunfold dialTargetOk
      iright; iright
      ipureintro; exact hdp
    isplitr
    · rw [credsOfDial_dialContextPrefix, hcreds]
      iapply BigSepL.bigSepL_nil.2; itrivial
    iapply grpcDialDirect_append $$ Hdir
  icases Hres with (⟨%Herr, Hfr, Hrel, #Hblk⟩ | %Herr)
  rotate_left
  · exact absurd hne Herr.2.1
  subst Herr
  (try wp_auto)
  wp_apply wp_exitIdleMode cc [target] _ $$ [$Hfr] as %ie ⟨%Hie, Hfr⟩
  · iapply BigSepL.bigSepL_singleton.2
    iexact Hdok
  have Hie' := Hie hne
  subst Hie'
  ispecialize Hrel $$ Hfr
  iapply fupd_wp
  imod fupd_mask_mono CoPset.subseteq_top $$ Hrel with ⟨#Hconn, #Hcc, #Hco⟩
  imodintro
  (try wp_auto)
  rw [unaryIcsOf_dialContextPrefix, credsOfDial_dialContextPrefix, hcreds,
    connOptsOf_dialContextPrefix] at *
  (try wp_auto)
  iapply HΦ
  iframe #
  ipureintro; rfl

end proof

end EtcdGrove
end Perennial
