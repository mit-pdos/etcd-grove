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

/-- A decoded list of `ok` vnodes, all present: its pointers are not nil, and their ids are the
list's. -/
theorem vnodeIs_ids (ok : VnodeV → Prop) (ps : List Loc) (vs : List (Option VnodeV))
    (h : ∀ o ∈ vs, someOk ok o) :
    ([∗list] p; o ∈ ps; vs, vnodeIs (GF := GF) o p) ⊢
      ⌜∀ p ∈ ps, p ≠ null⌝ ∗ [∗list] p; id ∈ ps; (vs.filterMap _root_.id).map (·.id), vnodeId p id := by
  induction ps generalizing vs with
  | nil =>
    iintro H
    ihave %Hl := BigSepL2.bigSepL2_length $$ H
    cases vs with
    | nil => isplitl; · ipureintro; simp
             simp; iapply BigSepL2.bigSepL2_nil.2; iempintro
    | cons _ _ => simp at Hl
  | cons p ps ih =>
    cases vs with
    | nil =>
      iintro H
      ihave %Hl := BigSepL2.bigSepL2_length $$ H
      simp at Hl
    | cons o vs =>
      iintro H
      icases BigSepL2.bigSepL2_cons.1 $$ H with ⟨Hp, Hr⟩
      icases ih vs (fun x hx => h x (by simp [hx])) $$ Hr with ⟨%Hnn, Hr⟩
      cases o with
      | none => exact absurd (h none (by simp)) (by simp [someOk])
      | some v =>
        unfold vnodeIs
        icases Hp with ⟨%vv, ⟨%Hpn, -⟩, Hpv, Hid⟩
        isplitl []
        · ipureintro; intro q hq; simp at hq; rcases hq with rfl | hq; exact Hpn; exact Hnn q hq
        simp only [List.filterMap_cons, _root_.id, List.map_cons]
        iapply BigSepL2.bigSepL2_cons.2
        iframe Hr
        unfold vnodeId; iexists vv; iframe Hpv Hid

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
  ihave #Hps' : [∗list] p; o ∈ ps; vs, vnodeIs (GF := GF) o p $$ [Hps]
  · iexact Hps
  isplitl
  · iapply vnodeIs_ptrs ok ps vs Hrf.1 $$ Hps'
  icases vnodeIs_ids ok ps vs Hrf.1 $$ Hps' with ⟨%Hnn, Hids⟩
  unfold ptrsSorted
  iexists ((vs.filterMap _root_.id).map (·.id))
  isplitr
  · ipureintro; exact Hrf.2.2
  rw [List.filter_eq_self.2 (fun q hq => by simpa using Hnn q hq)]
  iexact Hids

end proof

end github_com.armon.go_chord

end Perennial
