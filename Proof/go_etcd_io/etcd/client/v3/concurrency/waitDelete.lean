/-
Proof of `Spec/go_etcd_io/etcd/client/v3/concurrency/waitDelete.lean`. Lean-first (no Rocq
counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.concurrency.waitDelete
public import Spec.go_etcd_io.etcd.client.v3.WithRev
public import Spec.go_etcd_io.etcd.client.v3.WatchResponse__Err
public import Proof.go_etcd_io.etcd.client.v3.concurrency.InvMutexLemmas

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace concurrency

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.client.v3.concurrency go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [EM : EtcdModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.concurrency.Assumptions]

theorem waitDelete.wp_proof_onWatch (wp_WithRev : WithRev.spec (GF := GF) (hG := hG))
    (wp_Err : WatchResponse.Err.spec (GF := GF) (hG := hG)) :
    waitDelete.onWatch (GF := GF) (hG := hG) := by
  intro ctx cs client wt key rev P
  wp_start as ⟨#Hwf, #HW, #Hctx, #HctxC⟩
  wp_auto
  wp_apply wp_with_defer
  iintro %defer Hdefer
  (try wp_auto)
  wp_apply (context.wp_WithCancel_ctx ctx cs iprop(True)) $$ [$Hctx]
      as %ctx' %γ' %cancel ⟨#Hcancel, #Hctx', #Hcc', #Hfrom'⟩
  ihave #HctxC' := metadata.outgoingCtxOkC_from ctx ctx' $$ [$Hfrom' $HctxC]
  iunfold context.cancelSpec at Hcancel
  ihave #Hcancel' := context.cancel_spec_forget _ _ _ $$ Hcancel
  (try wp_auto)
  wp_apply wp_WithRev rev as %f #Hf
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  ipersist Hsl
  generalize hsl : slice.mk sl _ _ = optsSl
  ihave #Hopts : optsAt optsSl ([withRevM rev] : List (OpFull → OpFull)) $$ []
  · iunfold optsAt
    iexists _
    iframe Hsl
    isplitr
    · ipureintro; rfl
    imodintro
    iintro %i %f' %g %Hf' %Hg
    rcases i with _ | i
    · cases Hf'; cases Hg; iexact Hf
    · simp at Hf'
  iunfold waitWatch at HW
  ihave #HWa := HW $$ %ctx' %({ cs with PDone := iprop(cs.PDone ∨ True), Done_gn := γ' }) %optsSl
  wp_auto
  wp_apply HWa $$ [$Hctx' $HctxC' $Hopts] as %wch %γw ⟨%elem, #Hwch, Hcons, #Hread⟩
  ihave IH : iprop(∃ (rcv : List go_etcd_io.etcd.client.v3.WatchResponse)
      (v : go_etcd_io.etcd.client.v3.WatchResponse),
      "Hcons" ∷ spscConsumer γw.spsc rcv ∗ "wr" ∷ wr_ptr ↦ v ∗
      "#Hse" ∷ go_etcd_io.etcd.cache.v3.statusErrOk v.closeErr') $$ [Hcons wr]
  · iexists [], _
    simp only [named]
    iframe
    iapply go_etcd_io.etcd.cache.v3.statusErrOk_nil
  wp_for IH
  (try wp_auto)
  wp_bind (App (Val (chan.receive _)) _)
  wp_apply wp_spsc_receive γw.spsc wch
    elem (fun _ => iprop(True)) rcv
    $$ [$Hwch $Hcons] as %v' %ok H
  cases ok
  · simp only [Bool.false_eq_true, ↓reduceIte]
    icases H with ⟨-, %Hv⟩
    wp_auto
    wp_for_post
    wp_apply wp_Err wr_ptr v (DFrac.own 1) $$ [$wr $Hse] as %err ⟨wr, %Herr, -⟩
    cases err with
    | ok e =>
      wp_auto
      wp_apply Hcancel'
      · imodintro; itrivial
      (try wp_auto)
      iapply HΦ
      ileft; ipureintro; intro h; cases h
    | nil =>
      wp_auto
      ihave #Hctx2 := Hctx
      iNamed Hctx2
      ihave #HErrU := HErr $$ %Broadcast.Unknown
      wp_apply HErrU as %cerr - -
      cases cerr with
      | ok e =>
        wp_auto
        wp_apply Hcancel'
        · imodintro; itrivial
        (try wp_auto)
        iapply HΦ
        ileft; ipureintro; intro h; cases h
      | nil =>
        wp_auto
        wp_apply errors.wp_New as %e -
        (try wp_auto)
        wp_apply Hcancel'
        · imodintro; itrivial
        (try wp_auto)
        iapply HΦ
        ileft; ipureintro; intro h; cases h
  simp only [↓reduceIte]
  icases H with ⟨HP, Hcons⟩
  ihave Helem := Hread $$ %_ %v' HP
  iunfold waitEvent at Helem
  icases Helem with ⟨%es, #Hevs, #Hse', #Hok⟩
  iunfold eventsAt at Hevs
  icases Hevs with ⟨%ls, #Hls, %Hlen, #Hev⟩
  wp_auto
  ihave %Hsl := ownSlice_len $$ Hls
  ihave IH2 : iprop(∃ (n : w64) (e0 : Loc),
      "i" ∷ i_ptr ↦ n ∗ "ev" ∷ ev_ptr ↦ e0 ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ (ls.length : Int)⌝) $$ [i ev]
  · iexists W64 0, _
    simp only [named]
    iframe
    ipureintro; constructor <;> word
  wp_for IH2
  wp_if_destruct
  · have Hlt : sint.nat n < ls.length := by word
    obtain ⟨l, Hl⟩ : ∃ l, ls[sint.nat n]? = some l := ⟨_, List.getElem?_eq_getElem Hlt⟩
    obtain ⟨e, He⟩ : ∃ e, es[sint.nat n]? = some e :=
      ⟨_, List.getElem?_eq_getElem (by rw [← Hlen]; exact Hlt)⟩
    have Hbnd : 0 ≤ sint.Z n ∧ sint.Z n < sint.Z v'.Events'.len := ⟨Hn.1, by word⟩
    rw [ite_eq_left Hbnd]
    icases ownSlice_elem_acc (sint.Z n) l v'.Events' DFrac.discard ls Hn.1 Hl $$ Hls
      with ⟨#Hle, -⟩
    ihave #He := Hev $$ %(sint.nat n) %l %e %Hl %He
    ihave He := eventAt_elim $$ He
    icases He with ⟨%keySl, #Htyp, -⟩
    wp_auto
    wp_if_destruct
    · ihave HP := Hok $$ %(sint.nat n) %e %He %‹e.typ = W32 1›
      wp_for_post
      wp_for_post
      wp_apply Hcancel'
      · imodintro; itrivial
      (try wp_auto)
      iapply HΦ
      iright
      isplitr
      · ipureintro; rfl
      iexact HP
    (try wp_auto)
    wp_for_post
    iframe
    iexists n + W64 1, l
    simp only [named]
    iframe
    ipureintro; constructor <;> word
  (try wp_auto)
  wp_for_post
  iframe
  iexists rcv ++ [v'], v'
  simp only [named]
  iframe
  iexact Hse'

/-- Instantiate the same loop with the full range-watch guarantee. -/
theorem waitWatch_of_range (wt : GoInterfaceOk) (pfx key : GoString) (rev : w64)
    (hp : pfx <+: key ∧ 0 ≤ sint.Z rev ∧ key.length ≤ 2 ^ 30) :
    isEtcdRangeWatcher (GF := GF) wt pfx ⊢ waitWatch wt key rev
      iprop(∃ r : w64, etcdReached r ∗ etcdAbsent pfx key r ∗ ⌜sint.Z rev ≤ sint.Z r⌝) := by
  unfold isEtcdRangeWatcher waitWatch
  iintro #HW !> %ctx %cs %sl %Φ !> ⟨#Hctx, #Hmd, #Hopts⟩ HΦ
  ihave #HWa := HW $$ %ctx %cs %key %sl %([withRevM rev] : List (OpFull → OpFull)) %rev
  obtain ⟨Hw1, Hw2, Hw3, Hw4⟩ := keyWatch_opts key rev
  iapply HWa $$ [] [HΦ]
  · iframe Hctx Hmd Hopts
    ipureintro
    refine ⟨Hw1, Hw2, hp.2.1, ?_, watchSizeOk_keyWatch rev hp.2.2⟩
    rw [Hw3, Hw4]; exact keyRangeUnder_key pfx key hp.1
  inext
  iintro %ch %γw ⟨#Hch, Hcons, -⟩
  iapply HΦ
  iexists rangeWatchElem γw pfx (opWatchModel key [withRevM rev]) rev
  iframe Hch Hcons
  iintro !> %i %v HP
  iunfold rangeWatchElem at HP
  icases HP with ⟨%r, %c, %c', #Hevs, -, -, -, -, #Hok, #Hse, -⟩
  iunfold waitEvent
  iexists r.events
  iframe Hevs Hse
  iintro !> %j %e %He %Hd
  iunfold rangeWatchRespOk at Hok
  icases Hok with ⟨-, #Hok⟩
  ihave #Hok' := Hok $$ %j %e %He
  iunfold rangeWatchEvOk at Hok'
  icases Hok' with ⟨%Hke, #Hreach, #Habs, -⟩
  ihave ⟨#Habs', -⟩ := Habs $$ %Hd
  have Hek : e.key = key := by
    have := Hke.1; rw [Hw3, Hw4] at this; simpa [inRange] using this
  iexists e.rev
  rw [← Hek]
  iframe Hreach Habs'
  ipureintro; exact Hke.2.1

theorem waitDelete.wp_proof (wp_WithRev : WithRev.spec (GF := GF) (hG := hG))
    (wp_Err : WatchResponse.Err.spec (GF := GF) (hG := hG)) :
    waitDelete.spec (GF := GF) (hG := hG) := by
  intro ctx cs client pfx key rev
  iintro %Φ ⟨#Hpkg, #Hcl, #Hctx, #HctxC, %Hp⟩ HΦ
  iunfold isEtcdMutexClient at Hcl
  icases Hcl with ⟨%kv, %wt, %cctx, %ccs, -, #Hwf, -, -, -, -, -, -, #HW⟩
  ihave #Hww := waitWatch_of_range wt pfx key rev Hp $$ HW
  iapply (waitDelete.wp_proof_onWatch wp_WithRev wp_Err ctx cs client wt key rev
    iprop(∃ r : w64, etcdReached r ∗ etcdAbsent pfx key r ∗ ⌜sint.Z rev ≤ sint.Z r⌝)) $$ [] HΦ
  iframe #

end proof

end concurrency
end EtcdGrove
end Perennial
