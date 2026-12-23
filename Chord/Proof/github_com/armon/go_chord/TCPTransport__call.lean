/- Lean-first (no Rocq counterpart).

The proof of `TCPTransport.call.spec`: a pooled connection (`getConn`); two one-slot channels as
futures (Perennial's `Future` idiom: one promise each, the reply on `respChan`, a non-nil error on
`errChan`); the goroutine writes the request's frame (`writeFrame`: `reqProto` holds of the
connection's requests and this one), reads one frame (`readFrame`), pairs it with the request
(`reply_pairs`: the connection's replies so far answered its requests so far, one each), returns the
connection to the pool with one more request and reply, and fulfills the reply's promise; on an error
it closes the connection and fulfills the error's. The caller's `select` takes the first of the
timeout, the error and the reply; the goroutine may outlive it (its sends never block: one slot each,
one send each).
-/
module

public import Chord.Spec.github_com.armon.go_chord.TCPTransport__call
public import Chord.Spec.github_com.armon.go_chord.TCPTransport__getConn
public import Chord.Spec.github_com.armon.go_chord.TCPTransport__returnConn
public import Chord.Spec.github_com.armon.go_chord.writeFrame
public import Chord.Spec.github_com.armon.go_chord.readFrame
public import Chord.Proof.github_com.armon.go_chord.NetErr
public import Perennial.Spec.fmt.Errorf
public import Perennial.Spec.time.After
public import Perennial.Golang.Theory.Chan.Idioms.Future
public import Net.Spec.net.EmbeddedConn__Close
import all Chord.Proof.github_com.armon.go_chord.Api

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.Std Iris.ProofMode Net

namespace github_com.armon.go_chord

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.Assumptions]
variable [π : NetProtoGS]

theorem TCPTransport.call.wp_proof [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (wp_After : time.After.spec (GF := GF) (hG := hG))
    (wp_Errorf : fmt.Errorf.spec (GF := GF) (hG := hG))
    (wp_Close : net.conn.Close.spec (GF := GF) (hG := hG))
    (wp_getConn : TCPTransport.getConn.spec (GF := GF) (hG := hG))
    (wp_returnConn : TCPTransport.returnConn.spec (GF := GF) (hG := hG))
    (wp_writeFrame : writeFrame.spec (GF := GF) (hG := hG))
    (wp_readFrame : readFrame.spec (GF := GF) (hG := hG)) :
    TCPTransport.call.spec (GF := GF) (hG := hG) := by
  intro ok t host req rq hrq
  wp_start as ⟨#Hout, #Haddr, #Hreq⟩
  ihave #Hout' : isTCPOut ok t $$ [Hout]
  · iexact Hout
  iunfold isTCPOut at Hout'
  icases Hout' with ⟨%sock, %tmo, %mi, #Hsock, #Htmo, #Hmi, #Hshut, #Hmu, #Hnet, %Hsmall⟩
  ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  ihave #Htime : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_getConn ok t host $$ [] as %o %err ⟨#Hok, Hc⟩
  · iframe Hout Haddr
  icases Hc with (%Hne | ⟨%He, Hpc⟩)
  · cases err with
    | nil => exact absurd rfl Hne
    | ok i =>
    wp_auto
    iapply HΦ
    iframe Hok
    ileft; ipureintro; exact Hne
  subst He
  wp_auto
  wp_apply (chan.wp_make2 (V := GoSlice) (W64 1))
  · ipureintro; exact ⟨by decide, by decide⟩
  iintro %rc %γr ⟨#Hrcc, %Hrcap, Hro⟩
  simp only [show ¬ (W64 1 = W64 0) by decide, ↓reduceIte]
  imod start_future rc γr _ (Or.inr rfl) $$ Hrcc Hro with ⟨%γf, #Hfut, Haw⟩
  imod future_alloc_promise γf rc
      (fun sl : GoSlice => iprop(∃ r : Rep, sl ↦* encRep r ∗
        ⌜repFor ok rq r ∧ (encRep r).length ≤ frameMax⌝)) [] $$ Hfut Haw with ⟨Hfl, Haw⟩
  (try wp_auto)
  wp_apply (chan.wp_make2 (V := GoInterface) (W64 1))
  · ipureintro; exact ⟨by decide, by decide⟩
  iintro %ec %γe ⟨#Hecc, %Hecap, Heo⟩
  simp only [show ¬ (W64 1 = W64 0) by decide, ↓reduceIte]
  imod start_future ec γe _ (Or.inr rfl) $$ Hecc Heo with ⟨%γg, #Hfut2, Haw2⟩
  imod future_alloc_promise γg ec
      (fun e : GoInterface => iprop(⌜e ≠ interface.nil⌝ ∗ errOk e)) [] $$ Hfut2 Haw2
    with ⟨Hfl2, Haw2⟩
  wp_auto_lc 3
  ipersist req
  ipersist t
  ipersist out
  ipersist respChan
  ipersist errChan
  -- the exchange's goroutine
  wp_apply wp_fork $$ [Hpc Hfl Hfl2]
  · iunfold pooledConn at Hpc
    icases Hpc with ⟨%cs, %used, %cn, %la, %ra, %qs, %rs, Ho, #Hc, Hsend, Hrecv, %Hqr⟩
    obtain ⟨hlen, hqs, hrs⟩ := Hqr
    ihave #Hpoll := net.connAt_poll _ _ _ _ _ _ $$ Hc
    ihave #Hio := net.connAt_io _ _ _ _ _ _ $$ Hc
    ihave #Heofv := io.eof_of_init $$ Hio
    iunfold errors.newVar at Heofv
    icases Heofv with ⟨%xe, #Heof, -, -⟩
    ihave ⟨%xd, #Hed⟩ := internal.poll.errDeadlineExceeded_of_pkgInit $$ Hpoll
    ihave #Hconn : net.isConn (GF := GF)
        (interface.mkOk (go.GoType.PointerType net.TCPConn.ty) #cs) cn false host $$ []
    · iunfold net.isConn
      iexists cs, la, ra
      iframe Hc
      ipureintro; rfl
    wp_auto
    wp_apply wp_writeFrame _ cn false host (reqProto ok) (frames (qs.map encReq)) req (encReq rq)
        DFrac.discard _ $$ [Hsend] as %werr ⟨%w, -, Hsend, #Hwok, %Hw⟩
    · iframe Hconn Hreq Hed Hsend
      imodintro
      iintro %hb
      unfold reqProto
      ipureintro
      refine ⟨qs ++ [rq], ?_, ?_⟩
      · simp [List.map_append, frames_append, frames_cons, frames_nil]
      · intro q hq
        rcases List.mem_append.1 hq with hq | hq
        · exact hqs q hq
        · simp only [List.mem_singleton] at hq; subst hq; exact ⟨hrq, hb⟩
    obtain ⟨-, hwn⟩ := Hw
    ihave #Hci := sendTok_connIs $$ Hsend
    cases werr
    rotate_left
    · -- written: read the reply's frame
      obtain ⟨rfl, hfm⟩ := hwn rfl
      wp_auto
      ihave HrL := recvTok_L (Gg := hG.goose_globalGS) _ _ _ _ $$ Hrecv
      wp_apply wp_readFrame _ cn false host (repProto ok) (frames (rs.map encRep)) _ _ $$ [HrL]
        as %b %rerr ⟨%got, HrL, #Hrok, Hres⟩
      · iframe Hconn Heof Hed HrL
      icases Hres with (%Hne | ⟨%bd, %Hbd, Hb⟩)
      · -- the read failed: close, and the error
        cases rerr with
        | nil => exact absurd rfl Hne
        | ok i =>
        (try wp_auto)
        wp_apply wp_Close cs cn false host la ra (fun _ => iprop(True)) $$ [] as %errc -
        · iframe Hc
          iapply close_true cn false $$ Hci
        (try wp_auto)
        wp_apply (wp_future_fulfill γg ec _) $$ [Hfl2]
        · iframe Hfut2
          iunfold Fulfilled
          iexists _
          iframe Hfl2
          iframe Hrok
          ipureintro; exact Hne
        (try wp_auto)
        itrivial
      obtain ⟨rfl, rfl, hbd⟩ := Hbd
      wp_auto_lc 1
      ihave HrT := recvTokL_later (Gg := hG.goose_globalGS) cn false _ _ $$ HrL
      imod lc_fupd_elim_later (E := ⊤) $$ Hlc1 HrT with Hrecv
      have hqb : ∀ x ∈ qs ++ [rq], (encReq x).length ≤ frameMax := by
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact (hqs x hx).2
        · simp only [List.mem_singleton] at hx; subst hx; exact hfm
      have hsq : frames (List.map encReq qs) ++ frame (encReq rq) =
          frames (List.map encReq (qs ++ [rq])) := by
        simp [List.map_append, frames_append, frames_cons, frames_nil]
      rw [hsq]
      icases reply_pairs ok cn qs rq rs bd hlen hqb hrs hbd $$ [Hsend Hrecv]
        with ⟨Hsend, Hrecv, %Hr⟩
      · iframe Hsend Hrecv
      obtain ⟨r, rfl, hrf, hrl⟩ := Hr
      have hsr : frames (List.map encRep rs) ++ frame (encRep r) =
          frames (List.map encRep (rs ++ [r])) := by
        simp [List.map_append, frames_append, frames_cons, frames_nil]
      rw [hsr]
      wp_apply wp_returnConn ok t host o $$ [Ho Hsend Hrecv]
      · iframe Hout
        iunfold pooledConn
        iexists cs, used, cn, la, ra, qs ++ [rq], rs ++ [r]
        iframe Ho Hc Hsend Hrecv
        ipureintro
        refine ⟨by simp [hlen], ?_, ?_⟩
        · intro q hq
          rcases List.mem_append.1 hq with hq | hq
          · exact hqs q hq
          · simp only [List.mem_singleton] at hq; subst hq; exact ⟨hrq, hfm⟩
        · intro x hx
          rcases List.mem_append.1 hx with hx | hx
          · exact hrs x hx
          · simp only [List.mem_singleton] at hx; subst hx; exact hrl
      (try wp_auto)
      wp_apply (wp_future_fulfill γf rc _) $$ [Hfl Hb]
      · iframe Hfut
        iunfold Fulfilled
        iexists _
        iframe Hfl
        iexists r
        iframe Hb
        ipureintro; exact ⟨hrf, hrl⟩
      (try wp_auto)
      itrivial
    -- the write failed: close, and the error
    (try wp_auto)
    wp_apply wp_Close cs cn false host la ra (fun _ => iprop(True)) $$ [] as %errc -
    · iframe Hc
      iapply close_true cn false $$ Hci
    (try wp_auto)
    wp_apply (wp_future_fulfill γg ec _) $$ [Hfl2]
    · iframe Hfut2
      iunfold Fulfilled
      iexists _
      iframe Hfl2
      iframe Hwok
      ipureintro; intro h; cases h
    (try wp_auto)
    itrivial
  (try wp_auto)
  wp_apply (time.After.spec_pkgInit wp_After _) as %tch %γa #Htch
  (try wp_auto)
  wp_apply_core chan.wp_select_blocking
  iapply BigAndL.bigAndL_cons.2
  isplit
  · -- the timeout
    simp only [chan.blockingClausePre]
    iexists time.Time, inferInstance, inferInstance, inferInstance, inferInstance, tch, γa
    isplitr
    · ipureintro; rfl
    isplitr
    · iapply is_bag_is_chan $$ Htch
    iapply bag_recv_au $$ [$Hlc1 $Hlc2] Htch
    inext
    iintro %tv -
    wp_auto
    wp_apply (wp_Errorf _ slice.nil [] (DFrac.own 1)) as %e ⟨-, %s, -, He⟩
    · iframe
      isplitl
      · iapply ownSlice_nil
      · iapply fmt.argsOk_of_argsWf; intro ii h; cases h
    (try wp_auto)
    iapply HΦ
    ihave Hok := errorfErr_errOk _ _ _ _ $$ He
    iframe Hok
    ileft; ipureintro; intro h; cases h
  iapply BigAndL.bigAndL_cons.2
  isplit
  · -- the goroutine's error
    simp only [chan.blockingClausePre]
    iexists GoInterface, inferInstance, inferInstance, inferInstance, inferInstance, ec, γg.chanName
    isplitr
    · ipureintro; rfl
    isplitr
    · ihave #Hfc := Hfut2
      iunfold isFuture at Hfc
      icases Hfc with ⟨#Hch, -⟩
      iexact Hch
    iapply future_await_au γg ec _ _ $$ Hfut2 [$Hlc1 $Hlc2 $Hlc3 $Haw2]
    inext
    iintro %v %P %pre %post %Hpp Hres -
    obtain rfl : P = (fun e : GoInterface => iprop(⌜e ≠ interface.nil⌝ ∗ errOk e)) := by
      rcases pre with _ | ⟨a, pre⟩
      · simp only [List.nil_append, List.cons.injEq] at Hpp; exact Hpp.1.symm
      · simp at Hpp
    icases Hres with ⟨%Hne, #Heok⟩
    wp_auto
    iapply HΦ
    iframe Heok
    ileft; ipureintro; exact Hne
  iapply BigAndL.bigAndL_cons.2
  isplit
  · -- the reply
    simp only [chan.blockingClausePre]
    iexists GoSlice, inferInstance, inferInstance, inferInstance, inferInstance, rc, γf.chanName
    isplitr
    · ipureintro; rfl
    isplitr
    · ihave #Hfc := Hfut
      iunfold isFuture at Hfc
      icases Hfc with ⟨#Hch, -⟩
      iexact Hch
    iapply future_await_au γf rc _ _ $$ Hfut [$Hlc1 $Hlc2 $Hlc3 $Haw]
    inext
    iintro %v %P %pre %post %Hpp Hres -
    obtain rfl : P = (fun sl : GoSlice => iprop(∃ r : Rep, sl ↦* encRep r ∗
        ⌜repFor ok rq r ∧ (encRep r).length ≤ frameMax⌝)) := by
      rcases pre with _ | ⟨a, pre⟩
      · simp only [List.nil_append, List.cons.injEq] at Hpp; exact Hpp.1.symm
      · simp at Hpp
    wp_auto
    iapply HΦ
    isplitr
    · iapply errOk_nil
    iright
    isplitr
    · ipureintro; rfl
    iexact Hres
  iapply BigAndL.bigAndL_nil.2
  itrivial

end proof

end github_com.armon.go_chord

end Perennial
