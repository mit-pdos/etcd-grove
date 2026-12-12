/- Lean-first (no Rocq counterpart).

The proof of `TCPTransport.handleConn.spec`, the server side of the wire: the loop's invariant is
the acceptor's state at a request boundary (it read the requests `qs` and wrote one reply to each,
`List.Forall₂ (repFor ok) qs rs`: `ServerDefs.lean`). Each turn reads a frame (`readFrame`); what it
read is the next request the dialer wrote (`server_read`), which the body decodes whole; the reply
(the local vnode's answer, or `notFound`'s error) answers it, so writing its frame keeps `repProto`
(`server_reply`). The deferred cleanup takes the write lock (the guard of `rwPool`), deletes the
connection from `inbound` and closes it.
-/
module

public import Chord.Spec.github_com.armon.go_chord.TCPTransport__handleConn
public import Chord.Spec.github_com.armon.go_chord.TCPTransport__lookup
public import Chord.Spec.github_com.armon.go_chord.readFrame
public import Chord.Spec.github_com.armon.go_chord.writeFrame
public import Chord.Spec.github_com.armon.go_chord.newDecoder
public import Chord.Spec.github_com.armon.go_chord.decoder__getInt
public import Chord.Spec.github_com.armon.go_chord.decoder__getVnode
public import Chord.Spec.github_com.armon.go_chord.decoder__getString
public import Chord.Spec.github_com.armon.go_chord.decoder__getBytes
public import Chord.Spec.github_com.armon.go_chord.decoder__done
public import Chord.Spec.github_com.armon.go_chord.putBool
public import Chord.Spec.github_com.armon.go_chord.putVnode
public import Chord.Spec.github_com.armon.go_chord.putVnodes
public import Chord.Spec.github_com.armon.go_chord.putError
public import Chord.Spec.github_com.armon.go_chord.trimSlice
public import Chord.Spec.github_com.armon.go_chord.notFound
public import Chord.Spec.github_com.armon.go_chord.localVnode__GetPredecessor
public import Chord.Spec.github_com.armon.go_chord.localVnode__Notify
public import Chord.Spec.github_com.armon.go_chord.localVnode__FindSuccessors
public import Chord.Spec.github_com.armon.go_chord.localVnode__ClearPredecessor
public import Chord.Spec.github_com.armon.go_chord.localVnode__SkipSuccessor
public import Chord.Spec.log.PrintfOk
public import Chord.Proof.github_com.armon.go_chord.ServerDefs
public import Chord.Proof.github_com.armon.go_chord.ClientDefs
public import Chord.Proof.github_com.armon.go_chord.NetErr
public import Perennial.Spec.sync.atomic.LoadInt32
public import Perennial.Spec.sync.RWMutex__Lock
public import Perennial.Spec.sync.RWMutex__Unlock
public import Perennial.Spec.sync.RWMutex__RLock
public import Perennial.Spec.sync.RWMutex__RUnlock
public import Perennial.Proof.sync.RWMutexThreads
public import Net.Spec.net.Conn__Close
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

set_option hygiene false in
/-- The deferred cleanup, at a return: the write lock (`rwPool`'s guard), the connection deleted from
`inbound`, the lock released, the connection closed; then the post (`threadTok`). -/
local macro "defer_tac" : tactic => `(tactic| (
  (try wp_auto)
  wp_apply +noauto (sync.RWMutex.wp_Lock_guard_of wp_Lock _ _) $$ [] as ⟨Hwl, HP⟩
  · iframe Hguard
  wp_auto_lc 1
  imod lc_fupd_elim_later (E := ⊤) $$ Hlc1 HP with HP
  iunfold tcpLockP at HP
  icases HP with ⟨%mv, %iv, Hm, Hi, #He⟩
  wp_apply (wp_mapDelete_underlying (K := Loc) (V := Unit) im iv conn) $$ [Hi] as Hi
  · iexact Hi
  (try wp_auto)
  wp_apply (sync.RWMutex.wp_Unlock_guard_of wp_Unlock _ _) $$ [Hwl Hm Hi He]
  · iframe Hwl
    inext
    iunfold tcpLockP
    iexists mv, GMap.delete conn iv
    iframe Hm Hi He
  (try wp_auto)
  wp_apply wp_Close conn cn true a la ra (fun _ => iprop(True)) $$ [] as %errc -
  · iframe Hc
    iapply close_true cn true $$ Hci
  (try wp_auto)
  iapply HΦ
  iexact Htok))

theorem TCPTransport.handleConn.wp_proof
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_Lock : sync.rwmutex.RWMutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.rwmutex.RWMutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_RLock : sync.rwmutex.RWMutex.RLock.spec (GF := GF) (hG := hG))
    (wp_RUnlock : sync.rwmutex.RWMutex.RUnlock.spec (GF := GF) (hG := hG))
    (wp_Close : net.Conn.Close.spec (GF := GF) (hG := hG))
    (wp_Printf : log.PrintfOk.spec (GF := GF) (hG := hG))
    (wp_readFrame : readFrame.spec (GF := GF) (hG := hG))
    (wp_writeFrame : writeFrame.spec (GF := GF) (hG := hG))
    (wp_newDecoder : newDecoder.spec (GF := GF) (hG := hG))
    (wp_getInt : decoder.getInt.spec (GF := GF) (hG := hG))
    (wp_getVnode : decoder.getVnode.spec (GF := GF) (hG := hG))
    (wp_getString : decoder.getString.spec (GF := GF) (hG := hG))
    (wp_getBytes : decoder.getBytes.spec (GF := GF) (hG := hG))
    (wp_done : decoder.done.spec (GF := GF) (hG := hG))
    (wp_putBool : putBool.spec (GF := GF) (hG := hG))
    (wp_putVnode : putVnode.spec (GF := GF) (hG := hG))
    (wp_putVnodes : putVnodes.spec (GF := GF) (hG := hG))
    (wp_putError : putError.spec (GF := GF) (hG := hG))
    (wp_trimSlice : trimSlice.spec (GF := GF) (hG := hG))
    (wp_notFound : notFound.spec (GF := GF) (hG := hG))
    (wp_lookup : TCPTransport.lookup.spec (GF := GF) (hG := hG))
    (wp_GetPredecessor : localVnode.GetPredecessor.spec (GF := GF) (hG := hG))
    (wp_Notify : localVnode.Notify.spec (GF := GF) (hG := hG))
    (wp_FindSuccessors : localVnode.FindSuccessors.spec (GF := GF) (hG := hG))
    (wp_ClearPredecessor : localVnode.ClearPredecessor.spec (GF := GF) (hG := hG))
    (wp_SkipSuccessor : localVnode.SkipSuccessor.spec (GF := GF) (hG := hG)) :
    TCPTransport.handleConn.spec (GF := GF) (hG := hG) := by
  intro ok t conn cn a la ra
  wp_start as ⟨#Hout, #Hin, #Hc, Hend, Htok⟩
  ihave #Hout' : isTCPOut ok t $$ [Hout]
  · iexact Hout
  iunfold isTCPOut at Hout'
  icases Hout' with ⟨%sock, %tmo, %mi, -, -, -, #Hshut, -, -, %Hsmall⟩
  ihave #Hin' : isTCPIn ok t $$ [Hin]
  · iexact Hin
  iunfold isTCPIn at Hin'
  icases Hin' with ⟨%lm, %im, #Hlm, #Him, #Hrw⟩
  iunfold rwPool at Hrw
  icases Hrw with ⟨#Hguard, %γp, #Hpool⟩
  iunfold connEnd at Hend
  icases Hend with ⟨Hsend, Hrecv⟩
  ihave #Hci := sendTok_connIs $$ Hsend
  ihave #Hpoll := net.connAt_poll _ _ _ _ _ _ $$ Hc
  ihave #Hio := net.connAt_io _ _ _ _ _ _ $$ Hc
  ihave #Heofv := io.eof_of_init $$ Hio
  iunfold errors.newVar at Heofv
  icases Heofv with ⟨%xe, #Heof, -, -⟩
  ihave ⟨%xd, #Hed⟩ := internal.poll.errDeadlineExceeded_of_pkgInit $$ Hpoll
  ihave #Hconn : net.isConn (GF := GF)
      (interface.mkOk (go.GoType.PointerType net.TCPConn.ty) #conn) cn true a $$ []
  · iunfold net.isConn
    iexists conn, la, ra
    iframe Hc
    ipureintro; rfl
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
  · iPkgInit
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  ipersist t
  ipersist conn
  ihave HI : (∃ (qs : List Req) (rs : List Rep),
      "Hsend" ∷ sendTok (Gg := hG.goose_globalGS) cn true (repProto (Gg := hG.goose_globalGS) ok)
        (frames (rs.map encRep)) ∗
      "Hrecv" ∷ recvTok (Gg := hG.goose_globalGS) cn true (reqProto ok) (frames (qs.map encReq)) ∗
      "Htok" ∷ threadTok ∗ "defer" ∷ defer ↦ _ ∗
      "%Hqr" ∷ ⌜List.Forall₂ (repFor ok) qs rs ∧ (∀ q ∈ qs, (encReq q).length ≤ frameMax) ∧
        ∀ r ∈ rs, (encRep r).length ≤ frameMax⌝ : IProp GF) $$ [Hsend Hrecv Htok defer]
  · iexists [], []
    simp only [List.map_nil, frames_nil]
    iframe Hsend Hrecv Htok defer
    ipureintro
    simp
  wp_for HI
  obtain ⟨hF, hqb, hrb⟩ := Hqr
  ihave HrL := recvTok_L (Gg := hG.goose_globalGS) _ _ _ _ $$ Hrecv
  (try rw [if_pos (by simp)])
  (try wp_auto)
  wp_apply wp_readFrame _ cn true a (reqProto ok) (frames (qs.map encReq)) _ _ $$ [HrL]
    as %b %rerr ⟨%got, HrL, #Hrok, Hres⟩
  · iframe Hconn Heof Hed HrL
  icases Hres with (%Hne | ⟨%bd, %Hbd, Hb⟩)
  · -- the read failed: log it (unless shut down or at EOF), and return
    cases rerr with
    | nil => exact absurd rfl Hne
    | ok e =>
    (try wp_auto)
    wp_bind (If _ _ _)
    iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝))) $$ [err]
    · wp_apply wp_LoadInt32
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
      · ihave #Hrok2 := Hrok
        iunfold errOk at Hrok
        icases Hrok with ⟨#HE, %Hm⟩
        wp_bind (App (Val #(methods e.ty go!"Error" e.v)) (Val #()))
        iunfold fmt.stringMethodSpec at HE
        iapply HE
        inext
        iintro %msg
        (try wp_auto)
        wp_if_destruct
        · itrivial
        · wp_apply wp_slice_literal (V := GoInterface) [GoInterface.ok e]
          isplitr
          · ipureintro; rfl
          iintro %esl ⟨Hesl, -⟩
          wp_apply (wp_Printf _ _ [GoInterface.ok e] (DFrac.own 1)) $$ [Hesl] as -
          · iframe Hesl
            iapply (errOk_argsOk_s_method _ (by decide) _) $$ Hrok2
          (try wp_auto)
          ipureintro; rfl
      · itrivial
    iintro %v %hv
    subst hv
    (try wp_auto)
    wp_for_post
    defer_tac
  sorry

end proof

end github_com.armon.go_chord

end Perennial
