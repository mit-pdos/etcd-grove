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

/-- A prefix of pointers with ids. -/
theorem vnodeId_take (ps : List Loc) (ids : List (List w8)) (n : Nat) :
    ([∗list] p; i ∈ ps; ids, vnodeId (GF := GF) p i) ⊢
      [∗list] p; i ∈ ps.take n; ids.take n, vnodeId (GF := GF) p i := by
  induction ps generalizing ids n with
  | nil =>
    iintro H
    ihave %Hl := BigSepL2.bigSepL2_length $$ H
    cases ids with
    | nil => simp; iapply BigSepL2.bigSepL2_nil.2; iempintro
    | cons _ _ => simp at Hl
  | cons p ps ih =>
    cases ids with
    | nil => iintro H; ihave %Hl := BigSepL2.bigSepL2_length $$ H; simp at Hl
    | cons i ids =>
      cases n with
      | zero => iintro -; simp; iapply BigSepL2.bigSepL2_nil.2; iempintro
      | succ n =>
        iintro H
        icases BigSepL2.bigSepL2_cons.1 $$ H with ⟨Hp, Hr⟩
        simp only [List.take_succ_cons]
        iapply BigSepL2.bigSepL2_cons.2
        iframe Hp
        iapply ih $$ Hr

/-- The ids of vnodes read as `vnodeIs` are the ids `vnodeId` gives the same pointers. -/
theorem vnodeIs_vnodeId_ids (ps : List Loc) (vs : List (Option VnodeV)) (ids : List (List w8))
    (h : ∀ o ∈ vs, o.isSome) :
    ([∗list] p; o ∈ ps; vs, vnodeIs (GF := GF) o p) ∗ ([∗list] p; i ∈ ps; ids, vnodeId (GF := GF) p i) ⊢
      ⌜(vs.filterMap _root_.id).map (·.id) = ids⌝ := by
  induction ps generalizing vs ids with
  | nil =>
    iintro ⟨H1, H2⟩
    ihave %Hl1 := BigSepL2.bigSepL2_length $$ H1
    ihave %Hl2 := BigSepL2.bigSepL2_length $$ H2
    ipureintro
    cases vs <;> cases ids <;> simp_all
  | cons p ps ih =>
    iintro ⟨H1, H2⟩
    cases vs with
    | nil => ihave %Hl1 := BigSepL2.bigSepL2_length $$ H1; simp at Hl1
    | cons o vs =>
    cases ids with
    | nil => ihave %Hl2 := BigSepL2.bigSepL2_length $$ H2; simp at Hl2
    | cons i ids =>
    icases BigSepL2.bigSepL2_cons.1 $$ H1 with ⟨Hp1, Hr1⟩
    icases BigSepL2.bigSepL2_cons.1 $$ H2 with ⟨Hp2, Hr2⟩
    ihave %Hr := ih vs ids (fun x hx => h x (by simp [hx])) $$ [Hr1 Hr2]
    · iframe Hr1 Hr2
    cases o with
    | none => exact absurd (h none (by simp)) (by simp)
    | some v =>
    unfold vnodeIs vnodeId
    icases Hp1 with ⟨%vv1, -, Hq1, Hi1⟩
    icases Hp2 with ⟨%vv2, Hq2, Hi2⟩
    icombine Hq1 Hq2 gives %Heq
    subst Heq
    ihave %Hid := ownSlice_agree _ _ _ _ _ $$ Hi1 Hi2
    ipureintro
    simp only [List.filterMap_cons, _root_.id, List.map_cons, Hr, Hid]

theorem TCPTransport.handleConn.wp_proof
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_Lock : sync.rwmutex.RWMutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.rwmutex.RWMutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_RLock : sync.rwmutex.RWMutex.RLock.spec (GF := GF) (hG := hG))
    (wp_RUnlock : sync.rwmutex.RWMutex.RUnlock.spec (GF := GF) (hG := hG))
    (wp_Close : net.conn.Close.spec (GF := GF) (hG := hG))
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
  icases Hout' with ⟨%sock, %tmo, %mi, -, -, -, #Hshut, -, #Hnet, %Hsmall⟩
  ihave %Hfew := chordNet_few ok $$ Hnet
  obtain ⟨Lok, hLlen, hLok⟩ := Hfew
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
  wp_apply (lc := 1) wp_readFrame _ cn true a (reqProto ok) (frames (qs.map encReq)) _ _ $$ [HrL]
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
  -- a frame `bd`: the next request the dialer wrote
  obtain ⟨rfl, rfl, hbdl⟩ := Hbd
  ihave Hrecv := recvTokL_later $$ HrL
  imod (lc_fupd_elim_later (PROP := IProp GF) (E := ⊤)) $$ Hlc1 Hrecv with Hrecv
  icases server_read ok cn qs bd hqb hbdl $$ Hrecv with ⟨Hrecv, %q, %Hq, #Hlb⟩
  obtain ⟨rfl, hqok, hql⟩ := Hq
  ipersist Hb
  (try wp_auto)
  wp_apply wp_newDecoder b (encReq q) as %d Hd
  · iframe Hb
  rw [encReq_tag_args]
  wp_apply wp_getInt d q.tag q.args $$ [Hd] as Hd
  · iframe Hd
  (try wp_auto)
  -- the switch: a reply to `q` in `resp`, or (a `tcpNotifyReq` to nil) a return
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun v => iprop(
      (⌜v = executeVal⌝ ∗ threadTok ∗ ∃ (sl : GoSlice) (r : Rep), resp_ptr ↦ sl ∗
        sl ↦* encRep r ∗ ⌜repFor ok q r⌝) ∨
      (⌜v = returnVal #()⌝ ∗ threadTok)))) $$ [Htok resp d Hd]
  · ihave Hn0 : slice.nil ↦* ([] : List w8) $$ []
    · iapply ownSlice_nil
    ihave Hc0 : ownSliceCap w8 slice.nil (DFrac.own 1) $$ []
    · iapply ownSliceCap_nil
    cases q with
    | ping vn =>
      have hvn : optOk ok vn := hqok vn (by simp [Req.vnodes])
      ihave Hd : decAt d (encVnode vn ++ []) $$ [Hd]
      · simp only [Req.args, List.append_nil]; iexact Hd
      simp only [Req.tag]
      (try wp_auto)
      wp_apply wp_getVnode d vn [] (by have := frameMax_lt; simp [encReq, Req.args] at hql ⊢; omega)
        $$ [Hd] as %p ⟨Hd, #Hp⟩
      · iframe Hd
      (try wp_auto)
      wp_apply wp_done d [] $$ [Hd] as Hd
      · iframe Hd
      (try wp_auto)
      ihave #Hpo := vnodeIs_opt ok vn p hvn $$ Hp
      wp_apply wp_lookup ok t p $$ [Htok] as %obj %bb ⟨Htok, Hlk⟩
      · iframe Hin Hpo Htok
        ipureintro; exact Hsmall
      wp_bind (If _ _ _)
      iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ ∃ (sl : GoSlice) (e : Option GoString),
          resp_ptr ↦ sl ∗ sl ↦* encRep (.bool bb e)))) $$ [resp Hn0 Hc0 ok vn]
      · cases bb
        · (try wp_auto)
          wp_apply wp_putBool slice.nil [] false (by simp) $$ [Hn0 Hc0] as %b1 ⟨Hb1, Hc1⟩
          · iframe Hn0 Hc0
          wp_apply wp_notFound ok p as %err ⟨%hne, #Herr⟩
          · iframe Hpo; ipureintro; exact Hsmall
          wp_apply wp_putError b1 ([] ++ u64Le (W64 0)) err
              (by simp [u64Le_length]) $$ [Hb1 Hc1 Herr]
            as %b2 ⟨%e, Hb2, Hc2, -⟩
          · iframe Hb1 Hc1 Herr
          (try wp_auto)
          iframe
          isplitr
          · ipureintro; rfl
          iexists e
          simp only [encRep, List.nil_append, Bool.false_eq_true, ↓reduceIte, if_true]
          iexact Hb2
        · (try wp_auto)
          wp_apply wp_putBool slice.nil [] true (by simp) $$ [Hn0 Hc0] as %b1 ⟨Hb1, Hc1⟩
          · iframe Hn0 Hc0
          wp_apply wp_putError b1 ([] ++ u64Le (W64 1)) interface.nil
              (by simp [u64Le_length]) $$ [Hb1 Hc1]
            as %b2 ⟨%e, Hb2, Hc2, -⟩
          · iframe Hb1 Hc1; iapply errOk_nil
          (try wp_auto)
          iframe
          isplitr
          · ipureintro; rfl
          iexists e
          simp only [encRep, List.nil_append, Bool.false_eq_true, ↓reduceIte, if_true]
          iexact Hb2
      iintro %v ⟨%hv, %sl, %e, resp, Hsl⟩
      subst hv
      (try wp_auto)
      ileft
      iframe
      isplit <;> ipureintro <;> simp [repFor]
    | list h =>
      ihave Hd : decAt d (lp h ++ []) $$ [Hd]
      · simp only [Req.args, List.append_nil]; iexact Hd
      simp only [Req.tag]
      (try wp_auto)
      wp_apply wp_getString d h [] (by have := frameMax_lt; simp [encReq, lp] at hql ⊢; omega)
        $$ [Hd] as Hd
      · iframe Hd
      (try wp_auto)
      wp_apply +noauto wp_done d [] $$ [Hd] as Hd
      · iframe Hd
      wp_auto_lc 2
      imod threadPool.borrow_lc tcpPoolN γp _ ⊤ (fun _ _ => CoPset.mem_full) $$ [$Hlc1 $Hpool $Htok]
        with ⟨Hown, Hloan⟩
      wp_apply (sync.RWMutex.wp_RLock_of wp_RLock _ _) $$ [$Hown] as ⟨Hrl, HP⟩
      imod lc_fupd_elim_later (E := ⊤) $$ Hlc2 HP with HP
      iunfold tcpLockP at HP
      icases HP with ⟨%mv, %iv, Hm, Hh, #He, %Hkeys⟩
      (try wp_auto)
      wp_apply (wp_map_len_lt (K := GoString) (V := Loc) lm mv _) $$ [Hm] as ⟨Hm, %Hsz⟩
      · iexact Hm
      wp_apply (wp_slice_make3 (V := Loc) (W64 0) (W64 (GMap.size mv)) (by word)) as %sl0 ⟨Hsl0, Hcap0, -⟩
      ihave Hcap0 := ownSliceCapZero_ownSliceCap $$ Hcap0
      (try wp_auto)
      wp_func_lits
      wp_bind (App (App (Val (map.forRange _ _)) _) _)
      iapply (wp_map_for_range (K := GoString) (V := Loc) (fun _ (i : Int) => iprop(
          ∃ (rs : GoSlice) (ps : List Loc), res_ptr ↦ rs ∗ rs ↦* ps ∗ ownSliceCap Loc rs (DFrac.own 1) ∗
            (∃ x : Loc, v_ptr ↦ x) ∗ ⌜(ps.length : Int) = i⌝ ∗ [∗list] p ∈ ps, vnodePtr ok p))
          _ _ _ lm mv _) $$ Hm
      iintro %keys %Hkeys
      obtain ⟨hkm, hklen, hknd⟩ := Hkeys
      have hfew : GMap.size mv ≤ Lok.length := by
        rw [← hklen]
        exact keys_few ok keys Lok hknd (fun k hk => Hkeys k ((hkm k).1 hk)) hLok
      isplitl [res Hsl0 Hcap0 v]
      · iexists sl0, []
        iframe res Hcap0
        isplitl [Hsl0]
        · simp only [List.replicate_zero]; iexact Hsl0
        isplitl [v]
        · iexists _; iexact v
        isplitl
        · ipureintro; rfl
        iapply BigSepL.bigSepL_nil.2; iempintro
      isplitr
      · iintro !> %i %key %rpc %hk ⟨%rs, %ps, res, Hrs, Hrc, ⟨%x, v⟩, %hpl, #Hps⟩
        ihave #Hrpc := (BigSepM.bigSepM_lookup (Φ := fun _ rpc => rpcEntry (GF := GF) (isVnodeCore ok) rpc)
          hk.2) $$ He
        iunfold rpcEntry at Hrpc
        icases Hrpc with ⟨%lv, #Hrpc, #Hlv⟩
        ihave #Hlv' : (∃ r : Loc, (∃ γ : GName, vnLocalG ok r lv γ) ∗ isRingShared ok r : IProp GF) $$ []
        · unfold isVnodeCore vnLocal; iexact Hlv
        icases Hlv' with ⟨%r, ⟨%γ, #Hloc⟩, -⟩
        iunfold vnLocalG at Hloc
        icases Hloc with ⟨#Hvp, -, -⟩
        iStructNamed Hrpc
        (try wp_auto)
        wp_apply wp_slice_literal (V := Loc) [lv.[localVnode, go!"Vnode"]]
        isplitr
        · ipureintro; rfl
        iintro %lsl ⟨Hlsl, -⟩
        wp_apply (wp_slice_append (V := Loc) rs ps _ [lv.[localVnode, go!"Vnode"]] (DFrac.own 1))
          $$ [Hrs Hrc Hlsl] as %rs' ⟨Hrs, Hrc, -⟩
        · iframe Hrs Hrc Hlsl
        (try wp_auto)
        iunfold forMapPostcondition
        iright; ileft
        isplitr
        · ipureintro; rfl
        iexists rs', ps ++ [lv.[localVnode, go!"Vnode"]]
        iframe
        isplitl
        · ipureintro; simp [hpl]
        iapply BigSepL.bigSepL_snoc.2
        iframe Hps Hvp
      iintro ⟨%rs, %ps, res, Hrs, Hrc, -, %hpl, #Hps⟩ Hm
      (try wp_auto)
      wp_apply +noauto (sync.RWMutex.wp_RUnlock_of wp_RUnlock _ _) $$ [Hrl Hh Hm] as Hown
      · iframe Hrl
        inext
        iunfold tcpLockP
        iexists mv, iv
        iframe Hh Hm He; ipureintro; exact Hkeys
      iapply fupd_wp
      imod threadPool.giveBack tcpPoolN γp _ ⊤ (fun _ _ => CoPset.mem_full) $$ [Hpool Hloan Hown]
        with Htok
      · iframe Hpool Hloan Hown
      imodintro
      (try wp_auto)
      wp_apply wp_trimSlice rs ps (DFrac.own 1) $$ [Hrs] as %tsl ⟨%k', Htsl, -⟩
      · iframe Hrs
      ihave #Htk := bigSepL_take_of _ ps k' $$ Hps
      icases ptrs_is ok (ps.take k') $$ Htk with ⟨%vs, #Hvs, %hvs⟩
      have hv := encVnodes_small ok Hsmall vs (fun o h => someOk_optOk (hvs.1 o h))
      have hl : vs.length ≤ 2 ^ 32 := by
        rw [hvs.2]; simp only [List.length_take]; omega
      have hm : vs.length * vnMax ≤ 2 ^ 32 * vnMax := Nat.mul_le_mul_right _ hl
      wp_apply wp_putVnodes slice.nil [] tsl (ps.take k') vs (DFrac.own 1)
        (by simp only [List.nil_append]; unfold vnMax at hv hm; omega)
        $$ [Hn0 Hc0 Htsl] as %b1 ⟨Hb1, Hc1, -⟩
      · iframe Hn0 Hc0 Htsl Hvs
      wp_apply wp_putError b1 ([] ++ encVnodes vs) interface.nil
        (by simp only [List.nil_append]; unfold vnMax at hv hm; omega) $$ [Hb1 Hc1]
        as %b2 ⟨%e, Hb2, Hc2, -⟩
      · iframe Hb1 Hc1; iapply errOk_nil
      (try wp_auto)
      ileft
      iframe
      isplitr
      · ipureintro; rfl
      iexists .vnodes vs e
      simp only [encRep, List.nil_append]
      iframe
      ipureintro; exact hvs.1
    | getPred vn =>
      have hvn : optOk ok vn := hqok vn (by simp [Req.vnodes])
      ihave Hd : decAt d (encVnode vn ++ []) $$ [Hd]
      · simp only [Req.args, List.append_nil]; iexact Hd
      simp only [Req.tag]
      (try wp_auto)
      wp_apply wp_getVnode d vn [] (by have := frameMax_lt; simp [encReq] at hql ⊢; omega)
        $$ [Hd] as %p ⟨Hd, #Hp⟩
      · iframe Hd
      (try wp_auto)
      wp_apply wp_done d [] $$ [Hd] as Hd
      · iframe Hd
      (try wp_auto)
      ihave #Hpo := vnodeIs_opt ok vn p hvn $$ Hp
      wp_apply wp_lookup ok t p $$ [Htok] as %obj %bb ⟨Htok, Hlk⟩
      · iframe Hin Hpo Htok
        ipureintro; exact Hsmall
      wp_bind (If _ _ _)
      iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ ∃ (sl : GoSlice) (o : Option VnodeV)
          (e : Option GoString), resp_ptr ↦ sl ∗ sl ↦* encRep (.vnode o e) ∗ ⌜optOk ok o⌝)))
          $$ [resp Hn0 Hc0 Hlk vn obj]
      · icases Hlk with (%hb | ⟨%hb, %lv, %hobj, #Hlv⟩)
        · subst hb
          (try wp_auto)
          wp_apply wp_putVnode slice.nil [] none null (by simp [encVnode, u64Le_length]) $$ [Hn0 Hc0]
            as %b1 ⟨Hb1, Hc1⟩
          · iframe Hn0 Hc0
            unfold vnodeIs; ipureintro; rfl
          wp_apply wp_notFound ok p as %err ⟨%hne, #Herr⟩
          · iframe Hpo; ipureintro; exact Hsmall
          wp_apply wp_putError b1 ([] ++ encVnode none) err (by simp [encVnode, u64Le_length])
            $$ [Hb1 Hc1 Herr] as %b2 ⟨%e, Hb2, Hc2, -⟩
          · iframe Hb1 Hc1 Herr
          (try wp_auto)
          iframe
          isplitr
          · ipureintro; rfl
          iexists none, e
          simp only [encRep, List.nil_append]
          iframe Hb2
          ipureintro; trivial
        · subst hb hobj
          (try wp_auto)
          wp_apply wp_GetPredecessor ok lv as %np %err ⟨%he, #Hnp⟩
          · iframe Hlv
          subst he
          icases optPtr_is ok np $$ Hnp with ⟨%o, #Ho, %hoo⟩
          have hvo := encVnode_small ok Hsmall o hoo
          (try wp_auto)
          wp_apply wp_putVnode slice.nil [] o np (by simp only [List.nil_append]; unfold vnMax at hvo; omega)
            $$ [Hn0 Hc0] as %b1 ⟨Hb1, Hc1⟩
          · iframe Hn0 Hc0 Ho
          wp_apply wp_putError b1 ([] ++ encVnode o) interface.nil
            (by simp only [List.nil_append]; unfold vnMax at hvo; omega) $$ [Hb1 Hc1]
            as %b2 ⟨%e, Hb2, Hc2, -⟩
          · iframe Hb1 Hc1; iapply errOk_nil
          (try wp_auto)
          iframe
          isplitr
          · ipureintro; rfl
          iexists o, e
          simp only [encRep, List.nil_append]
          iframe Hb2
          ipureintro; exact hoo
      iintro %v ⟨%hv, %sl, %o, %e, resp, Hsl, %hoo⟩
      subst hv
      (try wp_auto)
      ileft
      iframe
      isplit
      · ipureintro; rfl
      ipureintro; exact hoo
    | notify tg sf =>
      have htg : optOk ok tg := hqok tg (by simp [Req.vnodes])
      have hsf : optOk ok sf := hqok sf (by simp [Req.vnodes])
      ihave Hd : decAt d (encVnode tg ++ (encVnode sf ++ [])) $$ [Hd]
      · simp only [Req.args, List.append_nil]; iexact Hd
      simp only [Req.tag]
      (try wp_auto)
      wp_apply wp_getVnode d tg _ (by have := frameMax_lt; simp [encReq] at hql ⊢; omega)
        $$ [Hd] as %p ⟨Hd, #Hp⟩
      · iframe Hd
      (try wp_auto)
      wp_apply wp_getVnode d sf [] (by have := frameMax_lt; simp [encReq] at hql ⊢; omega)
        $$ [Hd] as %ps ⟨Hd, #Hps⟩
      · iframe Hd
      (try wp_auto)
      wp_apply wp_done d [] $$ [Hd] as Hd
      · iframe Hd
      (try wp_auto)
      wp_if_destruct
      · -- a nil target: no reply
        (try wp_auto)
        iright
        iframe
        try (ipureintro; rfl)
      ihave #Hpo := vnodeIs_opt ok tg p htg $$ Hp
      ihave #Hpso := vnodeIs_opt ok sf ps hsf $$ Hps
      wp_apply wp_lookup ok t p $$ [Htok] as %obj %bb ⟨Htok, Hlk⟩
      · iframe Hin Hpo Htok
        ipureintro; exact Hsmall
      wp_bind (If _ _ _)
      iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ ∃ (sl : GoSlice) (vs : List (Option VnodeV))
          (e : Option GoString), resp_ptr ↦ sl ∗ sl ↦* encRep (.vnodes vs e) ∗ ⌜∀ o ∈ vs, optOk ok o⌝)))
          $$ [resp Hn0 Hc0 Hlk target vn obj]
      · ihave Hn1 : slice.nil ↦* ([] : List Loc) $$ []
        · iapply ownSlice_nil
        icases Hlk with (%hb | ⟨%hb, %lv, %hobj, #Hlv⟩)
        · subst hb
          (try wp_auto)
          wp_apply wp_putVnodes slice.nil [] slice.nil [] [] (DFrac.own 1) (by simp [encVnodes, u64Le_length])
            $$ [Hn0 Hc0 Hn1] as %b1 ⟨Hb1, Hc1, -⟩
          · iframe Hn0 Hc0 Hn1
            iapply BigSepL2.bigSepL2_nil.2; iempintro
          wp_apply wp_notFound ok p as %err ⟨%hne, #Herr⟩
          · iframe Hpo; ipureintro; exact Hsmall
          wp_apply wp_putError b1 ([] ++ encVnodes []) err (by simp [encVnodes, u64Le_length])
            $$ [Hb1 Hc1 Herr] as %b2 ⟨%e, Hb2, Hc2, -⟩
          · iframe Hb1 Hc1 Herr
          (try wp_auto)
          iframe
          isplitr
          · ipureintro; rfl
          iexists [], e
          simp only [encRep, List.nil_append]
          iframe Hb2
          ipureintro; intro o h; simp at h
        · subst hb hobj
          (try wp_auto)
          wp_apply wp_Notify ok lv ps as %nsl %err ⟨%he, %nps, Hnsl, %hn8, #Hnps⟩
          · iframe Hlv Hpso
          subst he
          (try wp_auto)
          wp_apply wp_trimSlice nsl nps (DFrac.own 1) $$ [Hnsl] as %tsl ⟨%k, Htsl, %hk⟩
          · iframe Hnsl
          ihave #Htk := bigSepL_take_of _ nps k $$ Hnps
          icases optPtrs_is ok (nps.take k) $$ Htk with ⟨%vs, #Hvs, %hvs⟩
          have hv := encVnodes_small ok Hsmall vs hvs.1
          have hl : vs.length ≤ 8 := by rw [hvs.2]; simp; omega
          have hm : vs.length * vnMax ≤ 8 * vnMax := Nat.mul_le_mul_right _ hl
          wp_apply wp_putVnodes slice.nil [] tsl (nps.take k) vs (DFrac.own 1)
            (by simp only [List.nil_append]; unfold vnMax at hv hm; omega)
            $$ [Hn0 Hc0 Htsl] as %b1 ⟨Hb1, Hc1, -⟩
          · iframe Hn0 Hc0 Htsl Hvs
          wp_apply wp_putError b1 ([] ++ encVnodes vs) interface.nil
            (by simp only [List.nil_append]; unfold vnMax at hv hm; omega) $$ [Hb1 Hc1]
            as %b2 ⟨%e, Hb2, Hc2, -⟩
          · iframe Hb1 Hc1; iapply errOk_nil
          (try wp_auto)
          iframe
          isplitr
          · ipureintro; rfl
          iexists vs, e
          simp only [encRep, List.nil_append]
          iframe Hb2
          ipureintro; exact hvs.1
      iintro %v ⟨%hv, %sl, %vs, %e, resp, Hsl, %hvs⟩
      subst hv
      (try wp_auto)
      ileft
      iframe
      isplit
      · ipureintro; rfl
      ipureintro; exact hvs
    | findSuc tg n k =>
      have htg : optOk ok tg := hqok tg (by simp [Req.vnodes])
      ihave Hd : decAt d (encVnode tg ++ (u64Le n ++ (lp k ++ []))) $$ [Hd]
      · simp only [Req.args, List.append_nil, List.append_assoc]; iexact Hd
      simp only [Req.tag]
      (try wp_auto)
      wp_apply wp_getVnode d tg _ (by have := frameMax_lt; simp [encReq, lp] at hql ⊢; omega)
        $$ [Hd] as %p ⟨Hd, #Hp⟩
      · iframe Hd
      (try wp_auto)
      wp_apply wp_getInt d n _ $$ [Hd] as Hd
      · iframe Hd
      (try wp_auto)
      wp_apply wp_getBytes d k [] (by have := frameMax_lt; simp [encReq, lp] at hql ⊢; omega) $$ [Hd] as %ksl ⟨Hd, Hkey⟩
      · iframe Hd
      (try wp_auto)
      wp_apply wp_done d [] $$ [Hd] as Hd
      · iframe Hd
      (try wp_auto)
      ihave #Hpo := vnodeIs_opt ok tg p htg $$ Hp
      wp_apply wp_lookup ok t p $$ [Htok] as %obj %bb ⟨Htok, Hlk⟩
      · iframe Hin Hpo Htok
        ipureintro; exact Hsmall
      wp_bind (If _ _ _)
      iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ threadTok ∗ ∃ (sl : GoSlice)
          (vs : List (Option VnodeV)) (e : Option GoString), resp_ptr ↦ sl ∗ sl ↦* encRep (.vnodes vs e) ∗
          ⌜(∀ o ∈ vs, someOk ok o) ∧ vs.length ≤ uint.nat n ∧
            ringSorted k ((vs.filterMap _root_.id).map (·.id))⌝)))
          $$ [resp Hn0 Hc0 Hlk Htok Hkey target num key obj]
      · ihave Hn1 : slice.nil ↦* ([] : List Loc) $$ []
        · iapply ownSlice_nil
        icases Hlk with (%hb | ⟨%hb, %lv, %hobj, #Hlv⟩)
        · subst hb
          (try wp_auto)
          wp_apply wp_putVnodes slice.nil [] slice.nil [] [] (DFrac.own 1) (by simp [encVnodes, u64Le_length])
            $$ [Hn0 Hc0 Hn1] as %b1 ⟨Hb1, Hc1, -⟩
          · iframe Hn0 Hc0 Hn1
            iapply BigSepL2.bigSepL2_nil.2; iempintro
          wp_apply wp_notFound ok p as %err ⟨%hne, #Herr⟩
          · iframe Hpo; ipureintro; exact Hsmall
          wp_apply wp_putError b1 ([] ++ encVnodes []) err (by simp [encVnodes, u64Le_length])
            $$ [Hb1 Hc1 Herr] as %b2 ⟨%e, Hb2, Hc2, -⟩
          · iframe Hb1 Hc1 Herr
          (try wp_auto)
          iframe
          isplitr
          · ipureintro; rfl
          iexists [], e
          simp only [encRep, List.nil_append]
          iframe Hb2
          ipureintro; refine ⟨fun o h => by simp at h, ?_⟩; simp [ringSorted]
        · subst hb hobj
          (try wp_auto)
          wp_apply wp_FindSuccessors ok lv n ksl k (DFrac.own 1) $$ [Hkey Htok]
            as %nsl %err ⟨Hkey, Htok, #Herr, Hres⟩
          · iframe Hlv Hkey Htok
          icases Hres with (%hres | ⟨%he, %nps, Hnsl, %hnl, #Hpre⟩)
          · obtain ⟨hne, rfl⟩ := hres
            (try wp_auto)
            wp_apply wp_trimSlice slice.nil [] (DFrac.own 1) $$ [Hn1] as %tsl ⟨%k', Htsl, -⟩
            · iframe Hn1
            ihave Htsl : tsl ↦* ([] : List Loc) $$ [Htsl]
            · simp only [List.take_nil]; iexact Htsl
            wp_apply wp_putVnodes slice.nil [] tsl [] [] (DFrac.own 1) (by simp [encVnodes, u64Le_length])
              $$ [Hn0 Hc0 Htsl] as %b1 ⟨Hb1, Hc1, -⟩
            · iframe Hn0 Hc0 Htsl
              iapply BigSepL2.bigSepL2_nil.2; iempintro
            wp_apply wp_putError b1 ([] ++ encVnodes []) err (by simp [encVnodes, u64Le_length])
              $$ [Hb1 Hc1 Herr] as %b2 ⟨%e, Hb2, Hc2, -⟩
            · iframe Hb1 Hc1 Herr
            (try wp_auto)
            iframe
            isplitr
            · ipureintro; rfl
            iexists [], e
            simp only [encRep, List.nil_append]
            iframe Hb2
            ipureintro; refine ⟨fun o h => by simp at h, ?_⟩; simp [ringSorted]
          · subst he
            iunfold vnPrefix at Hpre
            icases Hpre with ⟨⟨%a, %b, %hab, #Ha⟩, #Hsrt⟩
            obtain ⟨rfl, han, hbn⟩ := hab
            (try wp_auto)
            wp_apply wp_trimSlice nsl (a ++ b) (DFrac.own 1) $$ [Hnsl] as %tsl ⟨%k', Htsl, %hk⟩
            · iframe Hnsl
            ihave Htsl : tsl ↦* a.take k' $$ [Htsl]
            · rw [← take_prefix a b k' hbn hk.1 hk.2.2]; iexact Htsl
            ihave #Htk := bigSepL_take_of _ a k' $$ Ha
            icases ptrs_is ok (a.take k') $$ Htk with ⟨%vs, #Hvs, %hvs⟩
            have hv := encVnodes_small ok Hsmall vs (fun o h => someOk_optOk (hvs.1 o h))
            have hla : vs.length ≤ a.length := by rw [hvs.2]; simp; omega
            have hl : vs.length ≤ 8 := by simp at hnl; omega
            have hn : vs.length ≤ uint.nat n := by
              have := sint_nat_le n; simp at hnl; omega
            have hm : vs.length * vnMax ≤ 8 * vnMax := Nat.mul_le_mul_right _ hl
            wp_apply wp_putVnodes slice.nil [] tsl (a.take k') vs (DFrac.own 1)
              (by simp only [List.nil_append]; unfold vnMax at hv hm; omega)
              $$ [Hn0 Hc0 Htsl] as %b1 ⟨Hb1, Hc1, -⟩
            · iframe Hn0 Hc0 Htsl Hvs
            wp_apply wp_putError b1 ([] ++ encVnodes vs) interface.nil
              (by simp only [List.nil_append]; unfold vnMax at hv hm; omega) $$ [Hb1 Hc1]
              as %b2 ⟨%e, Hb2, Hc2, -⟩
            · iframe Hb1 Hc1; iapply errOk_nil
            (try wp_auto)
            iframe
            isplitr
            · ipureintro; rfl
            have hfl : (a ++ b).filter (fun p => decide (p ≠ null)) = a := by
              rw [List.filter_append, List.filter_eq_self.2 (fun q hq => by simpa using han q hq),
                List.filter_eq_nil_iff.2 (fun q hq => by simpa using hbn q hq), List.append_nil]
            iunfold ptrsSorted at Hsrt
            icases Hsrt with ⟨%ids, %hsrt, #Hids⟩
            have hE : ([∗list] p; i ∈ (a ++ b).filter (fun p => decide (p ≠ null)); ids,
                vnodeId (GF := GF) p i) ⊢ [∗list] p; i ∈ a.take k'; ids.take k', vnodeId (GF := GF) p i := by
              rw [hfl]; exact vnodeId_take a ids k'
            ihave #Hidk := hE $$ Hids
            ihave %Heq := vnodeIs_vnodeId_ids (a.take k') vs (ids.take k')
              (fun o h => by have := hvs.1 o h; cases o <;> simp_all [someOk]) $$ [Hvs Hidk]
            · iframe Hvs Hidk
            iexists vs, e
            simp only [encRep, List.nil_append]
            iframe Hb2
            ipureintro; exact ⟨hvs.1, hn, by rw [Heq]; exact ringSorted_take hsrt k'⟩
      iintro %v ⟨%hv, Htok, %sl, %vs, %e, resp, Hsl, %hvs⟩
      subst hv
      (try wp_auto)
      ileft
      iframe
      isplit
      · ipureintro; rfl
      ipureintro; exact hvs
    | clearPred tg sf =>
      have htg : optOk ok tg := hqok tg (by simp [Req.vnodes])
      have hsf : optOk ok sf := hqok sf (by simp [Req.vnodes])
      ihave Hd : decAt d (encVnode tg ++ (encVnode sf ++ [])) $$ [Hd]
      · simp only [Req.args, List.append_nil]; iexact Hd
      simp only [Req.tag]
      (try wp_auto)
      wp_apply wp_getVnode d tg _ (by have := frameMax_lt; simp [encReq] at hql ⊢; omega)
        $$ [Hd] as %p ⟨Hd, #Hp⟩
      · iframe Hd
      (try wp_auto)
      wp_apply wp_getVnode d sf [] (by have := frameMax_lt; simp [encReq] at hql ⊢; omega)
        $$ [Hd] as %ps ⟨Hd, #Hps⟩
      · iframe Hd
      (try wp_auto)
      wp_apply wp_done d [] $$ [Hd] as Hd
      · iframe Hd
      (try wp_auto)
      ihave #Hpo := vnodeIs_opt ok tg p htg $$ Hp
      ihave #Hpso := vnodeIs_opt ok sf ps hsf $$ Hps
      wp_apply wp_lookup ok t p $$ [Htok] as %obj %bb ⟨Htok, Hlk⟩
      · iframe Hin Hpo Htok
        ipureintro; exact Hsmall
      wp_bind (If _ _ _)
      iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ ∃ (sl : GoSlice)
          (e : Option GoString), resp_ptr ↦ sl ∗ sl ↦* encRep (.none e))))
          $$ [resp Hn0 Hc0 Hlk target vn obj]
      · icases Hlk with (%hb | ⟨%hb, %lv, %hobj, #Hlv⟩)
        · subst hb
          (try wp_auto)
          wp_apply wp_notFound ok p as %err ⟨%hne, #Herr⟩
          · iframe Hpo; ipureintro; exact Hsmall
          wp_apply wp_putError slice.nil [] err (by simp) $$ [Hn0 Hc0 Herr] as %b2 ⟨%e, Hb2, Hc2, -⟩
          · iframe Hn0 Hc0 Herr
          (try wp_auto)
          iframe
          isplitr
          · ipureintro; rfl
          iexists e
          simp only [encRep, List.nil_append]
          iframe Hb2
        · subst hb hobj
          (try wp_auto)
          wp_apply wp_ClearPredecessor ok lv ps
          · iframe Hlv Hpso
          wp_apply wp_putError slice.nil [] interface.nil (by simp) $$ [Hn0 Hc0] as %b2 ⟨%e, Hb2, Hc2, -⟩
          · iframe Hn0 Hc0; iapply errOk_nil
          (try wp_auto)
          iframe
          isplitr
          · ipureintro; rfl
          iexists e
          simp only [encRep, List.nil_append]
          iframe Hb2
      iintro %v ⟨%hv, %sl, %e, resp, Hsl⟩
      subst hv
      (try wp_auto)
      ileft
      iframe
      isplit
      · ipureintro; rfl
      ipureintro; trivial
    | skipSuc tg sf =>
      have htg : optOk ok tg := hqok tg (by simp [Req.vnodes])
      have hsf : optOk ok sf := hqok sf (by simp [Req.vnodes])
      ihave Hd : decAt d (encVnode tg ++ (encVnode sf ++ [])) $$ [Hd]
      · simp only [Req.args, List.append_nil]; iexact Hd
      simp only [Req.tag]
      (try wp_auto)
      wp_apply wp_getVnode d tg _ (by have := frameMax_lt; simp [encReq] at hql ⊢; omega)
        $$ [Hd] as %p ⟨Hd, #Hp⟩
      · iframe Hd
      (try wp_auto)
      wp_apply wp_getVnode d sf [] (by have := frameMax_lt; simp [encReq] at hql ⊢; omega)
        $$ [Hd] as %ps ⟨Hd, #Hps⟩
      · iframe Hd
      (try wp_auto)
      wp_apply wp_done d [] $$ [Hd] as Hd
      · iframe Hd
      (try wp_auto)
      ihave #Hpo := vnodeIs_opt ok tg p htg $$ Hp
      ihave #Hpso := vnodeIs_opt ok sf ps hsf $$ Hps
      wp_apply wp_lookup ok t p $$ [Htok] as %obj %bb ⟨Htok, Hlk⟩
      · iframe Hin Hpo Htok
        ipureintro; exact Hsmall
      wp_bind (If _ _ _)
      iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ ∃ (sl : GoSlice)
          (e : Option GoString), resp_ptr ↦ sl ∗ sl ↦* encRep (.none e))))
          $$ [resp Hn0 Hc0 Hlk target vn obj]
      · icases Hlk with (%hb | ⟨%hb, %lv, %hobj, #Hlv⟩)
        · subst hb
          (try wp_auto)
          wp_apply wp_notFound ok p as %err ⟨%hne, #Herr⟩
          · iframe Hpo; ipureintro; exact Hsmall
          wp_apply wp_putError slice.nil [] err (by simp) $$ [Hn0 Hc0 Herr] as %b2 ⟨%e, Hb2, Hc2, -⟩
          · iframe Hn0 Hc0 Herr
          (try wp_auto)
          iframe
          isplitr
          · ipureintro; rfl
          iexists e
          simp only [encRep, List.nil_append]
          iframe Hb2
        · subst hb hobj
          (try wp_auto)
          wp_apply wp_SkipSuccessor ok lv ps
          · iframe Hlv Hpso
          wp_apply wp_putError slice.nil [] interface.nil (by simp) $$ [Hn0 Hc0] as %b2 ⟨%e, Hb2, Hc2, -⟩
          · iframe Hn0 Hc0; iapply errOk_nil
          (try wp_auto)
          iframe
          isplitr
          · ipureintro; rfl
          iexists e
          simp only [encRep, List.nil_append]
          iframe Hb2
      iintro %v ⟨%hv, %sl, %e, resp, Hsl⟩
      subst hv
      (try wp_auto)
      ileft
      iframe
      isplit
      · ipureintro; rfl
      ipureintro; trivial
  iintro %v Hv
  icases Hv with (⟨%hv, Htok, %sl, %r, resp, Hsl, %hr⟩ | ⟨%hv, Htok⟩)
  · subst hv
    (try wp_auto)
    have hqb' : ∀ x ∈ qs ++ [q], (encReq x).length ≤ frameMax := by
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hqb x hx
      · simp only [List.mem_singleton] at hx; subst hx; exact hql
    wp_apply wp_writeFrame _ cn true a (repProto (Gg := hG.goose_globalGS) ok) (frames (rs.map encRep))
        sl (encRep r) (DFrac.own 1) _ $$ [Hsl Hsend] as %werr ⟨%w, -, Hsend, #Hwok, %Hw⟩
    · iframe Hconn Hsl Hed Hsend
      iapply server_reply ok cn qs q rs r hF hr hqb' hrb $$ Hlb
    obtain ⟨-, hwn⟩ := Hw
    cases werr with
    | ok e =>
      -- the write failed: log it and return
      (try wp_auto)
      wp_apply wp_slice_literal (V := GoInterface) [GoInterface.ok e]
      isplitr
      · ipureintro; rfl
      iintro %esl ⟨Hesl, -⟩
      wp_apply (wp_Printf _ _ [GoInterface.ok e] (DFrac.own 1)) $$ [Hesl] as -
      · iframe Hesl
        iapply (errOk_argsOk_s_method _ (by decide) _) $$ Hwok
      (try wp_auto)
      wp_for_post
      defer_tac
    | nil =>
      obtain ⟨rfl, hfm⟩ := hwn rfl
      (try wp_auto)
      wp_for_post
      iframe
      iexists qs ++ [q], rs ++ [r]
      rw [← encReq_tag_args]
      have e1 : frames ((qs ++ [q]).map encReq) = frames (qs.map encReq) ++ frame (encReq q) := by
        simp [frames_append, frames_cons, frames_nil]
      have e2 : frames ((rs ++ [r]).map encRep) = frames (rs.map encRep) ++ frame (encRep r) := by
        simp [frames_append, frames_cons, frames_nil]
      rw [e1, e2]
      iframe Hsend Hrecv Htok defer
      ipureintro
      refine ⟨List.Forall₂.append hF (List.Forall₂.cons hr List.Forall₂.nil), hqb', ?_⟩
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hrb x hx
      · simp only [List.mem_singleton] at hx; subst hx; exact hfm
  · subst hv
    (try wp_auto)
    wp_for_post
    defer_tac

end proof

end github_com.armon.go_chord

end Perennial
