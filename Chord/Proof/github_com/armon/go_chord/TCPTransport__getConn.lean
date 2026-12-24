/- Lean-first (no Rocq counterpart).

The proof of `TCPTransport.getConn.spec`: under `poolLock`, an error once shut down, else the
host's last pooled connection popped; a popped one probed (`Read(nil)`, `conn.Read.specLc`: no
byte read, its later credits strip the receive token's later) and returned if the probe succeeds,
closed if not; otherwise a new connection dialed (`DialTimeout`, `dial_chord`: its tokens at the
start, no request and no reply).
-/
module

public import Chord.Spec.github_com.armon.go_chord.TCPTransport__getConn
public import Chord.Spec.github_com.armon.go_chord.TCPTransport__setupConn
public import Chord.Proof.github_com.armon.go_chord.NetErr
public import Perennial.Spec.time.Now
public import Perennial.Spec.fmt.Errorf
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock
public import Perennial.Spec.sync.atomic.LoadInt32
public import Net.Spec.net.EmbeddedConn__Close
public import Net.Spec.net.EmbeddedConn__Read
public import Net.Spec.net.DialTimeout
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

theorem TCPTransport.getConn.wp_proof [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (wp_Now : time.Now.spec (GF := GF) (hG := hG))
    (wp_Errorf : fmt.Errorf.spec (GF := GF) (hG := hG))
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_ReadLc : net.conn.Read.specLc (GF := GF) (hG := hG))
    (wp_Close : net.conn.Close.spec (GF := GF) (hG := hG))
    (wp_DialTimeout : net.DialTimeout.spec (GF := GF) (hG := hG))
    (wp_setupConn : TCPTransport.setupConn.spec (GF := GF) (hG := hG)) :
    TCPTransport.getConn.spec (GF := GF) (hG := hG) := by
  intro ok t host
  wp_start as ⟨#Hout, #Haddr⟩
  iunfold isTCPOut at Hout
  icases Hout with ⟨%sock, %tmo, %mi, #Hsock, #Htmo, #Hmi, #Hshut, #Hmu, #Hnet, %Hsmall⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
  · iPkgInit
  ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  wp_auto
  icases Hmu with ⟨%γHmu, #Hmu⟩
  wp_apply wp_Lock $$ [Hmu] as ⟨Hlk, Hpool⟩
  · iframe Hmu
  (try wp_auto)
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
  · -- shut down: an error
    wp_apply wp_Unlock $$ [Hlk Hpool]
    · iframe Hmu Hlk Hpool
    (try wp_auto)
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
  iunfold poolInv at Hpool
  icases Hpool with ⟨%pm, %mv, Hpf, Hpm, Hconns⟩
  (try wp_auto)
  wp_apply (wp_map_lookup2 (K := GoString) (V := GoSlice) go.string
    (go.GoType.SliceType (go.GoType.PointerType tcpOutConn.ty)) pm mv host) $$ [Hpm] as Hpm
  · iexact Hpm
  cases hk : mv !! host
  -- no pooled connection to `host`
  simp only [Option.getD_none, Option.isSome_none]
  (try wp_auto)
  ihave Hpool : poolInv ok t $$ [Hpf Hpm Hconns]
  · iunfold poolInv
    iexists pm, mv
    iframe Hpf Hpm Hconns
  ihave Hp : ∃ p : Loc, out_ptr ↦ p ∗ (⌜p = null⌝ ∨ pooledConn ok host p) $$ [out]
  · iexists _; iframe out; ileft; ipureintro; rfl
  rotate_left
  -- the host's pooled connections
  rename_i sl
  have hsl : get? mv host = some sl := hk
  simp only [Option.getD_some, Option.isSome_some, decide_true]
  icases (BigSepM.bigSepM_delete hsl).1 $$ Hconns with ⟨⟨%cs0, Hl, Hlc, Hcs0⟩, Hrest⟩
  ihave %Hlen := ownSlice_len $$ Hl
  (try wp_auto)
  wp_if_destruct
  -- pop the last one
  obtain ⟨init, last, rfl⟩ : ∃ init last, cs0 = init ++ [last] := by
    rcases List.eq_nil_or_concat cs0 with h | ⟨L, b, h⟩
    · subst h
      have : sint.Z (W64 0) = 0 := by decide
      simp only [List.length_nil] at Hlen
      word
    · exact ⟨L, b, by rw [h, List.concat_eq_append]⟩
  simp only [List.length_append, List.length_singleton] at Hlen
  have Hb : 0 ≤ sint.Z (sl.len - W64 1) ∧ sint.Z (sl.len - W64 1) < sint.Z sl.len := by
    constructor <;> word
  have hi : (sint.Z (sl.len - W64 1)).toNat = init.length := by word
  simp only [Hb, _root_.and_self, ↓reduceIte]
  wp_apply wp_load_slice_index sl (sint.Z (sl.len - W64 1)) (init ++ [last]) _ last Hb.1 $$ [Hl] as Hl
  · iframe Hl; ipureintro; rw [hi]; simp
  (try wp_auto)
  ihave %Hcw := ownSliceCap_wf $$ Hlc
  have hsb : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (sl.len - W64 1) ∧
      sint.Z (sl.len - W64 1) ≤ sint.Z sl.cap := by
    refine ⟨by decide, by word, by word⟩
  rw [ite_eq_left hsb]
  icases ownSlice_slice_with_cap (W64 0) (sl.len - W64 1) sl (init ++ [last])
    ⟨by decide, by word, by word⟩ $$ [Hl Hlc] with ⟨-, Hl, Hlc⟩
  · iframe Hl Hlc
  have hsub : subslice (sint.nat (W64 0)) (sint.nat (sl.len - W64 1)) (init ++ [last]) = init := by
    rw [subslice_def, show sint.nat (W64 0) = 0 from rfl, List.drop_zero,
      show sint.nat (sl.len - W64 1) = init.length by word, List.take_left]
  rw [hsub]
  (try wp_auto)
  wp_apply (wp_mapInsert go.string pm mv host _) $$ Hpm as Hpm
  (try wp_auto)
  icases BigSepL.bigSepL_snoc.1 $$ Hcs0 with ⟨Hinit, Hlast⟩
  ihave Hpool : poolInv ok t $$ [Hpf Hpm Hrest Hl Hlc Hinit]
  · iunfold poolInv
    iexists pm, _
    iframe Hpf Hpm
    iapply (BigSepM.bigSepM_insert_delete).2
    iframe Hrest
    iexists init
    iframe Hl Hlc Hinit
  ihave Hp : ∃ p : Loc, out_ptr ↦ p ∗ (⌜p = null⌝ ∨ pooledConn ok host p) $$ [out Hlast]
  · iexists _; iframe out; iright; iexact Hlast
  rotate_left
  -- an empty slice: nothing popped
  ihave Hpool : poolInv ok t $$ [Hpf Hpm Hrest Hl Hlc Hcs0]
  · iunfold poolInv
    iexists pm, mv
    iframe Hpf Hpm
    iapply (BigSepM.bigSepM_delete hsl).2
    iframe Hrest
    iexists cs0
    iframe Hl Hlc Hcs0
  ihave Hp : ∃ p : Loc, out_ptr ↦ p ∗ (⌜p = null⌝ ∨ pooledConn ok host p) $$ [out]
  · iexists _; iframe out; ileft; ipureintro; rfl
  all_goals
    icases Hp with ⟨%p, out, Hp⟩
    wp_apply wp_Unlock $$ [Hlk Hpool]
    · iframe Hmu Hlk Hpool
    (try wp_auto)
    icases Hp with (%Hnull | Hpc)
  -- none pooled: on to dial; a pooled one: probe it
  all_goals first
    | (subst Hnull
       simp only [_root_.decide_true, Bool.not_true]
       (try wp_auto))
    | (iunfold pooledConn at Hpc
       icases Hpc with ⟨%cs, %used, %cn, %la, %ra, %qs, %rs, Ho, #Hc, Hsend, Hrecv, %Hqr⟩
       ihave %Hpnn := typedPointsto_not_null $$ Ho
       rw [decide_eq_false Hpnn]
       (try wp_auto)
       -- the probe: a read of nothing
       ihave #Hio := net.connAt_io _ _ _ _ _ _ $$ Hc
       ihave #Hpoll := net.connAt_poll _ _ _ _ _ _ $$ Hc
       ihave #Heofv := io.eof_of_init $$ Hio
       iunfold errors.newVar at Heofv
       icases Heofv with ⟨%xe, #Heof, -, -⟩
       ihave ⟨%xd, #Hed⟩ := internal.poll.errDeadlineExceeded_of_pkgInit $$ Hpoll
       ihave HrL := recvTok_L (Gg := hG.goose_globalGS) _ _ _ _ $$ Hrecv
       ihave Hn0 : slice.nil ↦* ([] : List w8) $$ []
       · iapply ownSlice_nil
       wp_apply wp_ReadLc cs cn false host la ra slice.nil [] _ (interface.mkOk (go.GoType.PointerType internal.poll.DeadlineExceededError.ty) #xd)
           (fun r => iprop(recvTokL (Gg := hG.goose_globalGS) cn false (repProto ok)
             (frames (List.map encRep rs) ++ r.got) ∗
             ⌜∃ st d d', ReadOutcome st d (slice.nil.len.toNat) r d'⌝)) $$ [Hn0 HrL]
         as %k %err ⟨%r, %bs', ⟨HrL, %Hro⟩, -, %Hout, HE, Hlc1, -⟩
       · (try iframe Hio); (try iframe Hpoll)
         iframe Hc Hn0 Heof Hed
         iapply read_au cn false _ _ (slice.nil.len.toNat) $$ HrL
       obtain ⟨st, d, d', Hro⟩ := Hro
       have Hgl := (readOutcome_got_le Hro).1
       have hg : r.got = [] := List.eq_nil_of_length_eq_zero (by
         have : (slice.nil : GoSlice).len.toNat = 0 := rfl
         omega)
       rw [hg, List.append_nil] at *
       ihave HrT := recvTokL_later (Gg := hG.goose_globalGS) cn false _ _ $$ HrL
       imod lc_fupd_elim_later (E := ⊤) $$ Hlc1 HrT with Hrecv
       cases err
       rotate_left
       · -- the connection is alive: return it
         (try wp_auto)
         iapply HΦ
         isplitr
         · iapply errOk_nil
         iright
         isplitr
         · ipureintro; rfl
         iunfold pooledConn
         iexists cs, used, cn, la, ra, qs, rs
         iframe Ho Hc Hsend Hrecv
         ipureintro; exact Hqr
       -- dead: close it
       (try wp_auto)
       ihave #Hci := sendTok_connIs $$ Hsend
       wp_apply wp_Close cs cn false host la ra (fun _ => iprop(True)) $$ [] as %errc -
       · iframe Hc
         iapply close_true cn false $$ Hci
       (try wp_auto))
  -- dial a new connection
  all_goals
    ihave #Hnetp : isPkgInit (PROP := IProp GF) pkg_id.net $$ []
    · iPkgInit
    ihave #Hpoll2 : isPkgInit (PROP := IProp GF) pkg_id.internal.poll $$ []
    · iPkgInit
    ihave #Hni : (net.isInit (GF := GF)) $$ []
    · iapply isPkgInit_access $$ Hnetp
    icases Hni with ⟨-, -, %pt, #Het⟩
    ihave ⟨%xd2, #Hed2⟩ := internal.poll.errDeadlineExceeded_of_pkgInit $$ Hpoll2
    ihave #Hat2 : addrTok (GF := GF) host $$ []
    · ihave #Ha2 : chordAddr (Gg := hG.goose_globalGS) ok host $$ []
      · iexact Haddr
      iunfold chordAddr at Ha2
      iapply addrProto_tok $$ Ha2
    ihave %HaOk := addrTok_ok host $$ Hat2
    wp_apply (wp_DialTimeout go!"tcp" net.tcpNet_tcp host tmo
        (interface.mkOk (go.GoType.PointerType net.timeoutError.ty) #pt)
        (interface.mkOk (go.GoType.PointerType internal.poll.DeadlineExceededError.ty) #xd2)
        iprop(True)
        (fun cn => connEnd (Gg := hG.goose_globalGS) cn false (reqProto ok) (repProto ok) [] []))
      $$ [] as %c %err Hres
    · (try iframe Hnetp); iframe Het Hed2
      isplitr
      · ipureintro; exact HaOk
      isplit
      · itrivial
      · iapply dial_chord ok host $$ Haddr
    icases Hres with (⟨%Hen, %cn, Hconn, Hend⟩ | ⟨-, Hfail⟩)
    · subst Hen
      iunfold net.isConn at Hconn
      icases Hconn with ⟨%sk, %la, %ra, %Hck, #Hc⟩
      subst Hck
      (try wp_auto)
      iunfold connEnd at Hend
      icases Hend with ⟨Hsend, Hrecv⟩
      ihave #Hci := sendTok_connIs $$ Hsend
      wp_apply wp_setupConn $$ []
      · iframe Hc Hci
      (try wp_auto)
      imod machineClockLb_min with #Hclk
      ihave #Htime : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
      · iPkgInit
      wp_apply (wp_Now _) $$ [Hclk] as %now -
      · iframe Hclk
      (try wp_auto)
      iapply HΦ
      isplitr
      · iapply errOk_nil
      iright
      isplitr
      · ipureintro; rfl
      iunfold pooledConn
      iexists sk, now, cn, la, ra, [], []
      simp only [List.map_nil, frames_nil]
      iframe Hc Hsend Hrecv
      isplitl
      · iexact «$r0»
      ipureintro; simp
    · ihave Herr := dialErr_errOk _ _ err $$ [Hnetp Het Hpoll2 Hed2 Hfail]
      · iframe Hnetp Het Hpoll2 Hed2 Hfail
      icases Herr with ⟨%Hne, #Hok⟩
      cases err with
      | nil => exact absurd rfl Hne
      | ok i =>
      (try wp_auto)
      iapply HΦ
      iframe Hok
      ileft; ipureintro; exact Hne

end proof

end github_com.armon.go_chord

end Perennial
