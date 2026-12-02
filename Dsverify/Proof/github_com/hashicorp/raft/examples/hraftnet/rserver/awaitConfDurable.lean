/-
`rserver.awaitConfDurable`'s proof (hraft_robust R6; hraftnet's `awaitConf.lean`'s, with the marker's wait):
`listen`, then forever `Accept`, `io.ReadFull` of one byte (a prefix of the drawn size's, `confProto`); on a first
start the first size fulfills the future and waits for `persisted`'s close (the broadcast idiom); every byte equal to
the size is acknowledged (`ackProto` is `True`), the connection closed. And the caller's side of `persisted`
(`persisted_alloc`, `persisted_close`).
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.rserver.awaitConfDurable
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.rserver.listen

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.iris.style.nameCheck false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace github_com.hashicorp.raft.examples.hraftnet.rserver

open github_com.hashicorp.raft.examples.hraftnet

attribute [local instance] GooseGlobalGS.gooseInvGS

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : Assumptions]
variable [π : NetProtoGS]
variable [bvi : go.BasicIntoValInj]

set_option goose.wp.extras true

theorem awaitConfDurable.wp_proof (wp_listen : listen.spec (GF := GF))
    (wp_Accept : net.Listener.Accept.spec (GF := GF) (hG := hG))
    (wp_Write : net.Conn.Write.spec (GF := GF) (hG := hG))
    (wp_Close : net.Conn.Close.spec (GF := GF) (hG := hG))
    (wp_Read : net.Conn.Read.spec (GF := GF) (hG := hG)) :
    awaitConfDurable.spec (GF := GF) := by
  intro γc addr ns known ch persisted hns
  wp_start as ⟨#Hpr, Hcase⟩
  ihave #Hhpkg : (isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet) $$ []
  · iPkgInit
  ihave ⟨%eof, %ueof, %ed, %Hev, #Heof, #Hue, #Hed⟩ := errs_init $$ Hhpkg
  ihave #Hio : (isPkgInit (PROP := IProp GF) pkg_id.io) $$ []
  · iPkgInit
  ihave %Hok := addrTok_ok addr $$ [Hpr]
  · iapply addrProto_tok $$ Hpr
  wp_auto
  wp_apply (wp_listen addr) as %lv ⟨%l, #Hl, Hlis, #Hla⟩
  · isplitr; · ipureintro; exact Hok
    imodintro
    iapply listen_au $$ Hpr
  try wp_auto
  unfold net.isListener
  icases Hl with ⟨%t, %x, %Ht, #Hlt⟩
  subst Ht
  ihave HI : (∃ (n0v : w64), "n0" ∷ n0_ptr ↦ n0v ∗
      "Hcase" ∷ (⌜n0v ≠ W64 0⌝ ∨ ∃ (γf : FutureNames) (γp : ChanNames), ⌜n0v = W64 0⌝ ∗ isFuture w64 γf ch ∗
        Fulfill γf (confOk (G := hG.goose_globalGS) γc ns) ∗
        ownBroadcastChan persisted γp iprop(True) .Unknown) : IProp GF)
    $$ [n0 Hcase]
  · iexists known; iframe
  wp_for HI
  cleanup_bool_decide
  wp_apply (net.Listener.Accept.spec_addrOk wp_Accept) t l x addr
      (fun _ => netLis (extLocalGS netExt (L := hG.goose_localGS)) l addr true)
      (fun cn => iprop(netLis (extLocalGS netExt (L := hG.goose_localGS)) l addr true ∗
        connEnd (Gg := hG.goose_globalGS) cn true ackProto (confProto γc ns) [] [] ∗
        connFresh (Gg := hG.goose_globalGS) cn true))
      $$ [Hlis]
    as %cv %err (⟨%Herr, %cn, #Hc, Hlis, Hend, -⟩ | ⟨%k, Hlis, #Herr⟩)
  · iframe Hlt Hla
    iapply accept_au addr (confProto γc ns) ackProto _ l true $$ Hpr Hlis
  rotate_left
  · icases net.resErr_netErr _ _ _ _ _ _ _ $$ Herr with %Herr'
    obtain ⟨pe, rfl⟩ := Herr'.2 (by simp)
    wp_auto
    wp_for_post
    iframe
    iexists n0v; iframe
  subst Herr
  unfold net.isConn
  icases Hc with ⟨%tc, %la, %ra, %Hct, #Hca⟩
  subst Hct
  iunfold connEnd at Hend
  icases Hend with ⟨Hs, Hrv⟩
  ihave #Hconn := sendTok_connIs cn true _ _ $$ Hs
  wp_auto
  ihave #Hrd := net.conn_readerOk wp_Read tc cn true addr la ra eof ed (confProto γc ns) $$ [$Hio $Hca $Heof $Hed]
  iunfold net.connIface at Hrd
  ihave Hrv := recvTok_L $$ Hrv
  ihave Hb := slice_array b_ptr 1 _ (by decide) $$ b
  simp only [show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0,
    show (W64 1 - W64 0) = W64 1 from rfl,
    show (zero_val (GoArray w8 1)).arr = [W8 0] from rfl]
  wp_apply io.wp_ReadFull ⟨go.GoType.PointerType net.TCPConn.ty, #tc⟩ (fun _ m => 0 < m)
      (recvTokL (Gg := hG.goose_globalGS) cn true (confProto γc ns)) (net.connReadE eof la ra ed) []
      (slice.mk b_ptr (W64 1) (W64 1)) [W8 0] eof ueof
      $$ [Hrv Hb] as %n2 %err2 ⟨%ys, %Hys, Hb, Hrv, #Hres⟩
  · iframe Hrd Heof Hue Hrv Hb; ipureintro; intro _ hl; simp only [List.length_cons, List.length_nil] at hl ⊢; omega
  iunfold io.readFullRes at Hres
  icases Hres with (%Hl | ⟨%e, %He, -⟩)
  rotate_left
  · have herr : err2 ≠ GoInterface.nil := by
      obtain ⟨-, hne, h1, h2⟩ := He
      by_cases hc : e = eof ∧ ys ≠ []
      · rw [h1 hc]; exact Hev.2
      · rw [h2 hc]; exact hne
    cases err2 with
    | nil => exact absurd rfl herr
    | ok i =>
    wp_auto
    wp_apply wp_closeConn wp_Close tc cn true addr la ra $$ [] as %e2 -
    · iframe Hca Hconn
    wp_for_post
    iframe
    iexists n0v; iframe
  obtain ⟨hl, rfl⟩ := Hl
  obtain ⟨x1, rfl⟩ : ∃ x, ys = [x] := by
    match ys, hl with
    | [x], _ => exact ⟨x, rfl⟩
  rw [show List.drop [x1].length [W8 0] = [] from rfl, List.append_nil]
  wp_auto_lc 1
  rw [show arrayIndexRef w8 (sint.Z (W64 0)) b_ptr =
    sliceIndexRef w8 (sint.Z (W64 0)) (slice.mk b_ptr (W64 1) (W64 1)) from rfl]
  wp_apply wp_load_slice_index _ _ [x1] _ x1 (by decide) $$ [$Hb] as Hb
  · ipureintro; rfl
  try wp_auto
  rw [List.nil_append]
  ihave Hrv := recvTokL_later $$ Hrv
  iapply fupd_wp
  imod (lc_fupd_elim_later (PROP := IProp GF) (E := ⊤)) $$ Hlc1 Hrv with Hrv
  imodintro
  ihave ⟨-, Hpp⟩ := recvTok_proto $$ Hrv
  ihave #Hok := conf_learn γc ns hns cn x1 $$ Hpp
  by_cases hz : n0v = W64 0
  · subst hz
    icases Hcase with (%Hne | ⟨%γf, %γp, -, #Hfut, Hful, #Hbc⟩)
    · exact absurd rfl Hne
    rw [decide_eq_true rfl]
    wp_auto
    rw [show uint.Z (W64 (uint.Z x1)) = uint.Z x1 by word, show uint.Z (W64 1) = 1 from rfl]
    by_cases hm : 1 ≤ uint.Z x1 ∧ uint.Z x1 ≤ ns
    · rw [decide_eq_true hm.1]
      wp_auto
      rw [show uint.Z (W64 (uint.Z x1)) = uint.Z x1 by word, show uint.Z (W64 (ns : Int)) = ns by word,
        decide_eq_true hm.2]
      wp_auto
      wp_apply wp_future_fulfill (t := go.uint64) γf ch (W64 (uint.Z x1)) $$ [$Hfut Hful]
      · unfold Fulfilled; iexists _; iframe; iexact Hok
      ihave #Hpch := ownBroadcastChan_is_chan _ _ _ _ $$ Hbc
      wp_apply (chan.wp_receive (V := Unit) persisted γp) $$ [$Hpch]
      iintro ⟨Hl1, Hl2, Hl3, Hl4⟩
      iapply broadcast_chan_receive _ _ _ _ .Unknown $$ Hbc
      iintro -
      wp_auto
      have hne : W64 (uint.Z x1) ≠ W64 0 := by intro h; have := congrArg uint.Z h; word
      rw [decide_eq_false hne]
      wp_auto
      wp_bind (App (Val (GoInstruction (CompositeLiteral (go.SliceType go.byte))))
        (Val (LiteralValueV _)))
      iapply wp_slice_literal (V := w8) (t := go.byte) [W8 107]
      wp_auto
      isplitl []
      · ipureintro; rfl
      iintro %sl1 ⟨Hsl1, -⟩
      wp_auto
      ihave #Hp0 : (□ ackProto (GF := GF) cn ([] ++ [W8 107])) $$ []
      · iintro !>; unfold ackProto; itrivial
      wp_apply wp_Write tc cn true addr la ra _ [W8 107] _ ed
          (writeP (Gg := hG.goose_globalGS) cn true ackProto []) $$ [Hs Hsl1]
        as %nw %werr ⟨%w, %res, Hs, Hsl1, -, -⟩
      · iframe Hca Hsl1 Hed
        isplitl [Hs]
        · iapply writeP_init $$ Hs
        · iapply write_acc cn true ackProto [] _ $$ Hp0
      wp_auto
      wp_apply wp_closeConn wp_Close tc cn true addr la ra $$ [] as %e2 -
      · iframe Hca Hconn
      wp_for_post
      iframe
      iexists (W64 (uint.Z x1)); iframe
      ileft; ipureintro; exact hne
    · by_cases h1 : 1 ≤ uint.Z x1
      · rw [decide_eq_true h1]
        wp_auto
        rw [show uint.Z (W64 (uint.Z x1)) = uint.Z x1 by word, show uint.Z (W64 (ns : Int)) = ns by word,
          decide_eq_false (show ¬ (uint.Z x1 ≤ (ns : Int)) by omega)]
        wp_auto
        wp_apply wp_closeConn wp_Close tc cn true addr la ra $$ [] as %e2 -
        · iframe Hca Hconn
        wp_for_post
        iframe
        iexists (W64 0); iframe
        iright; iexists γf, γp; iframe; iframe #; ipureintro; rfl
      · rw [decide_eq_false h1]
        wp_auto
        wp_apply wp_closeConn wp_Close tc cn true addr la ra $$ [] as %e2 -
        · iframe Hca Hconn
        wp_for_post
        iframe
        iexists (W64 0); iframe
        iright; iexists γf, γp; iframe; iframe #; ipureintro; rfl
  · rw [decide_eq_false hz]
    wp_auto
    rw [decide_eq_false hz]
    wp_auto
    by_cases hm : W64 (uint.Z x1) = n0v
    · rw [decide_eq_true hm]
      wp_auto
      wp_bind (App (Val (GoInstruction (CompositeLiteral (go.SliceType go.byte))))
        (Val (LiteralValueV _)))
      iapply wp_slice_literal (V := w8) (t := go.byte) [W8 107]
      wp_auto
      isplitl []
      · ipureintro; rfl
      iintro %sl1 ⟨Hsl1, -⟩
      wp_auto
      ihave #Hp0 : (□ ackProto (GF := GF) cn ([] ++ [W8 107])) $$ []
      · iintro !>; unfold ackProto; itrivial
      wp_apply wp_Write tc cn true addr la ra _ [W8 107] _ ed
          (writeP (Gg := hG.goose_globalGS) cn true ackProto []) $$ [Hs Hsl1]
        as %nw %werr ⟨%w, %res, Hs, Hsl1, -, -⟩
      · iframe Hca Hsl1 Hed
        isplitl [Hs]
        · iapply writeP_init $$ Hs
        · iapply write_acc cn true ackProto [] _ $$ Hp0
      wp_auto
      wp_apply wp_closeConn wp_Close tc cn true addr la ra $$ [] as %e2 -
      · iframe Hca Hconn
      wp_for_post
      iframe
      iexists n0v; iframe
    · rw [decide_eq_false hm]
      wp_auto
      wp_apply wp_closeConn wp_Close tc cn true addr la ra $$ [] as %e2 -
      · iframe Hca Hconn
      wp_for_post
      iframe
      iexists n0v; iframe

end proof

end github_com.hashicorp.raft.examples.hraftnet.rserver

end Perennial
