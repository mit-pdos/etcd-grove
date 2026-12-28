/-
The proof of `serve`: the matchers in order, each on the connection from its start; at the first match the connection goes
to that listener, unless the mux closes; without one it is closed.
-/
module

public import Spec.github_com.soheilhy.cmux.cMux__serve
public import Spec.github_com.soheilhy.cmux.newMuxConn
public import Spec.github_com.soheilhy.cmux.MuxConn__Read
public import Spec.github_com.soheilhy.cmux.bufferedReader__Read
public import Spec.github_com.soheilhy.cmux.MuxConn__startSniffing
public import Spec.github_com.soheilhy.cmux.MuxConn__doneSniffing
public import Spec.github_com.soheilhy.cmux.cMux__handleErr
public import Proof.github_com.soheilhy.cmux.Connc
public import Perennial.Spec.sync.WaitGroup__Done

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net github_com.soheilhy

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.soheilhy.cmux.Assumptions]
variable [π : NetProtoGS]

/-- A `*MuxConn` has the contract of the connection it wraps, its reader's state with what was sniffed. -/
theorem cmux.muxConn_connOk (hRead : cmux.MuxConn.Read.spec (GF := GF) (hG := hG)) (mc : Loc) (ii : GoInterfaceOk) (cn : Nat)
    (P Q : Proto GF) (D S : Nat → IProp GF) (Rd : RdSt → List w8 → IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.github_com.soheilhy.cmux ∗ cmux.isMuxConn mc ii ∗ connMethodsOk ii cn P Q D S Rd ⊢
      connMethodsOk ⟨go.GoType.PointerType cmux.MuxConn.ty, #mc⟩ cn P Q D S (cmux.sniffRd (mc.[cmux.MuxConn, go!"buf"]) Rd false) := by
  iintro ⟨#Hpkg, #Hmc, #Hc⟩
  ihave #Hmc' := Hmc
  iunfold cmux.isMuxConn at Hmc'
  icases Hmc' with ⟨#Conn, -⟩
  ihave #Hc' := Hc
  iunfold connMethodsOk at Hc'
  icases Hc' with ⟨-, #HR, #HL, #HW, #HC, -⟩
  iapply connMethodsOk_fwd _ ii cn P Q D S Rd
  iframe Hc
  isplit
  · isplit
    · method_fwd (go.GoType.PointerType cmux.MuxConn.ty)
    isplit
    · method_fwd (go.GoType.PointerType cmux.MuxConn.ty)
    isplit
    · method_fwd (go.GoType.PointerType cmux.MuxConn.ty)
    isplit
    · method_fwd (go.GoType.PointerType cmux.MuxConn.ty)
    · method_fwd (go.GoType.PointerType cmux.MuxConn.ty)
  isplit
  · iunfold connReadOk
    iintro !> %k %e %R %p %xs !> %Φ ⟨%hx, HS, HRd, Hp⟩ HΦ
    iapply hRead mc ii S Rd false k e R p xs $$ [HS HRd Hp] HΦ
    iframe Hpkg Hmc HR HS HRd Hp
    ipureintro; exact hx
  isplit
  · iapply cmux.sniffRd_law $$ HL
  isplit
  · iapply connWriteOk_fwd _ ii
    iframe HW
    method_fwd (go.GoType.PointerType cmux.MuxConn.ty)
  isplit
  · iapply errMethodOk_fwd _ ii
    iframe HC
    method_fwd (go.GoType.PointerType cmux.MuxConn.ty)
  · iapply connOptOk_none
    · intro m hm
      simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · method_set (go.GoType.PointerType cmux.MuxConn.ty) go!"CloseWrite"
      · method_set (go.GoType.PointerType cmux.MuxConn.ty) go!"ReadFrom"
      · method_set (go.GoType.PointerType cmux.MuxConn.ty) go!"WriteTo"
      · method_set (go.GoType.PointerType cmux.MuxConn.ty) go!"SyscallConn"
      · method_set (go.GoType.PointerType cmux.MuxConn.ty) go!"ConnectionState"
      · method_set (go.GoType.PointerType cmux.MuxConn.ty) go!"HandshakeContext"
      · method_set (go.GoType.PointerType cmux.MuxConn.ty) go!"ReadOnReady"
      · method_set (go.GoType.PointerType cmux.MuxConn.ty) go!"PassServerTransport"
    · intro h
      unfold cmux.MuxConn.ty crypto.tls.Conn.ty at h
      cases h

/-- The reader a matcher is given, while the connection is sniffed. -/
theorem cmux.sniffer_connReadOk (hRead : cmux.bufferedReader.Read.spec (GF := GF) (hG := hG)) (b : Loc) (ii : GoInterfaceOk)
    (S : Nat → IProp GF) (Rd : RdSt → List w8 → IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.github_com.soheilhy.cmux ∗ cmux.isBufSrc b ii ∗ connReadOk ii S Rd ⊢
      connReadOk ⟨go.GoType.PointerType cmux.bufferedReader.ty, #b⟩ S (cmux.sniffRd b Rd true) := by
  iintro ⟨#Hpkg, #Hb, #HR⟩
  iunfold connReadOk
  iintro !> %k %e %R %p %xs !> %Φ ⟨%hx, HS, HRd, Hp⟩ HΦ
  iapply hRead b ii S Rd true k e R p xs $$ [HS HRd Hp] HΦ
  iframe Hpkg Hb HR HS HRd Hp
  ipureintro; exact hx

theorem cmux.cMux.serve.wp_proof
    (hNew : cmux.newMuxConn.spec (GF := GF) (hG := hG))
    (hRead : cmux.MuxConn.Read.spec (GF := GF) (hG := hG))
    (hBRead : cmux.bufferedReader.Read.spec (GF := GF) (hG := hG))
    (hStart : cmux.MuxConn.startSniffing.spec (GF := GF) (hG := hG))
    (hStop : cmux.MuxConn.doneSniffing.spec (GF := GF) (hG := hG))
    (hErr : cmux.cMux.handleErr.spec (GF := GF) (hG := hG))
    (hDone : sync.WaitGroup.Done.spec (GF := GF) (hG := hG)) :
    cmux.cMux.serve.spec (GF := GF) (hG := hG) := by
  intro m l la P Q γs donec es c wg N
  wp_start as ⟨#HM, Hc, Hp, Hdone⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hinit := github_com.soheilhy.cmux.cmuxInit_of_isPkgInit $$ Hpkg
  iunfold github_com.soheilhy.cmux.cmuxInit at Hinit
  icases Hinit with ⟨-, -, #Hnt⟩
  iunfold cmux.isMux at HM
  icases HM with ⟨%sls, %γm, #Hf, #Hsls, #Hes, #HE, -⟩
  ihave #Hf' := Hf
  iunfold cmux.muxFields at Hf'
  icases Hf' with ⟨%errh, %γd, #Hroot, -, -, #Hrt, -, #Hdc, #Hlc, -⟩
  iunfold netAccepted at Hc
  icases Hc with ⟨%a, %cn, %ha, #Hat, Hc⟩
  iunfold netConnOk at Hc
  icases Hc with ⟨%ii, %D, %S, %Rd, %hc, #Hconn, HD, HRd, Hsend, Hfresh⟩
  subst hc
  ihave #Hconn' := Hconn
  iunfold connMethodsOk at Hconn'
  icases Hconn' with ⟨#Hlaws, #HR, #HL, -, #HC, -⟩
  ihave #HS0 : □ S 0 $$ []
  · iunfold rdlLaws at Hlaws
    icases Hlaws with ⟨-, -, -, #H⟩
    imodintro; iexact H
  wp_apply wp_with_defer as %defer defer
  wp_apply hNew ii Rd $$ [$HRd] as %mc ⟨#Hmc, Hrd⟩
  try wp_auto
  ihave %hl := ownSlice_len $$ Hes
  ihave #Hbs : cmux.isBufSrc (mc.[cmux.MuxConn, go!"buf"]) ii $$ []
  · iunfold cmux.isMuxConn at Hmc
    icases Hmc with ⟨-, #H⟩
    iexact H
  ihave #Hsn := cmux.sniffer_connReadOk hBRead (mc.[cmux.MuxConn, go!"buf"]) ii S Rd $$ [$Hpkg $Hbs $HR]
  ihave #HL' := cmux.sniffRd_law (mc.[cmux.MuxConn, go!"buf"]) cn (P a) Rd true $$ HL
  rename Loc => oi_ptr
  ihave HI : (∃ (i : w64) (e0 : cmux.matchersListener), "oi" ∷ oi_ptr ↦ i ∗ "sl" ∷ sl_ptr ↦ e0 ∗
    "Hrd" ∷ cmux.sniffReady (mc.[cmux.MuxConn, go!"buf"]) Rd ∗ "%Hi" ∷ ⌜0 ≤ sint.Z i⌝ : IProp GF) $$ [i sl Hrd]
  · iexists _, _
    iframe
    ipureintro; decide
  wp_for HI
  by_cases Hif : sint.Z i < sint.Z sls.len
  · simp only [Hif, _root_.decide_true, ↓reduceIte]
    wp_auto
    have Hlt : sint.nat i < es.length := by word
    obtain ⟨e, Hei⟩ : ∃ e, es[sint.nat i]? = some e := ⟨_, List.getElem?_eq_getElem Hlt⟩
    have Hbnd : 0 ≤ sint.Z i ∧ sint.Z i < sint.Z sls.len := ⟨Hi, by word⟩
    simp only [Hbnd, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index sls (sint.Z i) es _ e Hi $$ [$Hes] as -
    · ipureintro; exact Hei
    ihave #He := BigSepL.bigSepL_lookup (i := sint.nat i) Hei $$ HE
    iunfold cmux.isEntry at He
    icases He with ⟨%V, %M, %fs, %γ, %γc, -, #Hcc, #Hfsl, #Hfs, #HV⟩
    ihave %hfl := ownSlice_len $$ Hfsl
    ihave HI : (∃ (j : w64) (s0 : cmux.MatchWriter), "j" ∷ i_ptr ↦ j ∗ "s" ∷ s_ptr ↦ s0 ∗
      "Hrd" ∷ cmux.sniffReady (mc.[cmux.MuxConn, go!"buf"]) Rd ∗ "%Hj" ∷ ⌜0 ≤ sint.Z j⌝ : IProp GF) $$ [i s Hrd]
    · iexists _, _
      iframe
      ipureintro; decide
    wp_for HI
    by_cases Hjf : sint.Z j < sint.Z e.ss'.len
    · simp only [Hjf, _root_.decide_true, ↓reduceIte]
      wp_auto
      have Hlt : sint.nat j < fs.length := by word
      obtain ⟨g, Hgi⟩ : ∃ g, fs[sint.nat j]? = some g := ⟨_, List.getElem?_eq_getElem Hlt⟩
      have Hbnd : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z e.ss'.len := ⟨Hj, by word⟩
      simp only [Hbnd, _root_.and_self, ↓reduceIte]
      wp_apply wp_load_slice_index e.ss' (sint.Z j) fs _ g Hj $$ [$Hfsl] as -
      · ipureintro; exact Hgi
      ihave #Hg := BigSepL.bigSepL_lookup (i := sint.nat j) Hgi $$ Hfs
      ihave #Hmc' := Hmc
      iunfold cmux.isMuxConn at Hmc'
      icases Hmc' with ⟨#Conn, -⟩
      wp_auto
      wp_apply hStart mc Rd $$ [$Hrd] as Hrd
      try wp_auto
      iunfold cmux.matchWriterOk at Hg
      wp_bind (App (App (Val #g) _) _)
      iapply Hg $$ %_ %(⟨go.GoType.PointerType cmux.bufferedReader.ty, #(mc.[cmux.MuxConn, go!"buf"])⟩ : GoInterfaceOk) %S
        %(cmux.sniffRd (mc.[cmux.MuxConn, go!"buf"]) Rd true) [Hrd]
      · iframe Hsn HS0 Hrd
        iintro !> %e2 %R HS
        iunfold connReadLaw at HL'
        icases HL' $$ %_ %R HS with ⟨HS, #HP, -⟩
        iframe HS
        inext
        iunfold cmux.sentOk at HV
        iapply HV $$ %a %cn %R %ha HP
      iintro !> %b ⟨%e2, %R, HS, %hM⟩
      wp_auto_lc 1
      cases b
      · (try simp only [Bool.false_eq_true, ↓reduceIte])
        ihave Hrd := cmux.sniffRd_ready $$ HS
        wp_auto
        wp_for_post
        iframe
        iexists _, _
        iframe
        ipureintro; word
      · (try simp only [↓reduceIte])
        iunfold connReadLaw at HL'
        icases HL' $$ %_ %R HS with ⟨HS, -, #Hsent⟩
        ihave Hrd := cmux.sniffRd_ready $$ HS
        wp_auto
        wp_apply hStop mc Rd $$ [$Hrd] as Hrd
        (try wp_auto)
        ihave #Hmcok := cmux.muxConn_connOk hRead mc ii cn (P a) (Q a) D S Rd $$ [$Hpkg $Hmc $Hconn]
        wp_apply_core chan.wp_select_blocking
        iapply BigAndL.bigAndL_cons.2
        isplit
        · simp only [chan.blockingClausePre]
          iexists GoInterface, inferInstance, inferInstance, inferInstance, inferInstance, e.l'.connc', γ, _
          isplit
          · ipureintro; exact ⟨rfl, rfl⟩
          isplit
          · iunfold cmux.isConnc at Hcc
            icases Hcc with ⟨Hch, -⟩
            iexact Hch
          iapply cmux.connc_send_au _ γ γs γc (cmux.muxAccepted la P Q M) $$ Hlc1 Hcc Hp [HD Hrd Hsend Hfresh]
          · unfold cmux.muxAccepted
            iexists a, cn, R
            iframe Hat Hsent
            isplitr
            · ipureintro; exact ha
            isplitl
            · unfold netConnOk
              iexists _, _, _, _
              iframe Hmcok HD Hrd Hsend Hfresh
              ipureintro; rfl
            · ipureintro; exact hM rfl
          iintro Hp
          wp_auto
          wp_for_post
          wp_for_post
          wp_apply sync.tokJoinL.WaitGroup.wp_Done_of hDone N 1 wg (ownToks γs 1) $$ [$Hsync $Hdone $Hp] as Htok
          try wp_auto
          iapply HΦ $$ Htok
        iapply BigAndL.bigAndL_cons.2
        isplit
        · simp only [chan.blockingClausePre]
          iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, donec, γd
          isplit
          · ipureintro; rfl
          isplit
          · iapply ownBroadcastChan_is_chan $$ Hdc
          iapply broadcast_chan_receive $$ Hdc
          iintro -
          wp_auto
          wp_bind (App (Val #(methods ii.ty go!"Close" ii.v)) (Val #()))
          iunfold errMethodOk at HC
          iapply HC
          · itrivial
          iintro !> %err -
          wp_auto
          wp_for_post
          wp_for_post
          wp_apply sync.tokJoinL.WaitGroup.wp_Done_of hDone N 1 wg (ownToks γs 1) $$ [$Hsync $Hdone $Hp] as Htok
          try wp_auto
          iapply HΦ $$ Htok
        iapply BigAndL.bigAndL_nil.2
        itrivial
    · simp only [Hjf, _root_.decide_false, Bool.false_eq_true, ↓reduceIte]
      (try wp_auto)
      wp_for_post
      iframe
      iexists _, _
      iframe
      ipureintro; word
  · simp only [Hif, _root_.decide_false, Bool.false_eq_true, ↓reduceIte]
    wp_auto
    wp_bind (App (Val #(methods ii.ty go!"Close" ii.v)) (Val #()))
    iunfold errMethodOk at HC
    iapply HC
    · itrivial
    iintro !> %err -
    wp_auto
    wp_apply hErr m l donec _ $$ [$Hf] as %b -
    · iclear HC
      unfold boolMethodOk
      iright
      iintro !> %Ψ HΨ
      wp_method_call
      wp_auto
      iapply HΨ
    cases b
    · iunfold lisClosable at Hlc
      icases Hlc with ⟨%il, %hl', #Hls⟩
      subst hl'
      iunfold lisSharedOk at Hls
      icases Hls with ⟨#Hlcl, -⟩
      iunfold errMethodOk at Hlcl
      wp_auto
      wp_bind (App (Val #(methods il.ty go!"Close" il.v)) (Val #()))
      iapply Hlcl
      · itrivial
      iintro !> %err2 -
      wp_auto
      wp_apply sync.tokJoinL.WaitGroup.wp_Done_of hDone N 1 wg (ownToks γs 1) $$ [$Hsync $Hdone $Hp] as Htok
      try wp_auto
      iapply HΦ $$ Htok
    · wp_auto
      wp_apply sync.tokJoinL.WaitGroup.wp_Done_of hDone N 1 wg (ownToks γs 1) $$ [$Hsync $Hdone $Hp] as Htok
      try wp_auto
      iapply HΦ $$ Htok

end proof

end EtcdGrove
end Perennial
