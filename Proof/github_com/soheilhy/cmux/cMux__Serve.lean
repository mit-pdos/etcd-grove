/-
The proof of `Serve`: a goroutine per connection, each with a permit of the channels; on the way out the listeners are told,
the goroutines awaited, and each channel closed and drained.
-/
module

public import Spec.github_com.soheilhy.cmux.cMux__Serve
public import Spec.github_com.soheilhy.cmux.cMux__serve
public import Spec.github_com.soheilhy.cmux.cMux__closeDoneChans
public import Spec.github_com.soheilhy.cmux.cMux__handleErr
public import Proof.github_com.soheilhy.cmux.Connc
public import Perennial.Spec.sync.WaitGroup__Add
public import Perennial.Spec.sync.WaitGroup__Wait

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

theorem cmux.cMux.Serve.wp_proof
    (hserve : cmux.cMux.serve.spec (GF := GF) (hG := hG))
    (hClose : cmux.cMux.closeDoneChans.spec (GF := GF) (hG := hG))
    (hErr : cmux.cMux.handleErr.spec (GF := GF) (hG := hG))
    (hAdd : sync.WaitGroup.Add.spec (GF := GF) (hG := hG))
    (hWait : sync.WaitGroup.Wait.spec (GF := GF) (hG := hG)) :
    cmux.cMux.Serve.spec (GF := GF) (hG := hG) := by
  intro hTb m la P Q
  wp_start as ⟨Hm, Htok⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  iunfold cmux.muxServe at Hm
  icases Hm with ⟨%l, %γs, %donec, %es, #HM, Hcl, Hs, Hl⟩
  ihave #HM' := HM
  iunfold cmux.isMux at HM'
  icases HM' with ⟨%sls, %γm, #Hf, #Hsls, #Hes, -, -⟩
  ihave #Hf' := Hf
  iunfold cmux.muxFields at Hf'
  icases Hf' with ⟨%errh, %γd, #Hroot, -, -, -, #Hdp, -, -, -⟩
  ihave #Hclos : cmux.muxClosable m $$ []
  · unfold cmux.muxClosable
    iexists l, la, P, Q, γs, donec, es
    iexact HM
  wp_auto
  wp_apply wp_with_defer as %defer defer
  try wp_auto
  imod sync.init_WaitGroup (nroot.@"wg") wg_ptr $$ wg with ⟨%γwg, #Hiswg, Hctr, Hwait⟩
  imod sync.tokJoinL.init nroot 1 wg_ptr γwg ⊤ (by have hb : threadBound GF ≤ 2 ^ 30 := ThreadBoundLe.le _; omega) $$ [$Hiswg $Hctr $Hwait] with Hadd
  imod ownToks_0 (GF := GF) γs with Ht0
  ihave Hadd := sync.tokJoinL.ownAdder_wand (ownToks γs 0) nroot 1 wg_ptr 0 iprop(True) $$ [Ht0] Hadd
  · iintro -; iexact Ht0
  ihave HI : (∃ n : Nat, "Hs" ∷ ownTokAuth γs n ∗ "Hl" ∷ lisServe l (netAccepted la P Q) ∗ "Htok" ∷ levelTok 1 ∗
      "Hadd" ∷ sync.tokJoinL.ownAdder nroot 1 wg_ptr n (ownToks γs n) : IProp GF) $$ [Hs Hl Htok Hadd]
  · iexists 0
    iframe
  wp_for HI
  icases lisServe_accept _ _ $$ Hl with ⟨%ii, %hl, Hl⟩
  subst hl
  simp only
  wp_bind (App (Val #(methods ii.ty go!"Accept" ii.v)) (Val #()))
  iapply Hl
  iintro !> %c %err ⟨Hl, Hres⟩
  icases Hres with (⟨%he, Hc⟩ | #He)
  · -- a connection, given to a goroutine
    subst he
    wp_auto
    wp_apply sync.tokJoinL.WaitGroup.wp_Add_of hAdd (ownToks γs 1) nroot 1 wg_ptr n (ownToks γs n)
      $$ [$Hsync $Hadd $Htok] as ⟨Hadd, Hdone⟩
    imod ownTokAuth_S γs n $$ Hs with ⟨Hs, Hp⟩
    wp_bind (Fork _)
    iapply (sync.tokJoinL.wp_fork nroot 1 wg_ptr (ownToks γs 1) _ _ CoPset.subseteq_top) $$ [Hdone] [Hc Hp]
    · iexact Hdone
    · inext
      iintro Hdone Hrest
      wp_apply hserve m (GoInterface.ok ii) la P Q γs donec es c wg_ptr nroot $$ [$HM $Hc $Hp $Hdone] as Htok
      ihave Htt := (threadTok_level0 (GF := GF)).2 $$ [Htok Hrest]
      · iframe
      iframe Htt
      try (ipureintro; exact isPanic_intoVal ())
    inext
    iintro Htok
    wp_auto
    wp_for_post
    iframe
    iexists n + 1
    iframe Hs Hl Htok
    iapply sync.tokJoinL.ownAdder_wand (ownToks γs (n + 1)) nroot 1 wg_ptr (n + 1) _ $$ [] Hadd
    iintro H
    iapply ownToks_add_2 $$ H
  · -- an error
    ihave #He' := He
    iunfold netErrOk at He'
    icases He' with ⟨%ei, %h, -, -, #HT, -⟩
    obtain ⟨rfl, -⟩ := h
    wp_auto
    wp_apply hErr m (GoInterface.ok ii) donec ei $$ [$Hf $HT] as %b -
    cases b
    · wp_auto
      wp_for_post
      wp_apply hClose m $$ [$Hclos]
      wp_apply sync.tokJoinL.WaitGroup.wp_Wait_of hWait nroot 1 wg_ptr n (ownToks γs n)
        $$ [$Hsync $Hadd] as ⟨Hts, -⟩
      (try wp_auto)
      iapply fupd_wp
      imod ownTokAuth_sub n γs n $$ Hs Hts with Hs
      rw [Nat.sub_self]
      ipersist Hs
      imodintro
      ihave %hsl := ownSlice_len $$ Hes
      ihave HI : (∃ (i : w64) (e0 : cmux.matchersListener), "i" ∷ i_ptr ↦ i ∗ "sl" ∷ sl_ptr ↦ e0 ∗
        "Hcl" ∷ ([∗list] e ∈ es.drop (sint.nat i), cmux.entryClose γs la P Q e) ∗ "%Hi" ∷ ⌜0 ≤ sint.Z i⌝ : IProp GF)
        $$ [i sl Hcl]
      · iexists W64 0, _
        rw [show sint.nat (W64 0) = 0 from rfl, List.drop_zero]
        iframe
        ipureintro; decide
      wp_for HI
      by_cases Hif : sint.Z i < sint.Z sls.len
      · simp only [Hif, _root_.decide_true, ↓reduceIte]
        wp_auto
        have Hlt : sint.nat i < es.length := by word
        have Hei : es[sint.nat i]? = some es[sint.nat i] := List.getElem?_eq_getElem Hlt
        generalize hee : es[sint.nat i] = e at Hei
        have Hbnd : 0 ≤ sint.Z i ∧ sint.Z i < sint.Z sls.len := ⟨Hi, by word⟩
        simp only [Hbnd, _root_.and_self, ↓reduceIte]
        wp_apply wp_load_slice_index sls (sint.Z i) es _ e Hi $$ [$Hes] as -
        · ipureintro; exact Hei
        rw [List.drop_eq_getElem_cons Hlt, hee]
        icases BigSepL.bigSepL_cons.1 $$ Hcl with ⟨Hce, Hcl⟩
        iunfold cmux.entryClose at Hce
        icases Hce with ⟨%M, %γ, %γc, #Hcc, Hct⟩
        ihave #Hch : isChan e.l'.connc' γ GoInterface $$ []
        · iunfold cmux.isConnc at Hcc
          icases Hcc with ⟨H, -⟩
          iexact H
        try wp_auto
        wp_bind (App (Val #(functions go.close _)) _)
        iapply chan.wp_close (V := GoInterface) _ γ $$ Hch
        iintro ⟨Hlc, -, -, -⟩
        iapply cmux.connc_close_au _ γ γs γc _ $$ Hlc Hcc Hs Hct
        (try wp_auto)
        ihave HI : (∃ (c0 : GoInterface), "c" ∷ c_ptr ↦ c0 : IProp GF) $$ [c]
        · iexists _; iframe
        wp_for HI
        wp_bind (App (Val (chan.receive _)) _)
        iapply chan.wp_receive (V := GoInterface) _ γ $$ Hch
        iintro ⟨Hlc, -, -, -⟩
        iapply cmux.connc_recv_au _ γ γs γc _ $$ Hlc Hcc
        isplit
        · -- a connection nobody accepted: closed
          iintro %v HC
          iunfold cmux.muxAccepted at HC
          icases HC with ⟨%a, %cn, %R, -, -, HC, -, -⟩
          iunfold netConnOk at HC
          icases HC with ⟨%iv, %D, %S, %Rd, %hv, #Hok, -, -, -, -⟩
          subst hv
          iunfold connMethodsOk at Hok
          icases Hok with ⟨-, -, -, -, #HCl, -⟩
          wp_auto
          wp_bind (App (Val #(methods iv.ty go!"Close" iv.v)) (Val #()))
          iunfold errMethodOk at HCl
          iapply HCl
          · itrivial
          iintro !> %err2 -
          wp_auto
          wp_for_post
          iframe
          iexists _
          iexact c
        · -- drained
          wp_auto
          wp_for_post
          wp_for_post
          iframe
          iexists _, _
          rw [show sint.nat (i + W64 1) = sint.nat i + 1 by word]
          iframe
          ipureintro; word
      · simp only [Hif, _root_.decide_false, Bool.false_eq_true, ↓reduceIte]
        wp_auto
        iapply HΦ
        iframe He Htok
    · wp_auto
      wp_for_post
      iframe
      iexists n
      iframe

end proof

end EtcdGrove
end Perennial
