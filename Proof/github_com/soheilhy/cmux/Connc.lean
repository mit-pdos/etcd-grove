/-
**A mux listener's channel of connections** (`cmux.isConnc`): made, sent to by a goroutine of `Serve` (which holds one of
the permits `γs` counts), received from until it is closed and drained, closed once no permit is left.
-/
module

public import Proof.github_com.soheilhy.cmux.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net github_com.soheilhy

section connc
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.soheilhy.cmux.Assumptions]
variable [π : NetProtoGS]

theorem cmux.connc_alloc (ch : Loc) (γ : ChanNames) (γs : GName) (C : GoInterface → IProp GF) :
    isChan ch γ GoInterface ∗ ownChan γ GoInterface (.Buffered []) ⊢
      |={⊤}=> ∃ γc : GName, cmux.isConnc ch γ γs γc C ∗ ghostVar γc 1 () := by
  iintro ⟨#Hch, Hoc⟩
  imod ghostVar_alloc (GF := GF) () with ⟨%γc, Hγ⟩
  imod inv_alloc nroot ⊤ (cmux.conncInv γ γs γc C) $$ [Hoc] with #Hinv
  · inext
    unfold cmux.conncInv
    iexists .Buffered []
    dsimp only
    iframe Hoc
    iapply BigSepL.bigSepL_nil.2; iempintro
  imodintro
  iexists γc
  iframe Hγ
  unfold cmux.isConnc
  iframe #

theorem cmux.connc_send_au (ch : Loc) (γ : ChanNames) (γs γc : GName) (C : GoInterface → IProp GF) (v : GoInterface)
    (Φ : IProp GF) :
    ⊢ £ 1 -∗ cmux.isConnc ch γ γs γc C -∗ ownToks γs 1 -∗ C v -∗ (ownToks γs 1 -∗ Φ) -∗ sendAu γ v Φ := by
  unfold cmux.isConnc sendAu
  iintro Hlc ⟨#Hch, #Hinv⟩ Hp HC HΦ
  iapply ncfupd_of_fupd
  iinv Hinv with Hi Hclose
  imod lc_fupd_elim_later (E := ⊤ \ ↑nroot) $$ Hlc Hi with Hi
  unfold cmux.conncInv
  icases Hi with ⟨%s, Hoc0, Hi⟩
  rcases s with buff | _ | _ | _ | _ | _ | buff
  all_goals dsimp only
  case Buffered =>
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hmask
    inext
    iexists .Buffered buff
    iframe Hoc0
    dsimp only
    iintro Hoc
    imod Hmask with -
    imod Hclose $$ [Hoc Hi HC] with -
    · inext; iexists .Buffered (buff ++ [v])
      dsimp only
      iframe Hoc
      iapply BigSepL.bigSepL_append.2
      iframe Hi
      iapply BigSepL.bigSepL_singleton.2
      iexact HC
    imodintro
    iapply HΦ $$ Hp
  case Closed =>
    icases Hi with ⟨-, #Hd, -⟩
    icombine Hd Hp gives %h
    exfalso; omega
  all_goals iexfalso; iexact Hi

theorem cmux.connc_recv_au (ch : Loc) (γ : ChanNames) (γs γc : GName) (C : GoInterface → IProp GF)
    (Φ : GoInterface → Bool → IProp GF) :
    ⊢ £ 1 -∗ cmux.isConnc ch γ γs γc C -∗ ((∀ v, C v -∗ Φ v true) ∧ Φ interface.nil false) -∗
      recvAu γ GoInterface Φ := by
  unfold cmux.isConnc recvAu
  iintro Hlc ⟨#Hch, #Hinv⟩ HΦ
  iapply ncfupd_of_fupd
  iinv Hinv with Hi Hclose
  imod lc_fupd_elim_later (E := ⊤ \ ↑nroot) $$ Hlc Hi with Hi
  unfold cmux.conncInv
  icases Hi with ⟨%s, Hoc0, Hi⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  iexists s
  iframe Hoc0
  rcases s with (_ | ⟨v0, buff⟩) | _ | _ | _ | _ | _ | (_ | ⟨v0, buff⟩)
  all_goals dsimp only
  case Buffered.nil => itrivial
  case Buffered.cons =>
    iintro Hoc
    icases BigSepL.bigSepL_cons.1 $$ Hi with ⟨HC, Hi⟩
    imod Hmask with -
    imod Hclose $$ [Hoc Hi] with -
    · inext; iexists .Buffered buff; iframe
    imodintro
    icases HΦ with ⟨HΦ, -⟩
    iapply HΦ $$ HC
  case Closed.nil =>
    iintro Hoc
    imod Hmask with -
    imod Hclose $$ [Hoc Hi] with -
    · inext; iexists .Closed []; iframe
    imodintro
    icases HΦ with ⟨-, HΦ⟩
    iexact HΦ
  case Closed.cons =>
    iintro Hoc
    icases Hi with ⟨Hi, Hd⟩
    icases BigSepL.bigSepL_cons.1 $$ Hi with ⟨HC, Hi⟩
    imod Hmask with -
    imod Hclose $$ [Hoc Hi Hd] with -
    · inext; iexists .Closed buff; dsimp only; iframe
    imodintro
    icases HΦ with ⟨HΦ, -⟩
    iapply HΦ $$ HC
  all_goals iexfalso; iexact Hi

theorem cmux.connc_close_au (ch : Loc) (γ : ChanNames) (γs γc : GName) (C : GoInterface → IProp GF) (Φ : IProp GF) :
    ⊢ £ 1 -∗ cmux.isConnc ch γ γs γc C -∗ ownTokAuthDfrac γs DFrac.discard 0 -∗ ghostVar γc 1 () -∗ Φ -∗
      closeAu γ GoInterface Φ := by
  unfold cmux.isConnc closeAu
  iintro Hlc ⟨#Hch, #Hinv⟩ #Hd Hc HΦ
  iapply ncfupd_of_fupd
  iinv Hinv with Hi Hclose
  imod lc_fupd_elim_later (E := ⊤ \ ↑nroot) $$ Hlc Hi with Hi
  unfold cmux.conncInv
  icases Hi with ⟨%s, Hoc0, Hi⟩
  rcases s with buff | _ | _ | _ | _ | _ | buff
  all_goals dsimp only
  case Buffered =>
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hmask
    inext
    iexists .Buffered buff
    iframe Hoc0
    dsimp only
    iintro Hoc
    imod Hmask with -
    imod Hclose $$ [Hoc Hi Hc] with -
    · inext; iexists .Closed buff; dsimp only; iframe; iframe #
    imodintro
    iexact HΦ
  case Closed =>
    icases Hi with ⟨-, -, Hc'⟩
    icombine Hc Hc' gives %h
    exfalso
    have h1 := h.1
    rw [Qp.le_iff, Qp.val_add, Qp.val_one] at h1
    grind
  all_goals iexfalso; iexact Hi

end connc

end EtcdGrove
end Perennial
