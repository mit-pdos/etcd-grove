/-
The proof of `closeDoneChans`: under the mutex, each channel that is open is closed.
-/
module

public import Spec.github_com.soheilhy.cmux.cMux__closeDoneChans
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock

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

/-- The `select` that closes the channel `d` unless it is closed: `dflt`, its default case, closes it. -/
theorem cmux.closeIfOpen (d : Loc) (dflt : Expr) (R : IProp GF) :
    cmux.donecSt d ∗ R ∗ (∀ γ : ChanNames, R -∗ ownBroadcastChan d γ iprop(True) .Pending -∗
        WP dflt {{ v, ⌜v = executeVal⌝ ∗ R ∗ cmux.donecSt d }}) ⊢
      WP (App (Val (GoInstruction SelectStmt)) (Val (SelectStmtClausesV (some dflt)
        [(CommClause (RecvCase (go.GoType.StructType []) (Val #d)) (Lam "$recvVal" (App (Val doExecute) (Val #()))))])))
      {{ v, ⌜v = executeVal⌝ ∗ R ∗ cmux.donecSt d }} := by
  iintro ⟨Hd, HR, Hdef⟩
  iunfold cmux.donecSt at Hd
  icases Hd with ⟨%γ, (Hd | #Hd)⟩
  · wp_apply_core chan.wp_select_nonblocking_alt [ownBroadcastChan d γ iprop(True) .Pending] R $$ [Hd] HR [Hdef]
    · iapply BigSepL2.bigSepL2_singleton.2
      iintro HR
      simp only [chan.nonblockingAltClausePre]
      iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, d, γ
      isplitr
      · ipureintro; rfl
      ihave #Hch := ownBroadcastChan_is_chan $$ Hd
      iframe Hch
      iapply ownBroadcastChan_nonblocking_receive $$ Hd
      isplit
      · itrivial
      · iintro H
        iframe
    · iintro HR H
      ihave H := BigSepL.bigSepL_singleton.1 $$ H
      iapply Hdef $$ %γ HR H
  · wp_apply_core chan.wp_select_nonblocking_alt [iprop(False)] R $$ [] HR []
    · iapply BigSepL2.bigSepL2_singleton.2
      iintro HR
      simp only [chan.nonblockingAltClausePre]
      iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, d, γ
      isplitr
      · ipureintro; rfl
      isplitr
      · iapply ownBroadcastChan_is_chan $$ Hd
      iapply ownBroadcastChan_nonblocking_receive $$ Hd
      isplit
      · iintro -
        wp_auto
        iframe HR
        isplitr
        · (first | itrivial | (ipureintro; rfl))
        unfold cmux.donecSt
        iexists γ
        iright; iexact Hd
      · itrivial
    · iintro - H
      ihave H := BigSepL.bigSepL_singleton.1 $$ H
      iexfalso; iexact H

theorem cmux.cMux.closeDoneChans.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG)) :
    cmux.cMux.closeDoneChans.spec (GF := GF) (hG := hG) := by
  intro m
  wp_start as #Hcl
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  iunfold cmux.muxClosable at Hcl
  icases Hcl with ⟨%l, %la, %P, %Q, %γs, %donec, %es, #HM⟩
  iunfold cmux.isMux at HM
  icases HM with ⟨%sls, %γm, #Hf, #Hsls, #Hes, -, #Hmu⟩
  iunfold cmux.muxFields at Hf
  icases Hf with ⟨%errh, %γd, -, -, -, -, #Hdonec, -⟩
  wp_apply wp_with_defer as %defer defer
  wp_apply wp_Lock $$ [$Hmu] as ⟨Hlk, Hds⟩
  unfold cmux.donecs
  icases BigSepL.bigSepL_cons.1 $$ Hds with ⟨Hd0, Hds⟩
  wp_bind (App (Val (GoInstruction SelectStmt)) _)
  iapply wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ m_ptr ↦ m ∗ cmux.donecSt donec)) $$ [Hd0 m]
  · iapply cmux.closeIfOpen
    iframe Hd0 m
    iintro %γ m H
    wp_auto
    wp_apply wp_broadcast_chan_close donec γ _ $$ [$H] as H
    · imodintro; itrivial
    (try wp_auto)
    iframe m
    isplitr
    · (first | itrivial | (ipureintro; rfl))
    unfold cmux.donecSt
    iexists γ
    iright; iexact H
  iintro %v ⟨%hv, m, Hd0⟩
  subst hv
  wp_auto
  ihave HI : (∃ (i : w64) (e0 : cmux.matchersListener), "i" ∷ i_ptr ↦ i ∗ "sl" ∷ sl_ptr ↦ e0 ∗
    "Hds" ∷ ([∗list] d ∈ es.map (fun e => e.l'.donec'), cmux.donecSt d) ∗ "%Hi" ∷ ⌜0 ≤ sint.Z i⌝ : IProp GF)
    $$ [i sl Hds]
  · iexists _, _
    iframe
    ipureintro; decide
  ihave %hl := ownSlice_len $$ Hes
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
    have Hdi : (es.map (fun e => e.l'.donec'))[sint.nat i]? = some e.l'.donec' := by
      rw [List.getElem?_map, Hei]; rfl
    icases BigSepL.bigSepL_lookup_acc Hdi $$ Hds with ⟨Hd0, Hds⟩
    wp_bind (App (Val (GoInstruction SelectStmt)) _)
    iapply wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ sl_ptr ↦ e ∗ cmux.donecSt e.l'.donec')) $$ [Hd0 sl]
    · iapply cmux.closeIfOpen
      iframe Hd0 sl
      iintro %γ sl H
      wp_auto
      wp_apply wp_broadcast_chan_close e.l'.donec' γ _ $$ [$H] as H
      · imodintro; itrivial
      (try wp_auto)
      iframe sl
      isplitr
      · (first | itrivial | (ipureintro; rfl))
      unfold cmux.donecSt
      iexists γ
      iright; iexact H
    iintro %v ⟨%hv, sl, Hd0⟩
    subst hv
    (try wp_auto)
    ihave Hds := Hds $$ Hd0
    have hset : (es.map (fun e => e.l'.donec')).set (sint.nat i) e.l'.donec' = es.map (fun e => e.l'.donec') := by
      obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp Hdi
      rw [← he]; exact List.set_getElem_self hlt
    rw [hset]
    wp_for_post
    iframe
    iexists _, _
    iframe
    ipureintro; word
  · simp only [Hif, _root_.decide_false, Bool.false_eq_true, ↓reduceIte]
    wp_auto
    wp_apply wp_Unlock $$ [$Hmu $Hlk Hd0 Hds]
    · inext
      iapply BigSepL.bigSepL_cons.2
      iframe Hd0 Hds
    (try wp_auto)
    iapply HΦ; itrivial

end proof

end EtcdGrove
end Perennial
