/-
Proof of `Spec/go_etcd_io/etcd/client/v3/NewCtxClient.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.NewCtxClient
public import Spec.go_uber_org.zap.NewNop
public import Perennial.Proof.context.Results
public import Perennial.Proof.context.Link

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem NewCtxClient.wp_proof
    (wp_NewNop : zap.NewNop.spec (GF := GF) (hG := hG)) :
    NewCtxClient.spec (GF := GF) (hG := hG) := by
  intro ctx sl fs
  wp_start as ⟨#Hctx, #Hfs, #Hopts⟩
  ihave %Hsl := ownSlice_len _ _ _ $$ Hfs
  iapply wp_fupd
  wp_auto
  wp_bind (App (Val (@! _root_.Perennial.context.WithCancel)) _)
  iapply wp_wand (Φ := fun v => iprop(∃ (cc : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (cancel : GoFunc),
    ⌜v = PairV #(GoInterface.ok cc) #cancel⌝ ∗ context.isContext cc cd ∗ cancelAny cancel)) $$ []
  · ihave #Hctxp : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
    · iPkgInit
    icases Hctx with (#Hb | ⟨%cd, #Hc⟩)
    · wp_apply context.wp_WithCancel_ctxBg ctx iprop(True) $$ [] as %cc %γ %cancel ⟨#Hcs, #Hcc, -, -⟩
      · iframe #
      iexists cc, _, cancel
      iframe Hcc
      isplitr
      · ipureintro; rfl
      unfold cancelAny; iexists γ; iexact Hcs
    · wp_apply context.wp_WithCancel_any ctx cd $$ [] as %cc %γ %cancel ⟨#Hcs, #Hcc, -⟩
      · iframe #
      iexists cc, _, cancel
      iframe Hcc
      isplitr
      · ipureintro; rfl
      unfold cancelAny; iexists γ; iexact Hcs
  iintro %v ⟨%cc, %cd, %cancel, %Hv, #Hcc, #Hcs⟩
  subst Hv
  wp_auto
  icases typedPointsto_not_null_dup _ _ _ $$ «$r0» with ⟨«$r0», %Hcnn⟩
  generalize «$r0_ptr» = c at *
  irename «$r0» => Hcl
  iStructNamedPrefix Hcl "f"
  ihave Hlg : sync.atomic.ownPointer (hG := hG) (T' := go_uber_org.zap.Logger)
      (clientLgAddr c) (DFrac.own 1) null $$ [flg]
  · rw [sync.atomic.ownPointer_unseal]; unfold sync.atomic.ownPointerDef; iexact flg
  ihave IH : iprop(∃ (n : w64) (f0 : GoFunc) (lg : Loc),
      "i" ∷ i_ptr ↦ n ∗ "opt" ∷ opt_ptr ↦ f0 ∗
      "Hlg" ∷ sync.atomic.ownPointer (hG := hG) (T' := go_uber_org.zap.Logger) (clientLgAddr c)
        (DFrac.own 1) lg ∗ "#Hlgok" ∷ zapLoggerOrNil lg ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ (fs.length : Int)⌝) $$ [i opt Hlg]
  · iexists W64 0, _, null
    simp only [named]
    iframe
    isplitr
    · unfold zapLoggerOrNil; ileft; ipureintro; rfl
    ipureintro; exact ⟨by word, by word⟩
  wp_for IH
  wp_if_destruct
  · have Hlt : sint.nat n < fs.length := by word
    obtain ⟨f, Hfi⟩ : ∃ f, fs[sint.nat n]? = some f := ⟨_, List.getElem?_eq_getElem Hlt⟩
    have Hbnd : 0 ≤ sint.Z n ∧ sint.Z n < sint.Z sl.len := ⟨Hn.1, by word⟩
    simp only [Hbnd, and_self, ↓reduceIte]
    wp_apply wp_load_slice_index sl (sint.Z n) fs DFrac.discard f Hn.1 $$ [Hfs] as -
    · iframe #; ipureintro; exact Hfi
    ihave #Hf := BigSepL.bigSepL_lookup (Φ := fun _ f => clientOptOk (GF := GF) f) Hfi $$ Hopts
    iunfold clientOptOk at Hf
    wp_apply Hf $$ Hlg as ⟨%lg', Hlg, #Hlgok'⟩
    wp_for_post
    iframe
    iexists n + W64 1, f, lg'
    simp only [named]
    iframe
    iframe #
    ipureintro; exact ⟨by word, by word⟩
  · wp_bind (App (Val #(methods _ _ _)) (Val #()))
    iapply (sync.atomic.Pointer.wp_Load (T' := go_uber_org.zap.Logger) go_uber_org.zap.Logger.ty
      (clientLgAddr c) (DFrac.own 1))
    · iPkgInit
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hmask
    inext
    iexists lg
    iframe Hlg
    iintro Hlg
    imod Hmask with -
    imodintro
    wp_auto
    wp_join iprop(∃ lg' : Loc, c_ptr ↦ c ∗
        sync.atomic.ownPointer (hG := hG) (T' := go_uber_org.zap.Logger) (clientLgAddr c)
        (DFrac.own 1) lg' ∗ zapLoggerOk lg') at next with [Hlg c] as ⟨%lg', c, Hlg, #Hok⟩
    · by_cases hl : lg = null
      · subst hl
        wp_auto
        wp_apply wp_NewNop as %nl #Hnl
        wp_bind (App (Val #(methods _ _ _)) (Val #nl))
        iapply (sync.atomic.Pointer.wp_Store (T' := go_uber_org.zap.Logger) go_uber_org.zap.Logger.ty
          (clientLgAddr c) nl)
        · iPkgInit
        iapply fupd_mask_intro Std.LawfulSet.empty_subset
        iintro Hmask
        inext
        iexists null
        iframe Hlg
        iintro Hlg
        imod Hmask with -
        imodintro
        wp_auto
        wp_join_done
        iexists nl
        iframe
        iexact Hnl
      · rw [decide_eq_false hl]
        wp_auto
        wp_join_done
        iexists lg
        iframe
        unfold zapLoggerOrNil
        icases Hlgok with (%h | #H)
        · exact absurd h hl
        iexact H
    ipersist fconn
    ipersist fcallOpts
    ipersist fctx
    ipersist fcancel
    imod (inv_alloc clientLgN ⊤ iprop(∃ lg : Loc,
      sync.atomic.ownPointer (hG := hG) (T' := go_uber_org.zap.Logger) (clientLgAddr c)
        (DFrac.own 1) lg ∗ zapLoggerOk lg)) $$ [Hlg] with #HcLg
    · inext; iexists _; iframe Hlg; iexact Hok
    imodintro
    iapply HΦ
    unfold ctxClientCore ctxClientUnset
    iframe fKV fLease fWatcher fMaintenance fCluster fAuth
    isplitr
    · ipureintro; exact Hcnn
    isplitr
    · unfold isClientLogger; iexact HcLg
    iframe #

end proof

end EtcdGrove
end Perennial
