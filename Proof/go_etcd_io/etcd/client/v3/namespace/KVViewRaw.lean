/-
Lean-first (no Rocq counterpart).

# The raw `*kv` is the view at the empty prefix (#100, 2026-12-19)

`client.kvViewRaw_law_of`: `kvViewRaw.law` (`KVView.lean`) from the raw client's specs, taken as hypotheses
(`kv.Get.specO`, `kv.Put.specO`, `kv.Delete.specO`, `kv.Do.spec`, `kv.Txn.spec`, `txn.If`/`Then`/`Else.spec`,
`txn.Commit.specO`; linked in `KVViewRawLinked.lean`, `kvViewRaw_law_holds`). At the empty prefix the view's
requests and replies are the raw ones (`KVViewLaws.lean`: `OpFull.pfx_nil`, `RangeRespM.unpfx_zero`, ...);
what is left is the reply's ownership. A range's reply is owned with its `Kvs` cells
(`rangeRespMsgO`), which the view gives up to the read-only slice (`rangeRespMsgO_K`); the other replies are the
view's already (`putRespMsgK`, `delRespMsgK`, `txnRespMsgK`). A `Do`'s reply is the unary call's
(`rangeCallOut`, `putCallOut`, `deleteCallOut`), its error a client error (`kvErr`), a failed put's description
from `kv.Do.spec`'s (or, for a context error, no handler's: `ctxErrIs_descOut`). The view's transaction
builder is the raw one (`txnObjAt`), its `Commit` without the leased writing arm.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.namespace.KVViewLaws
public import Spec.go_etcd_io.etcd.client.v3.kv__GetO
public import Spec.go_etcd_io.etcd.client.v3.kv__PutO
public import Spec.go_etcd_io.etcd.client.v3.kv__DeleteO
public import Spec.go_etcd_io.etcd.client.v3.kv__Do
public import Spec.go_etcd_io.etcd.client.v3.kv__Txn
public import Spec.go_etcd_io.etcd.client.v3.txn__If
public import Spec.go_etcd_io.etcd.client.v3.txn__Then
public import Spec.go_etcd_io.etcd.client.v3.txn__Else
public import Spec.go_etcd_io.etcd.client.v3.txn__CommitO
public import Proof.go_etcd_io.etcd.client.v3.KVMembers

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

namespace client

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **A range's owned reply gives the view's** (its `Kvs` slice persisted, the elements' `Key` fields kept). -/
theorem rangeRespMsgO_K (l : Loc) (m : RangeRespM) :
    rangeRespMsgO (GF := GF) l m ⊢ |==> rangeRespMsgK l m := by
  unfold rangeRespMsgO rangeRespKvsOwn rangeRespMsgK
  iintro ⟨Hr, %sl, %ps, #HK, Hsl, Hkvs⟩
  imod ownSlice_persist _ _ _ $$ Hsl with #Hsl
  imodintro
  iframe Hr
  iexists sl, ps
  iframe #
  iexact Hkvs

/-- The endpoints' client object of `isKvW`. -/
theorem isKvW_obj (api : Loc) (γ : KVNames) (wl : Option KVWl) (dup : Bool) :
    isKvW (GF := GF) api γ wl dup ⊢ ∃ addrs : List GoString, kvObjAt api addrs := by
  iintro #H
  iunfold isKvW at H
  icases H with ⟨%addrs, #Ho, -, -⟩
  iexists addrs
  iexact Ho

/-- **A unary range's answer is the view's get at the empty prefix**. -/
theorem rangeCallOut_getOutV (γ : KVNames) (o : OpFull) (Q : KVState → IProp GF) (resp : Loc) (err : GoInterface) :
    rangeCallOut (rangeStOk γ (rangeWireOf o) Q) resp err ⊢ |==> getOutV γ [] o Q resp err := by
  unfold rangeCallOut getOutV
  simp only [OpFull.pfx_nil, List.length_nil, RangeRespM.unpfx_zero]
  iintro (⟨%He, %m, Hm, Hs⟩ | ⟨%He, #Hse, #Hcl⟩)
  · imod rangeRespMsgO_K _ _ $$ Hm with Hm
    imodintro
    ileft
    isplitl []
    · ipureintro; exact He
    iexists m
    iframe Hm Hs
  · imodintro
    iright
    isplitl []
    · ipureintro; exact ⟨He.1, He.2.2⟩
    unfold kvErr
    iframe #
    ipureintro; exact He.2.1

/-- **A unary put's answer is the view's put at the empty prefix**, the failed put's description `kv.Do.spec`'s
(or a context error's, no handler's). -/
theorem putCallOut_putOutV (γ : KVNames) (dup : Bool) (o : OpFull) (Q : KVState → IProp GF) (resp : Loc)
    (err : GoInterface) (ht : o.t = W64 2) :
    (go_etcd_io.etcd.cache.v3.ctxErrIs err ∨
        (⌜o.t = W64 2 ∧ dup = false ∧ err ≠ GoInterface.nil⌝ -∗
          ∃ d : GoString, go_etcd_io.etcd.cache.v3.descIs err d ∗
            ⌜d ≠ go_etcd_io.etcd.cache.v3.dupKeyDesc ∧ d ≠ go_etcd_io.etcd.cache.v3.tooManyOpsDesc⌝ ∗
            (⌜d = go_etcd_io.etcd.cache.v3.keyNotFoundDesc⌝ -∗
              ∃ σ : KVState, Q σ ∗ ⌜putRefusedAt (putWireOf o) σ⌝))) ∗
      putCallOut (putStOk γ (putWireOf o) Q) resp err ⊢ putOutV γ dup [] o Q resp err := by
  unfold putCallOut putOutV
  simp only [OpFull.pfx_nil, List.length_nil, PutRespM.unpfx_zero]
  iintro ⟨Heo, (⟨%He, %m, Hm, Hs⟩ | ⟨%He, #Hse, #Hcl⟩)⟩
  · ileft
    isplitl []
    · ipureintro; exact He
    iexists m
    iframe Hm Hs
  · obtain ⟨Hne, Hce, Hnull⟩ := He
    iright
    isplitl []
    · ipureintro; exact ⟨Hne, Hnull⟩
    isplitl []
    · unfold kvErr
      iframe #
      ipureintro; exact Hce
    iintro %hdup
    icases Heo with (#Hci | Heo)
    · ihave ⟨%d, #Hd, %hm⟩ := ctxErrIs_descOut err Hce $$ Hci
      iexists d
      iframe Hd
      isplitl []
      · ipureintro
        constructor <;> (intro he; subst he)
        · exact hm dupKeyDesc_mem_handlerDescs
        · exact hm tooManyOpsDesc_mem_handlerDescs
      iintro %he
      subst he
      exact absurd keyNotFoundDesc_mem_handlerDescs hm
    · iapply Heo
      ipureintro; exact ⟨ht, hdup, Hne⟩

/-- **A unary delete's answer is the view's delete at the empty prefix**. -/
theorem deleteCallOut_delOutV (o : OpFull) (Q : KVState → IProp GF) (resp : Loc) (err : GoInterface) :
    deleteCallOut (delStOk (deleteWireOf o) Q) resp err ⊢ delOutV [] o Q resp err := by
  unfold deleteCallOut delOutV
  simp only [OpFull.pfx_nil, List.length_nil, DelRespM.unpfx_zero]
  iintro (⟨%He, %m, Hm, Hs⟩ | ⟨%He, #Hse, #Hcl⟩)
  · ileft
    isplitl []
    · ipureintro; exact He
    iexists m
    iframe Hm Hs
  · iright
    isplitl []
    · ipureintro; exact ⟨He.1, He.2.2⟩
    unfold kvErr
    iframe #
    ipureintro; exact He.2.1

/-- **The raw `*kv` is the view at the empty prefix** (`kvViewRaw.law`, from the raw client's specs; see the
file header). -/
theorem kvViewRaw_law_of
    (wp_Get : kv.Get.specO (GF := GF) (hG := hG))
    (wp_Put : kv.Put.specO (GF := GF) (hG := hG))
    (wp_Delete : kv.Delete.specO (GF := GF) (hG := hG))
    (wp_Do : kv.Do.spec (GF := GF) (hG := hG))
    (wp_Txn : kv.Txn.spec (GF := GF) (hG := hG))
    (wp_If : txn.If.spec (GF := GF) (hG := hG))
    (wp_Then : txn.Then.spec (GF := GF) (hG := hG))
    (wp_Else : txn.Else.spec (GF := GF) (hG := hG))
    (wp_Commit : txn.Commit.specO (GF := GF) (hG := hG)) :
    kvViewRaw.law (GF := GF) (hG := hG) := by
  intro api v γ wl dup hv
  obtain ⟨vt, vv⟩ := v
  simp only [interface.mkOk, GoInterface.ok.injEq, GoInterfaceOk.mk.injEq] at hv
  obtain ⟨rfl, rfl⟩ := hv
  unfold kvViewAt kvViewGet kvViewPut kvViewDelete kvViewDo kvViewTxn txnViewSpec commitPreV txnOutV getOutV
    putOutV delOutV
  simp only [OpFull.pfx_nil, CmpModel.pfx_nil, TxnModel.pfx_nil, List.length_nil, RangeRespM.unpfx_zero,
    PutRespM.unpfx_zero, DelRespM.unpfx_zero, TxnRespM.unpfx_zero]
  iintro ⟨#Hpi, #Hkv⟩
  isplitl []
  · -- Get
    iintro !> %ctx %cd %key %sl %opts %R %Q %Φ !> ⟨Hlt, #Hctx, #Hce, #Hopts, HR, #Hsn, %Hpre, #HQ⟩ HΦ
    obtain ⟨Hnp, Ht, -, -, Hsz⟩ := Hpre
    iapply wp_fupd
    wp_apply (wp_Get api γ wl dup ctx cd key sl opts R Q) $$ [$Hlt $HR] as %resp %err ⟨Hlt, HR, Hout⟩
    · iframe #
      isplitl []
      · ipureintro; exact ⟨Hnp, Ht⟩
      ipureintro; exact Hsz
    icases Hout with (⟨%He, %m, %σ, Hm, HQσ, %Hs⟩ | Herr)
    · imod rangeRespMsgO_K _ _ $$ Hm with Hm
      imodintro
      iapply HΦ
      iframe Hlt HR
      ileft
      isplitl []
      · ipureintro; exact He
      iexists m
      iframe Hm
      unfold rangeStOk
      iexists σ
      rw [show (rangeWireOf (opGetModel key opts)).base.serializable = (opGetModel key opts).base.serializable
        from rfl]
      isplitl [HQσ]
      · iexact HQσ
      ipureintro; exact Hs
    · imodintro
      iapply HΦ
      iframe Hlt HR
      iright
      iexact Herr
  isplitl []
  · -- Put
    iintro !> %ctx %cd %key %val %sl %opts %Q %Φ !> ⟨Hlt, #Hctx, #Hce, #Hopts, %Hpre, Hau⟩ HΦ
    obtain ⟨Hnp, Ht, -, Hl, Hw, Hsz⟩ := Hpre
    ihave Hau := (intuitionisticallyIf_mono (writeAu_told γ _ Q)) $$ Hau
    wp_apply (wp_Put api γ wl dup ctx cd key val sl opts Q) $$ [$Hlt $Hau] as %resp %err ⟨Hlt, Hout⟩
    · iframe #
      isplitl []
      · ipureintro; exact ⟨Hnp, Ht, Hl, Hw⟩
      ipureintro; exact Hsz
    iapply HΦ
    iframe Hlt
    icases Hout with (⟨%He, %m, %σ, Hm, HQσ, %Hs, Hrv⟩ | Herr)
    · ileft
      isplitl []
      · ipureintro; exact He
      iexists m
      iframe Hm
      unfold putStOk
      iexists σ
      iframe HQσ Hrv
      ipureintro; exact Hs
    · iright
      iexact Herr
  isplitl []
  · -- Delete
    iintro !> %ctx %cd %key %sl %opts %Q %Φ !> ⟨Hlt, #Hctx, #Hce, #Hopts, %Hpre, Hau⟩ HΦ
    obtain ⟨Hnp, Ht, -, Hw, Hsz⟩ := Hpre
    wp_apply (wp_Delete api γ wl dup ctx cd key sl opts Q) $$ [$Hlt $Hau] as %resp %err ⟨Hlt, Hout⟩
    · iframe #
      isplitl []
      · ipureintro; exact ⟨Hnp, Ht, Hw⟩
      ipureintro; exact Hsz
    iapply HΦ
    iframe Hlt
    icases Hout with (⟨%He, %m, %σ, Hm, HQσ, %Hs⟩ | Herr)
    · ileft
      isplitl []
      · ipureintro; exact He
      iexists m
      iframe Hm
      unfold delStOk
      iexists σ
      iframe HQσ
      ipureintro; exact Hs
    · iright
      iexact Herr
  isplitl []
  · -- Do
    iintro !> %ctx %cd %op %o %W %Q %Φ !> ⟨Hlt, #Hctx, #Hce, #Hat, Hpre⟩ HΦ
    iapply wp_fupd
    by_cases ht : o.t = W64 4
    · -- a transaction (#101 item 8): `kv.Do.spec`'s transaction arm at `W` (`W.pfx [] = W`)
      simp only [ite_eq_left ht]
      icases Hpre with ⟨HT, Hc⟩
      iunfold opTxnIsP at HT
      icases HT with ⟨%ts, %es, #Htr, %Hts⟩
      wp_apply (wp_Do api γ wl dup ctx cd op o W Q) $$ [$Hlt Hc] as %r %err ⟨Hlt, Hout⟩
      · simp only [ite_eq_left ht]
        iframe #
        isplitr
        · iunfold opTxnIs
          iexists ts, es
          iframe #
          ipureintro; exact ⟨Hts.1, Hts.2.1⟩
        iunfold txnCommitPre
        iexact Hc
      simp only [ite_eq_left ht]
      icases Hout with ⟨%Hn, Hout⟩
      imodintro
      iapply HΦ
      iframe Hlt
      isplitr
      · ipureintro; exact Hn
      iunfold doTxnOut at Hout
      iexact Hout
    simp only [ht, ↓reduceIte]
    icases Hpre with ⟨Hrun, %Hok⟩
    wp_apply (wp_Do api γ wl dup ctx cd op o W Q) $$ [$Hlt Hrun] as %r %err ⟨Hlt, Hout⟩
    · simp only [ht, ↓reduceIte]
      iframe #
      isplitl [Hrun]
      · iexact Hrun
      ipureintro; exact Hok.2
    simp only [ht, ↓reduceIte]
    icases Hout with ⟨Heo, Hout⟩
    iunfold doOut at Hout
    icases Hout with ⟨%Hn, Hout⟩
    by_cases h1 : o.t = W64 1
    · simp only [h1, ↓reduceIte]
      imod rangeCallOut_getOutV γ o Q r.get' err $$ Hout with Hout
      imodintro
      iapply HΦ
      iframe Hlt
      iapply (doOutV_intro_get (γ := γ) (dup := dup) h1 Hn)
      iexact Hout
    by_cases h2 : o.t = W64 2
    · simp only [h1, ↓reduceIte]
      rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]
      imodintro
      iapply HΦ
      iframe Hlt
      iapply (doOutV_intro_put (γ := γ) (dup := dup) h2 Hn)
      iapply (putCallOut_putOutV γ dup o Q r.put' err h2)
      iframe Heo Hout
    · simp only [h1, h2, ↓reduceIte]
      imodintro
      iapply HΦ
      iframe Hlt
      iapply (doOutV_intro_del (γ := γ) (dup := dup) h1 h2 Hn)
      iapply (deleteCallOut_delOutV o Q r.del' err)
      iexact Hout
  · -- Txn
    iintro !> %ctx %cd %Φ !> ⟨#Hctx, #Hce⟩ HΦ
    ihave ⟨%addrs, #Hobj⟩ := isKvW_obj api γ wl dup $$ Hkv
    wp_apply (wp_Txn api addrs ctx cd) $$ [] as %t ⟨%tp, %Ht, Hto, #Htk⟩
    · iframe #
    subst Ht
    iapply HΦ
    iexists (fun b => txnObjAt (GF := GF) tp addrs ctx cd b)
    isplitl [Hto]
    · iexact Hto
    isplitl []
    · iintro !> %b %sl %ms %Ψ !> ⟨HB, #Hcs, %Hok⟩ HΨ
      dsimp only
      wp_apply (wp_If tp addrs ctx cd b sl ms) $$ [$HB] as HB
      · iframe #
        ipureintro; exact ⟨Hok.1, Hok.2.1, Hok.2.2.1⟩
      iapply HΨ
      iexact HB
    isplitl []
    · iintro !> %b %sl %ts %ops %Ψ !> ⟨HB, #Hos, %Hok⟩ HΨ
      dsimp only
      wp_apply (wp_Then tp addrs ctx cd b sl ts ops) $$ [$HB] as HB
      · iframe #
        ipureintro; exact ⟨OpT.sends_of_txnOps Hok.1, Hok.2.1, Hok.2.2.1⟩
      iapply HΨ
      iexact HB
    isplitl []
    · iintro !> %b %sl %ts %ops %Ψ !> ⟨HB, #Hos, %Hok⟩ HΨ
      dsimp only
      wp_apply (wp_Else tp addrs ctx cd b sl ts ops) $$ [$HB] as HB
      · iframe #
        ipureintro; exact ⟨OpT.sends_of_txnOps Hok.1, Hok.2.1⟩
      iapply HΨ
      iexact HB
    · iintro !> %b %Q %Ψ !> ⟨Hlt, HB, %Hp1, %Hp2, Hu, %Hsz⟩ HΨ
      dsimp only
      ihave Hu := (or_mono_right (intuitionisticallyIf_mono (or_mono_right (or_mono_right (sep_mono_right
        (writeAu_told γ (.txn (txnWireOf b.model)) Q)))))) $$ Hu
      iapply (wp_Commit tp addrs api γ wl dup ctx cd b Q) $$ [Hlt HB Hu] HΨ
      · iframe #
        iframe Hlt HB
        isplitl []
        · ipureintro; exact Hp1
        isplitl []
        · ipureintro; exact Hp2
        isplitl [Hu]; rotate_left
        · ipureintro; exact Hsz
        icases Hu with (%Hr | Hu)
        · ileft; ipureintro; exact Hr
        iright
        cases dup
        · simp only [intuitionisticallyIf]
          icases Hu with (H | H | H)
          · ileft; iexact H
          · iright; ileft; iexact H
          · iright; iright; ileft; iexact H
        · simp only [intuitionisticallyIf]
          icases Hu with #Hu
          imodintro
          icases Hu with (#H | #H | #H)
          · ileft; iexact H
          · iright; ileft; iexact H
          · iright; iright; ileft; iexact H

end proof

end client

end EtcdGrove
end Perennial
