/-
Proof of `Spec/go_etcd_io/etcd/client/v3/kv__Do.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.kv__Do
public import Spec.go_etcd_io.etcd.client.v3.Op__IsSortOptionValid
public import Spec.go_etcd_io.etcd.client.v3.Op__toRangeRequest
public import Spec.go_etcd_io.etcd.client.v3.retryKVClient__Range
public import Spec.go_etcd_io.etcd.client.v3.retryKVClient__Put
public import Spec.go_etcd_io.etcd.client.v3.retryKVClient__DeleteRange
public import Spec.go_etcd_io.etcd.client.v3.retryKVClient__Txn
public import Spec.go_etcd_io.etcd.client.v3.Op__toTxnRequest
public import Spec.go_etcd_io.etcd.client.v3.ContextError
public import Proof.go_etcd_io.etcd.client.v3.KVMembers

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 client

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- `kv.Do` for any registered specs, retaining the reply view chosen for the retry calls. -/
theorem kv.Do.wp_proofGenericFor (fwd : Bool)
    (wp_IsSortOptionValid : Op.IsSortOptionValid.spec (GF := GF) (hG := hG))
    (wp_toRangeRequest : Op.toRangeRequest.spec (GF := GF) (hG := hG))
    (wp_retry_Range : retryKVClient.Range.specFor (GF := GF) (hG := hG) fwd)
    (wp_retry_Put : retryKVClient.Put.specFor (GF := GF) (hG := hG) fwd)
    (wp_retry_DeleteRange : retryKVClient.DeleteRange.specFor (GF := GF) (hG := hG) fwd)
    (wp_ContextError : ContextError.spec (GF := GF) (hG := hG))
    (wp_toTxnRequest : Op.toTxnRequest.specO (GF := GF) (hG := hG))
    (wp_retry_Txn : retryKVClient.Txn.specFor (GF := GF) (hG := hG) fwd) :
    kv.Do.specGFor (GF := GF) (hG := hG) fwd := by
  intro api conn addr ci om cd opv o Sp Qp Sr Qr Sd Qd Ψr Ψp St Qt Ψt W Ψd
  wp_start as ⟨Hlt, #Hkv, #Hom, #Hctx, #Hce, #Hat, Hrun⟩
  iunfold kvObjAtC at Hkv
  icases Hkv with ⟨%rkv, %sl, #Hremote, #Hrkv, #Hconn, #Hcopts, #Hco⟩
  iunfold callOptsAt at Hco
  icases Hco with ⟨%vs, #Hsl, %Hcap, #Hok, %Hsc⟩
  ihave Hat' := Hat
  iunfold opFullAt at Hat'
  icases Hat' with ⟨-, -, %Hf2, -, -⟩
  obtain ⟨ht, -⟩ := Hf2
  wp_auto
  rw [ht]
  by_cases h4 : o.t = W64 4
  · -- (#101 item 8) a transaction: `kv.remote.Txn(ctx, op.toTxnRequest(), kv.callOpts...)`
    simp only [h4, ↓reduceIte]
    icases Hrun with ⟨Hti, Hrun⟩
    iunfold opTxnIs at Hti
    icases Hti with ⟨%ts, %es, Hot, %Htx⟩
    iunfold doRunTxnGen at Hrun
    icases Hrun with ⟨#Hrpc, Hpre, %Hsz⟩
    wp_auto
    wp_apply wp_toTxnRequest opv o W.cmps ts es $$ [Hot] as %r ⟨%v, Hr, #Hfr, %Huf⟩
    · iframe #
      iframe Hot
      ipureintro
      intro x hx
      simp only [OpT.leaves, List.mem_append] at hx
      rcases hx with hx | hx
      · exact OpT.txnOps_leaves' ts _ Htx.1 x hx
      · exact OpT.txnOps_leaves' es _ Htx.2 x hx
    have hw : (⟨W.cmps, OpT.wireL ts, OpT.wireL es⟩ : TxnModel) = txnWireOf W := by
      simp only [txnWireOf, OpT.wireL_txnOps ts _ Htx.1, OpT.wireL_txnOps es _ Htx.2]
    rw [hw]
    ihave Hrun' : reqPre conn go!"/etcdserverpb.KV/Txn" addr vs
        (attemptPre conn om St (txnWireOf W) Qt Ψt) $$ [Hpre]
    · iapply kvReqPre_conn api rkv conn go!"/etcdserverpb.KV/Txn" (.inr (.inr rfl)) addr vs _ Hsc $$ [Hpre]
      iframe Hremote Hrkv Hpre
    wp_apply wp_retry_Txn rkv conn addr St Qt ci om cd r v (txnWireOf W) sl vs Ψt $$ [Hlt Hr Hrun']
      as %resp %err ⟨Hlt, -, Hres, Heo⟩
    · iframe #
      iframe
      ipureintro; exact ⟨Huf, Hsz.1.wire_lt, Hsz.2⟩
    iunfold txnCallOutFor at Hres
    icases Hres with (⟨%Herr, Hm⟩ | ⟨%Herr, #Hse, #Hcl⟩)
    · subst Herr
      wp_auto
      iapply HΦ
      iframe Hlt
      isplitl []
      · ipureintro; exact ⟨rfl, rfl, rfl⟩
      isplitl []
      · iintro %h; exact absurd rfl h
      unfold txnCallOutFor
      ileft
      isplitl []
      · ipureintro; rfl
      iexact Hm
    · obtain ⟨Hne, Hce', Hnull⟩ := Herr
      cases err with
      | nil => exact absurd rfl Hne
      | ok ei =>
        wp_auto
        ihave Heo1 := Heo $$ %(by simp)
        iunfold ifcErrOut at Heo1
        icases Heo1 with ⟨%d, #Hd, Heo1⟩
        wp_apply wp_ContextError ci cd (GoInterface.ok ei) d $$ [$Hse $Hd] as %err' ⟨%Herr', #Hse', #Hclw, #Hd', -⟩
        · iframe #; ipureintro; exact fun _ => Hce'
        ihave #Hcl' := Hclw $$ Hcl
        iapply HΦ
        iframe Hlt
        isplitl []
        · ipureintro; exact ⟨rfl, rfl, rfl⟩
        isplitl [Heo1]
        · iintro %h
          icases Hd' with (Hd' | #hctx)
          · icases Hd' with (%hd | #Hd2)
            · exact absurd hd (by simp)
            ileft
            iapply (ifcErrOut_intro _ _ _ _ d) $$ Hd2 Heo1
          · iright
            iexact hctx
        unfold txnCallOutFor
        iright
        iframe #
        ipureintro
        exact ⟨(Herr'.2 (by simp)).1, (Herr'.2 (by simp)).2, rfl⟩
  simp only [h4, ↓reduceIte]
  icases Hrun with ⟨Hrun, %Hsz⟩
  iunfold doRunGen at Hrun
  icases Hrun with (⟨%Ht, #Hsn, #Hrpc, #Hrun⟩ | ⟨%Hp, #Hrpc, Hrun⟩ | ⟨%Hd, #Hrpc, Hrun⟩)
  · -- a range
    rw [Ht]
    wp_auto
    wp_apply wp_IsSortOptionValid opv o $$ []
    · iframe #
    cases hsv : sortValid o
    · -- an invalid sort option: `rpctypes.ErrInvalidSortOption`
      have hss : o.base.sortSet = true := by
        cases h : o.base.sortSet
        · simp [sortValid, h] at hsv
        · rfl
      simp only [sortNamesIf, hss, ↓reduceIte]
      ihave #Hsn' := Hsn
      iunfold sortNamesOk at Hsn'
      icases Hsn' with ⟨⟨%e, #He, %Hev, #Hse, #Hcl⟩, -, -⟩
      wp_auto
      ihave ⟨%mC, #HmC⟩ := go_etcd_io.etcd.cache.v3.statusErrOk_descIs _ $$ Hse
      wp_apply wp_ContextError ci cd e mC $$ [$Hse $HmC] as %err' ⟨%Herr', #Hse', #Hclw, -⟩
      · iframe #; ipureintro; exact fun _ => Hev.2
      ihave #Hcl' := Hclw $$ Hcl
      iapply HΦ
      iframe Hlt
      isplitr
      · iright
        isplitl []
        · iintro %h; exact absurd h.2.2 (by simp)
        · isplitl []
          · iintro %h; first | exact absurd (h.1.symm.trans Ht) (by decide) | exact absurd h.1 (by decide)
          · iintro %h; first | exact absurd (h.1.symm.trans Ht) (by decide) | exact absurd h.1 (by decide)
      unfold doOutFor
      simp only [Ht, ↓reduceIte]
      isplitl []
      · ipureintro
        refine ⟨rfl, ?_, ?_, ?_⟩ <;>
          (first | exact .inr rfl | (left; assumption))
      unfold rangeCallOutFor
      iright
      iframe #
      ipureintro
      exact ⟨(Herr'.2 Hev.1).1, (Herr'.2 Hev.1).2, rfl⟩
    wp_auto
    wp_apply wp_toRangeRequest opv o $$ [] as %r ⟨%req, Hr, #Hk, #He, %Hreq⟩
    · iframe #; ipureintro; exact Ht
    obtain ⟨Hreq, Hunk⟩ := Hreq
    ihave #Hrun' : □ ▷ attemptPre conn om Sr (rangeReqOp req o.key o.base.rangeEnd) Qr Ψr $$ []
    · rw [Hreq]; iexact Hrun
    wp_apply wp_retry_Range rkv conn addr Sr Qr ci om cd r req o.key o.base.rangeEnd sl vs Ψr $$ [Hlt Hr]
      as %resp %err ⟨Hlt, -, Hres, Heo⟩
    · iframe #
      iframe
      isplitl []
      · ipureintro; exact Hcap
      ipureintro; exact ⟨Hunk, Hsz.range_lt req⟩
    iunfold rangeCallOutFor at Hres
    icases Hres with (⟨%Herr, Hm⟩ | ⟨%Herr, #Hse, #Hcl⟩)
    · subst Herr
      wp_auto
      iapply HΦ
      iframe Hlt
      isplitr
      · iright
        isplitl []
        · iintro %h; exact absurd rfl h.2.1
        · isplitl []
          · iintro %h; exact absurd rfl h.2
          · iintro %h; exact absurd rfl h.2
      unfold doOutFor
      simp only [Ht, ↓reduceIte]
      isplitl []
      · ipureintro
        refine ⟨rfl, ?_, ?_, ?_⟩ <;>
          (first | exact .inr rfl | (left; assumption))
      unfold rangeCallOutFor
      ileft
      iframe Hm
      ipureintro; rfl
    · obtain ⟨Hne, Hce', Hnull⟩ := Herr
      cases err with
      | nil => exact absurd rfl Hne
      | ok ei =>
        wp_auto
        ihave Heo1 := Heo $$ %(by simp)
        iunfold ifcErrOutA at Heo1
        icases Heo1 with ⟨%d, #Hd, Heo1⟩
        wp_apply wp_ContextError ci cd (GoInterface.ok ei) d $$ [$Hse $Hd] as %err' ⟨%Herr', #Hse', #Hclw, #Hd', -⟩
        · iframe #; ipureintro; exact fun _ => Hce'
        ihave #Hcl' := Hclw $$ Hcl
        iapply HΦ
        iframe Hlt
        isplitl [Heo1]
        · icases Hd' with (Hd' | #hctx)
          · icases Hd' with (%hd | #Hd2)
            · exact absurd hd (by simp)
            iright
            isplitl [Heo1]
            · iintro -
              iapply (ifcErrOutA_intro _ _ _ _ d) $$ Hd2 Heo1
            · isplitl []
              · iintro %h; first | exact absurd (h.1.symm.trans Ht) (by decide) | exact absurd h.1 (by decide)
              · iintro %h; first | exact absurd (h.1.symm.trans Ht) (by decide) | exact absurd h.1 (by decide)
          · ileft; iexact hctx
        unfold doOutFor
        simp only [Ht, ↓reduceIte]
        isplitl []
        · ipureintro
          refine ⟨rfl, ?_, ?_, ?_⟩ <;>
          (first | exact .inr rfl | (left; assumption))
        unfold rangeCallOutFor
        iright
        iframe #
        ipureintro
        exact ⟨(Herr'.2 (by simp)).1, (Herr'.2 (by simp)).2, rfl⟩
  · -- a put
    rw [Hp]
    wp_auto
    ihave Hat' := Hat
    iunfold opFullAt at Hat'
    icases Hat' with ⟨Hat0, #Hkey, %Hf2, #Hval, -⟩
    iunfold opAt at Hat0
    icases Hat0 with ⟨%Hf, -⟩
    unfold OpFields at Hf
    obtain ⟨-, hpk, -⟩ := Hf
    obtain ⟨-, -, -, -, hlease, hiv, hil, -⟩ := Hf2
    ihave Hrun' : reqPre conn go!"/etcdserverpb.KV/Put" addr vs (attemptPre conn om Sp (putReqOp
        { state' := zeroValDef, Key' := opv.key', Value' := opv.val', Lease' := opv.leaseID',
          PrevKv' := opv.prevKV', IgnoreValue' := opv.ignoreValue',
          IgnoreLease' := opv.ignoreLease', unknownFields' := slice.nil, sizeCache' := 0 }
        o.key o.val) Qp Ψp) $$ [Hrun]
    · simp only [putReqOp, putWireOf, hlease, hpk, hiv, hil]
      iapply kvReqPre_conn api rkv conn go!"/etcdserverpb.KV/Put" (.inl rfl) addr vs _ Hsc $$ [Hrun]
      iframe Hremote Hrkv Hrun
    wp_apply wp_retry_Put rkv conn addr Sp Qp ci om cd _ _ o.key o.val sl vs Ψp $$ [Hlt «$r0» Hrun']
      as %resp %err ⟨Hlt, -, Hres, Heo⟩
    · iframe #
      iframe
      try (simp only []; iframe #)
      try (ipureintro; exact ⟨trivial, Hsz.put_lt _⟩)
    iunfold putCallOutFor at Hres
    icases Hres with (⟨%Herr, Hm⟩ | ⟨%Herr, #Hse, #Hcl⟩)
    · subst Herr
      wp_auto
      iapply HΦ
      iframe Hlt
      isplitr
      · iright
        isplitl []
        · iintro %h; exfalso
          first | exact absurd (h.1.symm.trans Hp) (by decide) | exact absurd (h.1.symm.trans Hp.1) (by decide) | exact absurd h.1 (by decide)
        · isplitl []
          · iintro %h; exact absurd rfl h.2
          · iintro %h; first | exact absurd (h.1.symm.trans Hp) (by decide) | exact absurd h.1 (by decide)
      unfold doOutFor
      rw [Hp]; simp only [show (W64 2 = W64 1) = False by decide, ↓reduceIte]
      isplitl []
      · ipureintro
        refine ⟨rfl, ?_, ?_, ?_⟩ <;>
          (first | exact .inr rfl | (left; assumption))
      unfold putCallOutFor
      ileft
      iframe Hm
      ipureintro; rfl
    · obtain ⟨Hne, Hce', Hnull⟩ := Herr
      cases err with
      | nil => exact absurd rfl Hne
      | ok ei =>
        wp_auto
        ihave Heo1 := Heo $$ %(by simp)
        iunfold ifcErrOutA at Heo1
        icases Heo1 with ⟨%d, #Hd, Heo1⟩
        wp_apply wp_ContextError ci cd (GoInterface.ok ei) d $$ [$Hse $Hd] as %err' ⟨%Herr', #Hse', #Hclw, #Hd', -⟩
        · iframe #; ipureintro; exact fun _ => Hce'
        ihave #Hcl' := Hclw $$ Hcl
        iapply HΦ
        iframe Hlt
        isplitl [Heo1]
        · icases Hd' with (Hd' | #hctx)
          · icases Hd' with (%hd | #Hd2)
            · exact absurd hd (by simp)
            iright
            isplitl []
            · iintro %h; exfalso
              first | exact absurd (h.1.symm.trans Hp) (by decide) | exact absurd (h.1.symm.trans Hp.1) (by decide) | exact absurd h.1 (by decide)
            · isplitl [Heo1]
              · iintro -
                iapply (ifcErrOutA_intro _ _ _ _ d) $$ Hd2 Heo1
              · iintro %h; first | exact absurd (h.1.symm.trans Hp) (by decide) | exact absurd h.1 (by decide)
          · ileft; iexact hctx
        unfold doOutFor
        rw [Hp]; simp only [show (W64 2 = W64 1) = False by decide, ↓reduceIte]
        isplitl []
        · ipureintro
          refine ⟨rfl, ?_, ?_, ?_⟩ <;>
          (first | exact .inr rfl | (left; assumption))
        unfold putCallOutFor
        iright
        iframe #
        ipureintro
        exact ⟨(Herr'.2 (by simp)).1, (Herr'.2 (by simp)).2, rfl⟩

  · -- a delete
    rw [Hd]
    wp_auto
    ihave Hat' := Hat
    iunfold opFullAt at Hat'
    icases Hat' with ⟨Hat0, #Hkey, -, -, -⟩
    iunfold opAt at Hat0
    icases Hat0 with ⟨%Hf, #Hend⟩
    unfold OpFields at Hf
    obtain ⟨-, hpk, -⟩ := Hf
    ihave Hrun' : reqPre conn go!"/etcdserverpb.KV/DeleteRange" addr vs (attemptPre conn om Sd (deleteReqOp
        { state' := zeroValDef, Key' := opv.key', RangeEnd' := opv.end', PrevKv' := opv.prevKV',
          unknownFields' := slice.nil, sizeCache' := 0 }
        o.key o.base.rangeEnd) Qd Ψd) $$ [Hrun]
    · simp only [deleteReqOp, deleteWireOf, hpk]
      iapply kvReqPre_conn api rkv conn go!"/etcdserverpb.KV/DeleteRange" (.inr (.inl rfl)) addr vs _ Hsc $$ [Hrun]
      iframe Hremote Hrkv Hrun
    wp_apply wp_retry_DeleteRange rkv conn addr Sd Qd ci om cd _ _ o.key o.base.rangeEnd sl vs Ψd
      $$ [Hlt «$r0» Hrun'] as %resp %err ⟨Hlt, -, Hres, Heo⟩
    · iframe #
      iframe
      try (simp only []; iframe #)
      try (ipureintro; exact ⟨trivial, Hsz.delete_lt _⟩)
    iunfold deleteCallOutFor at Hres
    icases Hres with (⟨%Herr, Hm⟩ | ⟨%Herr, #Hse, #Hcl⟩)
    · subst Herr
      wp_auto
      iapply HΦ
      iframe Hlt
      isplitr
      · iright
        isplitl []
        · iintro %h; exfalso
          first | exact absurd (h.1.symm.trans Hd) (by decide) | exact absurd (h.1.symm.trans Hd.1) (by decide) | exact absurd h.1 (by decide)
        · isplitl []
          · iintro %h; first | exact absurd (h.1.symm.trans Hd) (by decide) | exact absurd h.1 (by decide)
          · iintro %h; exact absurd rfl h.2
      unfold doOutFor
      rw [Hd]; simp only [show (W64 3 = W64 1) = False by decide,
        show (W64 3 = W64 2) = False by decide, ↓reduceIte]
      isplitl []
      · ipureintro
        refine ⟨rfl, ?_, ?_, ?_⟩ <;>
          (first | exact .inr rfl | (left; exact ⟨fun h => absurd (h.symm.trans Hd) (by decide), fun h => absurd (h.symm.trans Hd) (by decide)⟩))
      unfold deleteCallOutFor
      ileft
      iframe Hm
      ipureintro; rfl
    · obtain ⟨Hne, Hce', Hnull⟩ := Herr
      cases err with
      | nil => exact absurd rfl Hne
      | ok ei =>
        wp_auto
        ihave Heo1 := Heo $$ %(by simp)
        iunfold ifcErrOutA at Heo1
        icases Heo1 with ⟨%d, #Hd2, Heo1⟩
        wp_apply wp_ContextError ci cd (GoInterface.ok ei) d $$ [$Hse $Hd2] as %err' ⟨%Herr', #Hse', #Hclw, #Hd', -⟩
        · iframe #; ipureintro; exact fun _ => Hce'
        ihave #Hcl' := Hclw $$ Hcl
        iapply HΦ
        iframe Hlt
        isplitl [Heo1]
        · icases Hd' with (Hd' | #hctx)
          · icases Hd' with (%hd | #Hd3)
            · exact absurd hd (by simp)
            iright
            isplitl []
            · iintro %h; first | exact absurd (h.1.symm.trans Hd) (by decide) | exact absurd h.1 (by decide)
            isplitl []
            · iintro %h; first | exact absurd (h.1.symm.trans Hd) (by decide) | exact absurd h.1 (by decide)
            · iintro -
              iapply (ifcErrOutA_intro _ _ _ _ d) $$ Hd3 Heo1
          · ileft; iexact hctx
        unfold doOutFor
        rw [Hd]; simp only [show (W64 3 = W64 1) = False by decide,
          show (W64 3 = W64 2) = False by decide, ↓reduceIte]
        isplitl []
        · ipureintro
          refine ⟨rfl, ?_, ?_, ?_⟩ <;>
          (first | exact .inr rfl | (left; exact ⟨fun h => absurd (h.symm.trans Hd) (by decide), fun h => absurd (h.symm.trans Hd) (by decide)⟩))
        unfold deleteCallOutFor
        iright
        iframe #
        ipureintro
        exact ⟨(Herr'.2 (by simp)).1, (Herr'.2 (by simp)).2, rfl⟩

/-- `kv.Do` for any specs registered at the connection (`doRunGen`): `doOut`. -/
theorem kv.Do.wp_proofGeneric
    (wp_IsSortOptionValid : Op.IsSortOptionValid.spec (GF := GF) (hG := hG))
    (wp_toRangeRequest : Op.toRangeRequest.spec (GF := GF) (hG := hG))
    (wp_retry_Range : retryKVClient.Range.spec (GF := GF) (hG := hG))
    (wp_retry_Put : retryKVClient.Put.spec (GF := GF) (hG := hG))
    (wp_retry_DeleteRange : retryKVClient.DeleteRange.spec (GF := GF) (hG := hG))
    (wp_ContextError : ContextError.spec (GF := GF) (hG := hG))
    (wp_toTxnRequest : Op.toTxnRequest.specO (GF := GF) (hG := hG))
    (wp_retry_Txn : retryKVClient.Txn.spec (GF := GF) (hG := hG)) :
    kv.Do.specG (GF := GF) (hG := hG) :=
  kv.Do.wp_proofGenericFor false wp_IsSortOptionValid wp_toRangeRequest wp_retry_Range wp_retry_Put
    wp_retry_DeleteRange wp_ContextError wp_toTxnRequest wp_retry_Txn

/-- `kv.Do` on a `*kv` of the members (D44): `kv.Do.wp_proofGeneric` at the members' specs, registered
by `isKV`'s registrations (`kvRegs_rpcRange`, ...) and met by the caller's side (`rangeSpec_of`,
...). -/
theorem kv.Do.wp_members
    (wp_IsSortOptionValid : Op.IsSortOptionValid.spec (GF := GF) (hG := hG))
    (wp_toRangeRequest : Op.toRangeRequest.spec (GF := GF) (hG := hG))
    (wp_retry_Range : retryKVClient.Range.spec (GF := GF) (hG := hG))
    (wp_retry_Put : retryKVClient.Put.spec (GF := GF) (hG := hG))
    (wp_retry_DeleteRange : retryKVClient.DeleteRange.spec (GF := GF) (hG := hG))
    (wp_ContextError : ContextError.spec (GF := GF) (hG := hG))
    (wp_toTxnRequest : Op.toTxnRequest.specO (GF := GF) (hG := hG))
    (wp_retry_Txn : retryKVClient.Txn.spec (GF := GF) (hG := hG)) :
    kv.Do.specM (GF := GF) (hG := hG) := by
  intro api ms ci cd opv o c F Q
  iintro %Φ ⟨#Pc, Hlt, #Hkv, #Hctx, #Hce, Hat, Hrun, %Hsz⟩ HΦ
  -- (#101 item 8) not a transaction: `doRunM`'s cases are a range, a put and a delete
  by_cases h4 : o.t = W64 4
  · iunfold doRunM at Hrun
    icases Hrun with (⟨%Ht, -⟩ | ⟨%Hp, -⟩ | ⟨%Hd, -⟩)
    · exact absurd (Ht.symm.trans h4) (by decide)
    · exact absurd (Hp.1.symm.trans h4) (by decide)
    · exact absurd (Hd.symm.trans h4) (by decide)
  ihave #HctxO := ctxOk_outgoingC ci cd $$ Hctx
  iunfold metadata.outgoingCtxOkC at HctxO
  icases HctxO with ⟨%om, #Hom⟩
  iunfold isKV at Hkv
  icases Hkv with ⟨#Hobj, #Hregs⟩
  icases (kvObjAt_conn api (ms.map SrvAt.addr)).1 $$ Hobj with ⟨%conn, #Hobj⟩
  -- the plain specs at every metadata (`GrpcSpec.md`)
  iapply (kv.Do.wp_proofGeneric wp_IsSortOptionValid wp_toRangeRequest wp_retry_Range wp_retry_Put
    wp_retry_DeleteRange wp_ContextError wp_toTxnRequest wp_retry_Txn api conn (ms.map SrvAt.addr) ci om cd opv o
    (GrpcSpec.md (kvPutSpec ms)) (putAns ms F (putWireOf o) Q)
    (GrpcSpec.md (kvRangeSpec ms)) (rangeAns ms c F (rangeWireOf o) Q)
    (GrpcSpec.md (kvDeleteSpec ms)) (delAns ms F (deleteWireOf o) Q) (fun _ => iprop(True))
    (fun _ => iprop(True)) (fun _ _ _ _ => iprop(False)) (fun _ => iprop(True)) (fun _ => iprop(True))
    TxnModel.empty (fun _ => iprop(True))) $$ [Hlt Hat Hrun]
  · simp only [h4, ↓reduceIte]
    iframe #
    iframe Hlt Hat
    isplitl [Hrun]; rotate_left
    · ipureintro; exact Hsz
    iunfold doRunM at Hrun
    unfold doRunGen
    icases Hrun with (⟨%Ht, #Hsn, #Hk, #Hu⟩ | ⟨%Hp, #HF, Hu⟩ | ⟨%Hd, #HF, Hu⟩)
    · ileft
      isplitl []
      · ipureintro; exact Ht
      iframe Hsn
      isplitl []
      · iapply (isGrpcRpcs_md _ _ _).1; iapply (kvRegs_rpcRange ms) $$ Hregs
      imodintro
      inext
      iapply (attemptPre_md conn om (kvRangeSpec ms) (rangeWireOf o)
        (rangeAns ms c F (rangeWireOf o) Q))
      iapply (rangeSpec_of ms c F (rangeWireOf o) Q)
      iframe Hk Hu
    · iright
      ileft
      isplitl []
      · ipureintro; exact Hp.1
      isplitl []
      · iapply (isGrpcRpcs_md _ _ _).1; iapply (kvRegs_rpcPut ms) $$ Hregs
      iapply (kvReqPre_wand api (ms.map SrvAt.addr) (floorsAt ms F) _ _
        ((putSpec_of ms F (putWireOf o) Q Hp.2).trans
          (attemptPre_md conn om (kvPutSpec ms) _ _)))
      iframe HF Hu
    · iright
      iright
      isplitl []
      · ipureintro; exact Hd
      isplitl []
      · iapply (isGrpcRpcs_md _ _ _).1; iapply (kvRegs_rpcDelete ms) $$ Hregs
      iapply (kvReqPre_wand api (ms.map SrvAt.addr) (floorsAt ms F) _ _
        ((deleteSpec_of ms F (deleteWireOf o) Q).trans
          (attemptPre_md conn om (kvDeleteSpec ms) _ _)))
      iframe HF Hu
  inext
  simp only [h4, ↓reduceIte]
  iintro %r %err ⟨Hlt, -, Hout⟩
  iapply HΦ $$ [Hlt Hout]
  iframe Hlt Hout

/-- `kv.Do` on a `*kv` of etcd's KV `γ` (D44; stage A, 2026-11-27): `kv.Do.wp_proofGeneric` at the
view specs its endpoints register (`isKv`, `kvRegsV_rpcRange`, ...), met by the caller's update at
`γ` (`rangePre_V`, `putPre_V`, `delPre_V`); the reply facts are the specs' (`putStOk`, ...). -/
theorem kv.Do.wp_proof
    (wp_IsSortOptionValid : Op.IsSortOptionValid.spec (GF := GF) (hG := hG))
    (wp_toRangeRequest : Op.toRangeRequest.spec (GF := GF) (hG := hG))
    (wp_retry_Range : retryKVClient.Range.spec (GF := GF) (hG := hG))
    (wp_retry_Put : retryKVClient.Put.spec (GF := GF) (hG := hG))
    (wp_retry_DeleteRange : retryKVClient.DeleteRange.spec (GF := GF) (hG := hG))
    (wp_ContextError : ContextError.spec (GF := GF) (hG := hG))
    (wp_toTxnRequest : Op.toTxnRequest.specO (GF := GF) (hG := hG))
    (wp_retry_Txn : retryKVClient.Txn.spec (GF := GF) (hG := hG)) :
    kv.Do.spec (GF := GF) (hG := hG) := by
  intro api γ wl dup ci cd opv o W Q
  iintro %Φ ⟨#Pc, Hlt, #Hkv, #Hctx, #Hce, Hat, Hrun⟩ HΦ
  ihave #HctxO := ctxOk_outgoingC ci cd $$ Hctx
  iunfold metadata.outgoingCtxOkC at HctxO
  icases HctxO with ⟨%om, #Hom⟩
  iunfold isKvW at Hkv
  icases Hkv with ⟨%addrs, #Hobj, #Hregs, #Hnr⟩
  icases (kvObjAt_conn api addrs).1 $$ Hobj with ⟨%conn, #Hobj⟩
  by_cases h4 : o.t = W64 4
  · -- (#101 item 8) a transaction: `kv.Do.wp_proofGeneric` at the bounded view's `Txn` spec, as `txn.Commit.wp_proofO`'s
    simp only [h4, ↓reduceIte]
    icases Hrun with ⟨#Hti, Hu⟩
    iunfold txnCommitPre at Hu
    icases Hu with ⟨%Hp, %Hw, Hu, %Hsz⟩
    ihave Hu := (or_mono_right (intuitionisticallyIf_mono (or_mono_right (or_mono_right (sep_mono_right
      (writeAu_told γ (.txn (txnWireOf W)) Q)))))) $$ Hu
    ihave Hu := txnAu_updR dup γ (txnWireOf W) Q $$ Hu
    iapply (kv.Do.wp_proofGeneric wp_IsSortOptionValid wp_toRangeRequest wp_retry_Range wp_retry_Put
      wp_retry_DeleteRange wp_ContextError wp_toTxnRequest wp_retry_Txn api conn addrs ci om cd opv o
      (fun _ _ _ _ => iprop(False)) (fun _ => iprop(False))
      (fun _ _ _ _ => iprop(False)) (fun _ => iprop(False))
      (fun _ _ _ _ => iprop(False)) (fun _ => iprop(False)) (fun _ => iprop(True)) (fun _ => iprop(True))
      (etcdTxnSpecVW γ wl) (txnStOk γ (txnWireOf W) Q) (txnErrV (txnWireOf W) Q) W
      (fun _ => iprop(True))) $$ [Hlt Hat Hu]
    · simp only [h4, ↓reduceIte]
      iframe #
      iframe Hlt Hat
      unfold doRunTxnGen
      isplitl []
      · iapply (kvRegsVW_rpcTxn addrs γ wl) $$ Hregs
      isplitl [Hu]
      · iapply (kvReqPre_of_upd api addrs dup _ _
          (txnPre_VW conn om γ wl (txnWireOf W) Q Hp Hw))
        isplitl []
        · iexact Hnr
        · iexact Hu
      ipureintro; exact ⟨Hsz, Hp⟩
    inext
    simp only [h4, ↓reduceIte]
    iintro %r %err ⟨Hlt, %Hnil, Heo, Hout⟩
    iapply HΦ
    iframe Hlt
    isplitl []
    · ipureintro; exact Hnil
    unfold doTxnOut
    iunfold txnCallOut at Hout
    icases Hout with (⟨%Herr, Hm⟩ | ⟨%Herr, #Hse, #Hcl⟩)
    · ileft
      isplitr
      · ipureintro; exact Herr
      icases Hm with ⟨%m, Hm, Hs⟩
      iunfold txnStOk at Hs
      icases Hs with ⟨%σ, HQ, %Hs, #Hrv⟩
      iexists m, σ
      iframe Hm HQ Hrv
      ipureintro; exact Hs
    · iright
      isplitr
      · ipureintro; exact ⟨Herr.1, Herr.2.2⟩
      isplitr
      · unfold kvErr
        iframe #
        ipureintro; exact Herr.2.1
      -- (kvscw, #84) the error's description: the view's refusal outcome at it (`txnErrV`) if it is a
      -- handler's, for a client that sends a write once
      iintro %hdup
      subst hdup
      ihave #Hnr' := kvDupNR_noRefusal addrs go!"/etcdserverpb.KV/Txn" (.inr (.inr rfl)) $$ Hnr
      ihave ⟨%d, #Hd, Wd⟩ : iprop(∃ d : GoString, go_etcd_io.etcd.cache.v3.descIs err d ∗
          (⌜d ∈ handlerDescs⌝ -∗ txnErrV (txnWireOf W) Q d)) $$ [Heo]
      · ihave Heo := Heo $$ %Herr.1
        icases Heo with (Heo | #Hc)
        · iunfold ifcErrOut at Heo
          icases Heo with ⟨%d, #Hd, Heo⟩
          iexists d
          iframe Hd
          iintro %hdh
          iapply Heo $$ %kvMethod_txn Hnr' %hdh
        · ihave ⟨%m, #Hm, %hm⟩ := ctxErrIs_descOut err Herr.2.1 $$ Hc
          iexists m
          iframe Hm
          iintro %hdh
          exact absurd hdh hm
      iexists d
      iframe Hd
      by_cases hdh : d ∈ handlerDescs
      · ihave H := Wd $$ %hdh
        iunfold txnErrV at H
        iexact H
      · isplit
        · iintro %he
          subst he
          exact absurd keyNotFoundDesc_mem_handlerDescs hdh
        · ipureintro
          rintro (he | he) <;> subst he
          · exact absurd dupKeyDesc_mem_handlerDescs hdh
          · exact absurd tooManyOpsDesc_mem_handlerDescs hdh
  simp only [h4, ↓reduceIte]
  icases Hrun with ⟨Hrun, %Hsz⟩
  iapply (kv.Do.wp_proofGeneric wp_IsSortOptionValid wp_toRangeRequest wp_retry_Range wp_retry_Put
    wp_retry_DeleteRange wp_ContextError wp_toTxnRequest wp_retry_Txn api conn addrs ci om cd opv o
    (etcdPutSpecVW γ wl) (putStOk γ (putWireOf o) Q)
    (etcdRangeSpecV γ) (rangeStOk γ (rangeWireOf o) Q)
    (etcdDeleteSpecVW γ wl) (delStOk (deleteWireOf o) Q) (fun _ => iprop(True))
    (putErrV (putWireOf o) Q) (fun _ _ _ _ => iprop(False)) (fun _ => iprop(True)) (fun _ => iprop(True))
    W (fun _ => iprop(True))) $$ [Hlt Hat Hrun]
  · simp only [h4, ↓reduceIte]
    iframe #
    iframe Hlt Hat
    isplitl [Hrun]; rotate_left
    · ipureintro; exact Hsz
    iunfold doRunOk at Hrun
    unfold doRunGen
    icases Hrun with (⟨%Ht, #Hsn, #Hu⟩ | ⟨%Hp, Hu⟩ | ⟨%Hd, Hu⟩)
    · ileft
      isplitl []
      · ipureintro; exact Ht
      iframe Hsn
      isplitl []
      · iapply (kvRegsVW_rpcRange addrs γ wl) $$ Hregs
      ihave #Hu := readAu_upd γ (rangeWireOf o) Q $$ Hu
      imodintro
      inext
      iapply (rangePre_V conn om γ (rangeWireOf o) Q) $$ Hu
    · iright
      ileft
      isplitl []
      · ipureintro; exact Hp.1
      isplitl []
      · iapply (kvRegsVW_rpcPut addrs γ wl) $$ Hregs
      ihave Hu := writeUpd_of_if dup _ _ .rfl $$ Hu
      iapply (kvReqPre_of_upd api addrs dup _ _
        (putPre_VW conn om γ wl (putWireOf o) Q Hp.2.1 Hp.2.2))
      isplitl []
      · iexact Hnr
      · iexact Hu
    · iright
      iright
      isplitl []
      · ipureintro; exact Hd.1
      isplitl []
      · iapply (kvRegsVW_rpcDelete addrs γ wl) $$ Hregs
      ihave Hu := writeAu_upd dup γ _ Q $$ Hu
      iapply (kvReqPre_of_upd api addrs dup _ _
        (delPre_VW conn om γ wl (deleteWireOf o) Q Hd.2))
      isplitl []
      · iexact Hnr
      · iexact Hu
  inext
  simp only [h4, ↓reduceIte]
  iintro %r %err ⟨Hlt, Heo, Hout⟩
  iapply HΦ
  iframe Hlt Hout
  -- (kvscw, #84) a failed put's description, at key-not-found's the update fired at a refused state
  icases Heo with (#Hc | ⟨-, Hp, -⟩)
  · ileft; iexact Hc
  iright
  iintro %h
  obtain ⟨ht, hdup, hne⟩ := h
  subst hdup
  ihave Hp := Hp $$ %(⟨ht, hne⟩)
  ihave Hp := ifcErrOutA_out $$ Hp
  iunfold ifcErrOut at Hp
  icases Hp with ⟨%d, #Hd, Hp⟩
  iexists d
  iframe Hd
  ihave #Hnr' := kvDupNR_noRefusal addrs go!"/etcdserverpb.KV/Put" (.inl rfl) $$ Hnr
  by_cases hdh : d ∈ handlerDescs
  · ihave H := Hp $$ %kvMethod_put Hnr' %hdh
    iunfold putErrV at H
    iexact H
  · isplitr
    · ipureintro
      constructor <;> (intro he; subst he)
      · exact hdh dupKeyDesc_mem_handlerDescs
      · exact hdh tooManyOpsDesc_mem_handlerDescs
    iintro %hd
    subst hd
    exact absurd keyNotFoundDesc_mem_handlerDescs hdh

end proof

end EtcdGrove
end Perennial
