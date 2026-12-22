/-
Proof of `Spec/go_etcd_io/etcd/client/v3/namespace/kvPrefix__Do.lean`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.client.v3.namespace.kvPrefix__Do
public import Spec.go_etcd_io.etcd.client.v3.namespace.kvPrefix__prefixOp
public import Spec.go_etcd_io.etcd.client.v3.namespace.kvPrefix__unprefixGetResponse
public import Spec.go_etcd_io.etcd.client.v3.namespace.kvPrefix__unprefixPutResponse
public import Spec.go_etcd_io.etcd.client.v3.namespace.kvPrefix__unprefixDeleteResponse
public import Spec.go_etcd_io.etcd.client.v3.OpResponse__Get
public import Spec.go_etcd_io.etcd.client.v3.Op__KeyBytes
public import Spec.go_etcd_io.etcd.client.v3.OpResponse__Put
public import Spec.go_etcd_io.etcd.client.v3.OpResponse__Del
public import Proof.go_etcd_io.etcd.client.v3.namespace.Keys
public import Spec.go_etcd_io.etcd.client.v3.namespace.kvPrefix__unprefixTxnResponse
public import Spec.go_etcd_io.etcd.client.v3.Op__IsTxn
public import Spec.go_etcd_io.etcd.client.v3.OpResponse__Txn
public import Proof.go_etcd_io.etcd.client.v3.namespace.TxnPfx
public import Proof.go_etcd_io.etcd.client.v3.namespace.TxnKeys

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 client

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.client.v3.«namespace».Assumptions]

theorem kvPrefix.Do.wp_proof
    (wp_KeyBytes : Op.KeyBytes.spec (GF := GF) (hG := hG))
    (wp_prefixOp : kvPrefix.prefixOp.spec (GF := GF) (hG := hG))
    (wp_RGet : OpResponse.Get.spec (GF := GF) (hG := hG))
    (wp_RPut : OpResponse.Put.spec (GF := GF) (hG := hG))
    (wp_RDel : OpResponse.Del.spec (GF := GF) (hG := hG))
    (wp_unprefixG : kvPrefix.unprefixGetResponse.spec (GF := GF) (hG := hG))
    (wp_unprefixP : kvPrefix.unprefixPutResponse.spec (GF := GF) (hG := hG))
    (wp_unprefixD : kvPrefix.unprefixDeleteResponse.spec (GF := GF) (hG := hG))
    (wp_IsTxn : Op.IsTxn.spec (GF := GF) (hG := hG))
    (wp_RTxn : OpResponse.Txn.spec (GF := GF) (hG := hG))
    (wp_unprefixT : kvPrefix.unprefixTxnResponse.spec (GF := GF) (hG := hG)) :
    kvPrefix.Do.spec (GF := GF) (hG := hG) := by
  intro kv v p q γ wl dup
  iintro ⟨#Hns, #Hcl, #HKV, #Hq, #HDo, %Hpq⟩
  iunfold kvViewDo
  iintro !> %ctx %cd %opv %o %W %Q %Φ !> ⟨Hlt, #Hctx, #Hce, #Hat, Hpre⟩ HΦ
  by_cases ht4 : o.t = W64 4
  rotate_left
  · -- a range, a put or a delete
    simp only [ht4, ↓reduceIte]
    icases Hpre with ⟨Hrun, %Hpre⟩
    obtain ⟨Hk, Hsz⟩ := Hpre
    ihave ⟨%Hts, Hrun⟩ := doRunOk_t γ wl dup _ Q $$ Hrun
    have Ht' : o.t = W64 1 ∨ o.t = W64 2 ∨ o.t = W64 3 := Hts
    try dsimp only
    wp_method_call
    wp_call
    wp_auto
    wp_apply wp_KeyBytes $$ [$op $Hat] as %ksl ⟨op, #Hk⟩
    ihave %Hkl := ownSlice_len _ _ _ $$ Hk
    have hk0 : decide (ksl.len = W64 0) = false := by
      have := List.length_pos_iff.2 Hk
      apply decide_eq_false; intro h
      have h1 := Hkl.1; rw [h] at h1; word
    simp only [hk0]
    try wp_auto
    have hlb : OpT.lenBnd q.length (.leaf o) :=
      OpT.lenBnd_of_pfxSizeOk (p ++ q) q.length (by simp) (.leaf _) Hsz
    ihave #Hleaf : opTAtC (GF := GF) false opv (.leaf o) $$ []
    · iapply (opTAtC_leaf (GF := GF) opv _).2
      iframe #
      ipureintro; rcases Ht' with h | h | h <;> rw [h] <;> decide
    wp_apply wp_prefixOp kv q opv (.leaf o) $$ [$Hq $Hleaf] as %op' #Hop'
    · iframe #; ipureintro; exact ⟨Hpq, hlb⟩
    simp only [OpT.pfx] at *
    icases (opTAtC_leaf (GF := GF) op' _).1 $$ Hop' with ⟨#Hf', -⟩
    try wp_auto
    iunfold kvViewDo at HDo
    have ht4' : (o.pfx q).t ≠ W64 4 := ht4
    wp_apply HDo $$ %ctx %cd %op' %(o.pfx q) %W %Q [$Hlt Hrun] as %r %err ⟨Hlt, Hout⟩
    · simp only [ht4', ht4, ↓reduceIte]
      iframe #
      rw [OpFull.pfx_append]
      isplitl
      · iexact Hrun
      ipureintro
      refine ⟨?_, Hsz⟩
      simp [OpFull.pfx, Hk]
    simp only [ht4', ht4, ↓reduceIte]
    ihave ⟨%Hon, Hout⟩ := doOutV_others (GF := GF) $$ Hout
    have HonO : doOthersNil o r := Hon
    obtain ⟨-, Hng, Hnp, Hnd⟩ := id HonO
    rcases Ht' with Ht | Ht | Ht
    · -- a range
      have ht' : (o.pfx q).t = W64 1 := Ht
      ihave Hout := (doOutV_get (GF := GF) ht') $$ Hout
      iunfold getOutV at Hout
      rw [OpFull.pfx_append]
      icases Hout with (⟨%Herr, %m, Hm, Hst⟩ | ⟨%Herr, #Hke⟩)
      · subst Herr
        try wp_auto
        icases (rangeStOk_keys (GF := GF) γ (p ++ q) o Q m) $$ Hst with ⟨Hst, %Hkeys⟩
        iunfold rangeRespMsgK at Hm
        icases Hm with ⟨#Hrecv, %ksl, %ps, #Hkf, #Hsl, Hks⟩
        ihave %Hnn : ⌜r.get' ≠ null⌝ $$ [Hrecv]
        · iunfold rangeRespRecv at Hrecv
          icases Hrecv with ⟨%h, -⟩
          ipureintro; exact h
        wp_apply wp_RGet $$ [$r] as r
        simp only [show decide (r.get' = null) = false from decide_eq_false Hnn]
        try simp only [decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.true_eq_false, ↓reduceIte]
        try wp_auto
        wp_apply wp_RGet $$ [$r] as r
        try wp_auto
        wp_apply wp_unprefixG kv r.get' q ksl ps ((m.unpfx p.length).kvs) $$ [$Hq $Hkf $Hsl $Hks] as Hks
        · iframe #
          ipureintro
          exact map_unpfx_keysGe p q m.kvs Hkeys
        try wp_auto
        iapply HΦ
        iframe Hlt
        iapply (doOutV_intro_get (GF := GF) Ht HonO)
        unfold getOutV
        ileft
        isplitr
        · ipureintro; rfl
        iexists m
        iframe Hst
        unfold rangeRespMsgK
        simp only [List.length_append, rangeRespRecv_unpfx, RangeRespM.unpfx_kvs, EtcdKv.map_unpfx_unpfx] at *
        isplitr
        · iexact Hrecv
        iexists ksl, ps
        iframe #
        iexact Hks
      · obtain ⟨Hne, Hnull⟩ := Herr
        obtain ⟨e, rfl⟩ : ∃ e, err = GoInterface.ok e := by
          cases err with
          | nil => exact absurd rfl Hne
          | ok e => exact ⟨e, rfl⟩
        try wp_auto
        iapply HΦ
        iframe Hlt
        iapply (doOutV_intro_get (GF := GF) Ht HonO)
        unfold getOutV
        iright
        iframe #
        ipureintro; exact ⟨Hne, Hnull⟩
    · -- a put
      have ht' : (o.pfx q).t = W64 2 := Ht
      have hg : r.get' = null := Hng.resolve_left (by rw [Ht]; decide)
      ihave Hout := (doOutV_put (GF := GF) ht') $$ Hout
      iunfold putOutV at Hout
      rw [OpFull.pfx_append]
      icases Hout with (⟨%Herr, %m, Hm, Hst⟩ | ⟨%Herr, #Hke, Hd⟩)
      · subst Herr
        try wp_auto
        icases (putStOk_keys (GF := GF) γ (p ++ q) o Q m) $$ Hst with ⟨Hst, %Hkeys⟩
        rw [putRespMsgK_eq] at *
        icases Hm with ⟨%Hnn, %h, %pk, #Hh, #Hhdr, #Hpk, Hprev⟩
        wp_apply wp_RGet $$ [$r] as r
        simp only [hg]
        try simp only [decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.true_eq_false, ↓reduceIte]
        try wp_auto
        wp_apply wp_RPut $$ [$r] as r
        simp only [show decide (r.put' = null) = false from decide_eq_false Hnn]
        try simp only [decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.true_eq_false, ↓reduceIte]
        try wp_auto
        wp_apply wp_RPut $$ [$r] as r
        try wp_auto
        wp_apply wp_unprefixP kv r.put' q pk ((m.unpfx p.length).prev) $$ [$Hq $Hpk $Hprev] as Hprev
        · iframe #
          ipureintro
          intro w hw
          simp only [PutRespM.unpfx_prev, Option.mem_def, Option.map_eq_some_iff] at hw
          obtain ⟨u, hu, rfl⟩ := hw
          exact unpfx_keysGe p q u (Hkeys u hu)
        try wp_auto
        iapply HΦ
        iframe Hlt
        iapply (doOutV_intro_put (GF := GF) Ht HonO)
        unfold putOutV
        ileft
        isplitr
        · ipureintro; rfl
        iexists m
        iframe Hst
        rw [putRespMsgK_eq]
        simp only [List.length_append, PutRespM.unpfx_prev, PutRespM.unpfx_hdr, Option.map_map,
          Function.comp_def, EtcdKv.unpfx_unpfx] at *
        isplitr
        · ipureintro; exact Hnn
        iexists h, pk
        iframe #
        iexact Hprev
      · obtain ⟨Hne, Hnull⟩ := Herr
        obtain ⟨e, rfl⟩ : ∃ e, err = GoInterface.ok e := by
          cases err with
          | nil => exact absurd rfl Hne
          | ok e => exact ⟨e, rfl⟩
        try wp_auto
        iapply HΦ
        iframe Hlt
        iapply (doOutV_intro_put (GF := GF) Ht HonO)
        unfold putOutV
        iright
        iframe #
        isplitr
        · ipureintro; exact ⟨Hne, Hnull⟩
        iexact Hd
    · -- a delete
      have ht1 : (o.pfx q).t ≠ W64 1 := by show o.t ≠ W64 1; rw [Ht]; decide
      have ht2 : (o.pfx q).t ≠ W64 2 := by show o.t ≠ W64 2; rw [Ht]; decide
      have hg : r.get' = null := Hng.resolve_left ht1
      have hp : r.put' = null := Hnp.resolve_left ht2
      ihave Hout := (doOutV_del (GF := GF) ht1 ht2) $$ Hout
      iunfold delOutV at Hout
      rw [OpFull.pfx_append]
      icases Hout with (⟨%Herr, %m, Hm, Hst⟩ | ⟨%Herr, #Hke⟩)
      · subst Herr
        try wp_auto
        icases (delStOk_keys (GF := GF) (p ++ q) o Q m) $$ Hst with ⟨Hst, %Hkeys⟩
        iunfold delRespMsgK at Hm
        icases Hm with ⟨%Hnn, %h, %psl, %ps, #Hh, #Hhdr, #Hdel, #Hkf, #Hsl, Hks⟩
        wp_apply wp_RGet $$ [$r] as r
        simp only [hg]
        try simp only [decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.true_eq_false, ↓reduceIte]
        try wp_auto
        wp_apply wp_RPut $$ [$r] as r
        simp only [hp]
        try simp only [decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.true_eq_false, ↓reduceIte]
        try wp_auto
        wp_apply wp_RDel $$ [$r] as r
        simp only [show decide (r.del' = null) = false from decide_eq_false Hnn]
        try simp only [decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.true_eq_false, ↓reduceIte]
        try wp_auto
        wp_apply wp_RDel $$ [$r] as r
        try wp_auto
        wp_apply wp_unprefixD kv r.del' q psl ps ((m.unpfx p.length).prevs) $$ [$Hq $Hkf $Hsl $Hks] as Hks
        · iframe #
          ipureintro
          exact map_unpfx_keysGe p q m.prevs Hkeys
        try wp_auto
        iapply HΦ
        iframe Hlt
        iapply (doOutV_intro_del (GF := GF) (o := o) ht1 ht2 HonO)
        unfold delOutV
        ileft
        isplitr
        · ipureintro; rfl
        iexists m
        iframe Hst
        unfold delRespMsgK
        simp only [List.length_append, DelRespM.unpfx_prevs, DelRespM.unpfx_hdr, DelRespM.unpfx_deleted,
          EtcdKv.map_unpfx_unpfx] at *
        isplitr
        · ipureintro; exact Hnn
        iexists h, psl, ps
        iframe #
        iexact Hks
      · obtain ⟨Hne, Hnull⟩ := Herr
        obtain ⟨e, rfl⟩ : ∃ e, err = GoInterface.ok e := by
          cases err with
          | nil => exact absurd rfl Hne
          | ok e => exact ⟨e, rfl⟩
        try wp_auto
        iapply HΦ
        iframe Hlt
        iapply (doOutV_intro_del (GF := GF) (o := o) ht1 ht2 HonO)
        unfold delOutV
        iright
        iframe #
        ipureintro; exact ⟨Hne, Hnull⟩
  -- a transaction (#101 item 8): not refused (`IsTxn`), `prefixOp`'s `OpTxn` of the prefixed comparisons and
  -- branches (`OpT.pfx`), the inner view's `Do` of the transaction `W.pfx q` at `p` (`(W.pfx q).pfx p =
  -- W.pfx (p ++ q)`), then `unprefixTxnResponse` of the reply's `txn` field (as `txnPrefix.Commit`'s proof)
  simp only [ite_eq_left ht4]
  icases Hpre with ⟨#HT, Hc⟩
  iunfold opTxnIsP at HT
  icases HT with ⟨%ts, %es, #Htr, %Hts⟩
  obtain ⟨Hts1, Hes1, Hsz⟩ := Hts
  try dsimp only
  wp_method_call
  wp_call
  wp_auto
  wp_apply wp_KeyBytes $$ [$op $Hat] as %ksl ⟨op, #Hk⟩
  by_cases hk : ksl.len = W64 0
  case' pos =>
    have hk1 : decide (ksl.len = W64 0) = true := decide_eq_true hk
    simp only [hk1]
    try wp_auto
    wp_apply wp_IsTxn $$ [$op $Hat] as op
    simp only [show decide (o.t = W64 4) = true from decide_eq_true ht4]
    try simp only [decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.true_eq_false, ↓reduceIte]
    try wp_auto
  case' neg =>
    have hk0 : decide (ksl.len = W64 0) = false := decide_eq_false hk
    simp only [hk0]
    try simp only [decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.true_eq_false, ↓reduceIte]
    try wp_auto
  all_goals
    have hlb : OpT.lenBnd q.length (.txn o W.cmps ts es) :=
      OpT.lenBnd_of_pfxSizeOk (p ++ q) q.length (by simp) _ Hsz
    wp_apply wp_prefixOp kv q opv (.txn o W.cmps ts es) $$ [$Hq $Htr] as %op' #Hop'
    · iframe #; ipureintro; exact ⟨Hpq, hlb⟩
    have hpt : (OpT.txn o W.cmps ts es).pfx q =
        .txn OpFull.txnInit (W.pfx q).cmps (OpT.pfxL q ts) (OpT.pfxL q es) := by
      simp only [OpT.pfx, TxnModel.pfx]
    have hsz' : OpT.pfxSizeOk p (.txn OpFull.txnInit (W.pfx q).cmps (OpT.pfxL q ts) (OpT.pfxL q es)) := by
      rw [← hpt]; exact OpT.pfxSizeOk_pfx p q _ Hsz
    have hts' : OpT.txnOps (OpT.pfxL q ts) = some (W.pfx q).thenOps := by
      rw [OpT.txnOps_pfxL, Hts1]; rfl
    have hes' : OpT.txnOps (OpT.pfxL q es) = some (W.pfx q).elseOps := by
      rw [OpT.txnOps_pfxL, Hes1]; rfl
    have Ht0 : OpFull.txnInit.t = W64 4 := rfl
    rw [hpt]
    ihave #Hf' : opFullAt (GF := GF) op' OpFull.txnInit $$ [Hop']
    · iunfold opTAtC at Hop'
      icases Hop' with ⟨#Hf, -⟩
      iexact Hf
    try wp_auto
    iunfold kvViewDo at HDo
    wp_apply HDo $$ %ctx %cd %op' %OpFull.txnInit %(W.pfx q) %Q [$Hlt Hc] as %r %err ⟨Hlt, Hout⟩
    · simp only [ite_eq_left Ht0]
      iframe #
      rw [TxnModel.pfx_append]
      isplitr
      · iunfold opTxnIsP
        iexists (OpT.pfxL q ts), (OpT.pfxL q es)
        iframe #
        ipureintro; exact ⟨hts', hes', hsz'⟩
      iexact Hc
    try simp only [ite_eq_left Ht0]
    icases Hout with ⟨%Hn, Hout⟩
    obtain ⟨hg, hp, hd⟩ := Hn
    iunfold txnOutV at Hout
    simp only [TxnModel.pfx_append]
    icases Hout with (⟨%Herr, %m, %σ, Hm, HQ, %Hfacts, Hlb⟩ | ⟨%Herr, Hke, Hd⟩)
    · subst Herr
      try wp_auto
      iunfold txnRespMsgK at Hm
      simp only [TxnRespM.unpfx]
      icases Hm with ⟨%Hnn, %h, %sl, %ps, #Hh, #Hhdr, #Hsucc, #Hrs, #Hsl, Hks⟩
      wp_apply wp_RGet $$ [$r] as r
      simp only [hg]
      try simp only [decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.true_eq_false, ↓reduceIte]
      try wp_auto
      wp_apply wp_RPut $$ [$r] as r
      simp only [hp]
      try simp only [decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.true_eq_false, ↓reduceIte]
      try wp_auto
      wp_apply wp_RDel $$ [$r] as r
      simp only [hd]
      try simp only [decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.true_eq_false, ↓reduceIte]
      try wp_auto
      wp_apply wp_RTxn $$ [$r] as r
      simp only [show decide (r.txn' = null) = false from decide_eq_false Hnn]
      try simp only [decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.true_eq_false, ↓reduceIte]
      try wp_auto
      wp_apply wp_RTxn $$ [$r] as r
      try wp_auto
      have hkeys : OpRespM.keysGeL q.length (OpRespM.unpfxL p.length m.resps) :=
        OpRespM.keysGeL_unpfxL p q m.resps
          (txnResp_keysPfx (p ++ q) _ σ.kvs _ (txnWire_pfx_under (p ++ q) W) m.succeeded m.resps
            Hfacts.1 Hfacts.2.1)
      wp_apply wp_unprefixT kv r.txn' q sl ps (OpRespM.unpfxL p.length m.resps) $$ [$Hq $Hrs $Hsl $Hks] as Hks
      · iframe #
        ipureintro; exact hkeys
      try wp_auto
      iapply HΦ
      iframe Hlt
      isplitr
      · ipureintro; exact ⟨hg, hp, hd⟩
      iunfold txnOutV
      ileft
      isplitr
      · ipureintro; rfl
      iexists m, σ
      iframe HQ Hlb
      isplitl
      · iunfold txnRespMsgK
        simp only [TxnRespM.unpfx, List.length_append, ← OpRespM.unpfxL_unpfxL]
        isplitr
        · ipureintro; exact Hnn
        iexists h, sl, ps
        iframe #
        iexact Hks
      · ipureintro; exact Hfacts
    · obtain ⟨Hne, Hnull⟩ := Herr
      obtain ⟨e, rfl⟩ : ∃ e, err = GoInterface.ok e := by
        cases err with
        | nil => exact absurd rfl Hne
        | ok e => exact ⟨e, rfl⟩
      try wp_auto
      iapply HΦ
      iframe Hlt
      isplitr
      · ipureintro; exact ⟨hg, hp, hd⟩
      iunfold txnOutV
      iright
      isplitr
      · ipureintro; exact ⟨Hne, Hnull⟩
      isplitl [Hke]
      · iexact Hke
      iexact Hd

end proof

end EtcdGrove
end Perennial
