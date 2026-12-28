/-
**A client of etcd's KV takes rights to commit** (#102 item 14). Lean-first (no Rocq counterpart).

`isEtcdTxnKVR_of_right`: the `*kv` of a client of etcd's KV `γ.kv` meets `isEtcdTxnKVR` for every right that is one at the
adapter's model (`kmTxnRight`): the builder takes nested transactions, `Commit()` spends its caller's right, and the
caller owns the reply.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.KMTxnRight
public import Proof.go_etcd_io.etcd.client.v3.txn__Commit
public import Proof.go_etcd_io.etcd.client.v3.Link

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace client

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver

section wps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **`Commit()` with a right for its transaction.** -/
theorem kv_txn_commit_right [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (api tp : Loc)
    (addr : List GoString) (γ : KMNames) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (b : TxnBuild)
    (lo : w64) (pfx : GoString) (R : TxnRight GF) (Ψ : w64 → List EtcdKv → IProp GF) (hu : b.model.Under pfx)
    (hsz : txnSizeOk b.model) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ txnObjAt tp addr ci cd b ∗
        txnKvIs tp api ∗ isKv api γ.kv false ∗ isKvL api γ.kv none false ∗ kmReachedAt γ (W64 1) ∗
        kmTxnRight γ pfx R ∗ etcdReached (EM := etcdModelOfKV γ) lo ∗ R b.model Ψ }}
      (App (Val #(methods (txnIfaceOf tp).ty go!"Commit" (txnIfaceOf tp).v)) (Val #()))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
        txnCommitResultOWith (EM := etcdModelOfKV γ) pfx lo b.model Ψ resp err }} := by
  iintro %Φ ⟨#Pc, Hlt, Hobj, #Hkp, #Hkv, #Hwide, #H1, #Hright, #Hlo, HR⟩ HΦ
  imod km_reached_lb γ lo $$ Hlo with ⟨%l0, #Hl0, %Hll⟩
  iunfold kmReachedAt at H1
  icases H1 with ⟨%l1, #Hl1, %Hl1⟩
  ihave %Hc := mono_list_lb_valid γ.ch l0 l1 $$ Hl0 Hl1
  obtain ⟨lf, p0, p1, hlf⟩ := prefix_longer Hc
  ihave #Hlf : monoListLbOwn γ.ch lf $$ []
  · rcases hlf with rfl | rfl
    · iexact Hl0
    · iexact Hl1
  have hz1 : sint.Z (W64 1) = 1 := by word
  have hl0 := p0.length_le
  have hl1 := p1.length_le
  iunfold kmTxnRight at Hright
  ihave #HkvW := client.isKv_W api γ.kv none false $$ Hkv
  have hser := txnServedLocally_wire b.model
  icases Hright $$ %(b.model) %Ψ %lf HR Hlf with (⟨%hokT, Hau⟩ | ⟨%hrd, #Hau, HΨ⟩); rotate_left
  · -- it only reads
    obtain ⟨hro, hlin, hx⟩ := hrd
    have hs : txn.txnServedLocally (txnWireOf b.model) = false := by rw [hser, hlin]; rfl
    have hall := hro
    rw [txnReadonly_wire] at hall
    have hp : TxnModel.plain b.model := by
      rw [List.all_eq_true] at hall
      refine ⟨fun op ho => ?_, fun op ho => ?_⟩
      · have h := hall op (List.mem_append_left _ ho)
        cases op <;> first | trivial | (simp [TxnOp.isGet] at h; done)
      · have h := hall op (List.mem_append_right _ ho)
        cases op <;> first | trivial | (simp [TxnOp.isGet] at h; done)
    have hsv : txnServed b.model :=
      ⟨opsServed_plain fun o ho => ⟨hp.1 o ho, fun g e => (hx g (List.mem_append_left _ (e ▸ ho))).2⟩,
        opsServed_plain fun o ho => ⟨hp.2 o ho, fun g e => (hx g (List.mem_append_right _ (e ▸ ho))).2⟩⟩
    iapply wp_fupd
    iapply (EtcdGrove.txn.Commit.wp_proofO v3.retryKVClient.wp_Txn v3.wp_ContextError tp addr api γ.kv none false ci cd b
      (kmSeenQ γ lf)) $$ [Hlt Hobj]
    · iframe Pc Hlt Hobj Hkp HkvW
      isplitl []
      · ipureintro; exact txnWireDepthOk_of_plain _ hp
      isplitl []
      · ipureintro; exact fun _ => KVOp.inWO_none _
      isplitl []; rotate_left
      · ipureintro; exact txnSizeOk_wireOf hsz
      simp only [intuitionisticallyIf, Bool.false_eq_true, ↓reduceIte]
      iright; iright; ileft
      isplitl []
      · ipureintro; exact ⟨hro, hs⟩
      iunfold kvReadAu at Hau
      iunfold kvAu at Hau
      iexact Hau
    simp only [hro, hs, ↓reduceIte, Bool.false_eq_true]
    inext
    iintro %resp %err ⟨Hlt, Hout⟩
    unfold txnCommitResultOWith
    icases Hout with (⟨%Herr, %m, %σ, Hm, #HQ, %Hs, -⟩ | ⟨%Herr, Hke, -⟩); rotate_left
    · iunfold kvErr at Hke
      icases Hke with ⟨%Hce, Hst, -⟩
      imodintro
      iapply HΦ
      iframe Hlt
      ileft
      iframe Hst
      ipureintro; exact ⟨Herr.1, Hce⟩
    iunfold kmSeenQ at HQ
    icases HQ with ⟨#Hlb, %Hpre⟩
    obtain ⟨hsucc, hrel, hrev, h63, hok, -⟩ := Hs
    have hrel := hrel.run fun _ => txnModelIn_wire_of_gets _ hx
    have hrc := kvLogOk_rev σ hok
    have hlp := Hpre.length_le
    have hpos : 1 ≤ σ.rev := by omega
    have hnil : (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs (txnWireOf b.model)).2.1 = [] := by
      rw [srvRunTxn_wire]; exact srvRunTxn_ro_nil _ _ _ hp hall
    ihave ⟨%hrun, #Hreach, %Hfacts, #Hst⟩ := km_run γ lo pfx b.model σ σ hsv hu hok hpos h63 (by omega)
      (by rw [hnil, KVState.commit_nil]) hok m.hdr.revision hrev _ rfl $$ []
    · isplitl [] <;> iexact Hlb
    obtain ⟨e1, e2, e3⟩ := hrun
    have hw : txnWrote (runTxn m.hdr.revision (txn.underPfx pfx (mvcc.stateAfter σ.log)) b.model).2.2 = false := by
      cases h : txnWrote (runTxn m.hdr.revision (txn.underPfx pfx (mvcc.stateAfter σ.log)) b.model).2.2
      · rfl
      · rw [h] at e3; simp at e3
    rw [← hsucc] at e1
    rw [← e2, txnWireOf_branch] at hrel
    imod txnRespOwn_of_msg resp m _ _ (txnServed_branch hsv _) hrel $$ Hm with Hm
    imodintro
    iapply HΦ
    iframe Hlt
    iright
    isplitl []
    · ipureintro; exact Herr
    unfold txnCommitOkWith
    iexists m.hdr.revision, (txn.underPfx pfx (mvcc.stateAfter σ.log)), m.hdr
    isplitr [HΨ]
    · unfold txnCommitAt
      rw [e1]
      iframe Hm Hreach Hst
      isplitl []
      · ipureintro; rfl
      · ipureintro; exact Hfacts
    iapply HΨ
    ipureintro; exact hw
  -- it writes
  obtain ⟨hro, hsv, hdep, hmode⟩ := hokT
  iapply wp_fupd
  iapply (EtcdGrove.txn.Commit.wp_proofO v3.retryKVClient.wp_Txn v3.wp_ContextError tp addr api γ.kv none false ci cd b
    (fun σ => iprop(kmWriteQ γ lf (.txn (txnWireOf b.model)) σ ∗
      (⌜kmTxnMet pfx b.model σ⌝ -∗ Ψ (W64 ((kvOpStep (.txn (txnWireOf b.model)) σ).rev : Int))
        (txn.underPfx pfx (mvcc.stateAfter σ.log)))))) $$ [Hlt Hobj Hau]
  · iframe Pc Hlt Hobj Hkp HkvW
    isplitl []
    · ipureintro; exact hdep
    isplitl []
    · ipureintro; exact fun _ => KVOp.inWO_none _
    isplitl [Hau]; rotate_left
    · ipureintro; exact txnSizeOk_wireOf hsz
    simp only [intuitionisticallyIf, Bool.false_eq_true, ↓reduceIte]
    iright; iright; iright
    iunfold kvOpAu1 at Hau
    iunfold kvAu1 at Hau
    rcases hmode with hk | hl
    · ileft
      isplitl []
      · ipureintro; exact ⟨hro, hk⟩
      iapply writeAu_told γ.kv (.txn (txnWireOf b.model)) $$ Hau
    · iright
      iframe Hau Hwide
      ipureintro; exact ⟨hro, hl⟩
  simp only [hro, ↓reduceIte, Bool.false_eq_true]
  inext
  iintro %resp %err ⟨Hlt, Hout⟩
  unfold txnCommitResultOWith
  icases Hout with (⟨%Herr, %m, %σ, Hm, ⟨HQ, HΨ⟩, %Hs, -⟩ | ⟨%Herr, Hke, -⟩); rotate_left
  · iunfold kvErr at Hke
    icases Hke with ⟨%Hce, Hst, -⟩
    imodintro
    iapply HΦ
    iframe Hlt
    ileft
    iframe Hst
    ipureintro; exact ⟨Herr.1, Hce⟩
  iunfold kmWriteQ at HQ
  icases HQ with ⟨#Hlb2, #Hlb, %Hpre, -⟩
  obtain ⟨hsucc, hrel, hrev, h63, hok, hok2, hnr, hlease, -⟩ := Hs
  have hrel := hrel.run fun h => by rw [hro] at h; cases h
  have hok2 := hok2 trivial
  have hstep := kvOpStep_txn_success σ (txnWireOf b.model) m.succeeded hro hsucc hnr (hlease trivial)
  rw [← hstep] at hrev hok2
  have hrc := kvLogOk_rev σ hok
  have hlen := (kvLogOk_log hok).2.2.2
  have hlp := Hpre.length_le
  have hpos : 1 ≤ σ.rev := by omega
  ihave ⟨%hrun, #Hreach, %Hfacts, #Hst⟩ := km_run γ lo pfx b.model σ _ hsv hu hok hpos h63 (by omega) hstep hok2
    m.hdr.revision hrev _ rfl $$ [$Hlb $Hlb2]
  obtain ⟨e1, e2, e3⟩ := hrun
  rw [← hsucc] at e1
  rw [← e2, txnWireOf_branch] at hrel
  imod txnRespOwn_of_msg resp m _ _ (txnServed_branch hsv _) hrel $$ Hm with Hm
  imodintro
  iapply HΦ
  iframe Hlt
  iright
  isplitl []
  · ipureintro; exact Herr
  unfold txnCommitOkWith
  iexists m.hdr.revision, (txn.underPfx pfx (mvcc.stateAfter σ.log)), m.hdr
  unfold txnCommitAt
  rw [e1]
  iframe Hm Hreach Hst
  isplitl []
  · isplitl []
    · ipureintro; rfl
    · ipureintro; exact Hfacts
  rw [hrev]
  iapply HΨ
  ipureintro
  rw [hrev] at e3
  exact ⟨hok, hpos, h63, e3⟩

/-- **The `*kv` of a client of etcd's KV takes the rights `R`** (see the file header). -/
theorem isEtcdTxnKVR_of_right [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (api : Loc)
    (γ : KMNames) (pfx : GoString) (R : TxnRight GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ isKv api γ.kv false ∗ isKvL api γ.kv none false ∗
      kmReachedAt γ (W64 1) ∗ kmTxnRight γ pfx R ∗ ctxErrClientAll ⊢
    isEtcdTxnKVR (EM := etcdModelOfKV γ) (kvIfaceOf api) pfx R := by
  iintro ⟨#Pc, #Hkv, #Hwide, #H1, #Hright, #Hce⟩
  ihave ⟨%addr, #Hko⟩ := isKv_kvObjAt api γ.kv false $$ Hkv
  unfold isEtcdTxnKVR
  iintro !> %ci %cd %Φ !> ⟨#Hctx, #Hmd⟩ HΦ
  iunfold ctxErrClientAll at Hce
  ihave #Hcerr := Hce $$ %ci %cd Hctx
  iapply (v3.kv.wp_Txn api addr ci cd) $$ []
  · iframe Pc Hko Hcerr
    unfold ctxOk
    iframe Hmd
    ileft; iexact Hctx
  inext
  iintro %t ⟨%tp, %Ht, Hobj, #Htk⟩
  subst Ht
  iapply HΦ $$ %(txnIfaceOf tp)
  iexists (txnObjAt tp addr ci cd)
  iframe Hobj
  unfold txnBuilderSpecR txnBuilderSpecFor
  isplitl []
  · iintro !> %b %sl %ms %Ψ !> ⟨Hb, Hc, %hf⟩ HΨ
    iapply (v3.txn.wp_If tp addr ci cd b sl ms) $$ [Hb Hc] HΨ
    iframe Pc Hb Hc
    ipureintro; exact hf
  isplitl []
  · iintro !> %b %sl %ts %ops %Ψ !> ⟨Hb, Hos, %hf⟩ HΨ
    iapply (v3.txn.wp_Then tp addr ci cd b sl ts ops) $$ [Hb Hos] HΨ
    iframe Pc Hb Hos
    ipureintro; exact ⟨OpT.sends_of_txnOps hf.1, hf.2⟩
  isplitl []
  · iintro !> %b %sl %ts %ops %Ψ !> ⟨Hb, Hos, %hf⟩ HΨ
    iapply (v3.txn.wp_Else tp addr ci cd b sl ts ops) $$ [Hb Hos] HΨ
    iframe Pc Hb Hos
    ipureintro; exact ⟨OpT.sends_of_txnOps hf.1, hf.2⟩
  iintro !> %b %lo %Ψ %Φ' !> ⟨Hlt, Hb, #Hlo, HR, %hu⟩ HΦ
  iapply (kv_txn_commit_right api tp addr γ ci cd b lo pfx R Ψ hu.1 hu.2) $$ [Hlt Hb HR] HΦ
  iframe Pc Hlt Hb Htk Hkv Hwide H1 Hright Hlo HR

end wps

end client
end EtcdGrove
end Perennial
