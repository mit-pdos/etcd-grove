/- The four transactions of the lock and election clients over etcd's KV service. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.ContenderClient
public import Proof.go_etcd_io.etcd.client.v3.KMTxn

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net concurrency client
open go_etcd_io.etcd.server.v3.etcdserver

theorem contender_plain (t : TxnModel) (ht : contenderTxn t) : client.TxnModel.plain t := by
  cases ht <;> simp [client.TxnModel.plain, acquireTxn, campaignTxn, proclaimTxn, resignTxn,
    client.TxnOp.plain]

theorem contender_under_all (t : TxnModel) (ht : contenderTxn t) : t.Under [] := by
  cases ht <;> simp [TxnModel.Under, acquireTxn, campaignTxn, proclaimTxn, resignTxn,
    TxnOp.Under, KeyRangeUnder]

theorem contender_gets (t : TxnModel) (ht : contenderTxn t) :
    ∀ o : OpFull, TxnOp.get o ∈ t.thenOps ++ t.elseOps → o.base.rev = W64 0 ∧ o.getExact := by
  have hk (k : GoString) : (keyOp k).base.rev = W64 0 ∧ (keyOp k).getExact := by
    change (keyOp []).base.rev = W64 0 ∧ (keyOp []).getExact
    unfold OpFull.getExact
    decide
  have ho (k : GoString) : (ownerOp k).base.rev = W64 0 ∧ (ownerOp k).getExact := by
    by_cases h : k = [] <;> simp [ownerOp, OpFull.getExact, op_simps, h] <;> word
  cases ht <;> simp [acquireTxn, campaignTxn, proclaimTxn, resignTxn] <;> grind

theorem contender_leased (t : TxnModel) (ht : contenderTxn t) :
    txn.txnReadonly (txnWireOf t) = false ∧ txnPlainL (txnWireOf t) := by
  have hr (p : GoString) : (rangeWireOf (ownerOp p)).base.rev = W64 0 := by
    rw [(wire_fields _).2.2.1]
    by_cases h : p = [] <;> simp [ownerOp, op_simps, h]
  cases ht <;> simp [txnPlainL, txn.txnLeased, txn.txnNoKeep, txn.opsLeased, txn.opsNoKeep,
    txn.opLeased, txn.opNoKeep, txn.txnReadonly, txn.opIsGet, txnWireOf, opWire,
    acquireTxn, campaignTxn, proclaimTxn, resignTxn, hr] <;> rfl

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem contender_any (γ : KMNames) (pfx : GoString) (lo : w64) (t : TxnModel)
    (resp : Loc) (err : GoInterface) :
    txnCommitResultTok (EM := etcdModelOfKV (GF := GF) γ) pfx lo t resp err ⊢
      txnAnyResult resp err := by
  unfold txnCommitResultTok txnAnyResult
  iintro (%He | ⟨%He, %r, %s, #Hr, -⟩)
  · ileft; ipureintro; exact He
  iright
  isplitl []
  · ipureintro; exact He
  iunfold txnRespAt at Hr
  icases Hr with ⟨%h, %sl, %ps, #Hh, -, -, #Hok, -⟩
  iexists h, (runTxn r s t).1
  iframe Hh Hok

theorem isContenderTxnKV_of_km_preserving [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (api : Loc) (γ : KMNames)
    (hkeep : ContenderWrites γ) (hl : γ.kv.lm = .revocable)
    (pfx : GoString) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ isKv api γ.kv false ∗
      isKvL api γ.kv none false ∗ kmInv γ ∗ kmReachedAt γ (W64 1) ∗ ctxErrClientAll ⊢
      isContenderTxnKV (EM := etcdModelOfKV γ) (kvIfaceOf api) pfx := by
  iintro ⟨#Pc, #Hkv, #Hwide, #Hinv, #H1, #Hce⟩
  ihave ⟨%addr, #Hko⟩ := isKv_kvObjAt api γ.kv false $$ Hkv
  unfold isContenderTxnKV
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
  unfold contenderBuilder
  isplitl []
  · iintro !> %b %sl %ms %Ψ !> ⟨Hb, Hc, %hf⟩ HΨ
    iapply (v3.txn.wp_If tp addr ci cd b sl ms) $$ [Hb Hc] HΨ
    iframe Pc Hb Hc
    ipureintro; exact hf
  isplitl []
  · iintro !> %b %sl %os %ops %Ψ !> ⟨Hb, Hos, %hf⟩ HΨ
    iapply (v3.txn.wp_Then_plain tp addr ci cd b sl os ops) $$ [Hb Hos] HΨ
    iframe Pc Hb Hos
    ipureintro; exact hf
  isplitl []
  · iintro !> %b %sl %os %ops %Ψ !> ⟨Hb, Hos, %hf⟩ HΨ
    iapply (v3.txn.wp_Else_plain tp addr ci cd b sl os ops) $$ [Hb Hos] HΨ
    iframe Pc Hb Hos
    ipureintro; exact hf
  isplitl []
  · iintro !> %b %lo %Ψ !> ⟨Hlt, Hb, #Hlo, %hu⟩ HΨ
    obtain ⟨hu, hsz, ht⟩ := hu
    obtain ⟨hro, hL⟩ := contender_leased _ ht
    iapply (kv_txn_commit_km_mode api tp addr γ ci cd b lo pfx (contender_plain _ ht)
      hu (contender_gets _ ht) hsz (fun _ => hkeep.txn _ ht)) $$ [Hlt Hb]
    · iframe Pc Hlt Hb Htk Hkv Hinv H1 Hlo
      unfold kmCommitMode
      iright
      isplitl []
      · ipureintro; exact hro
      iright
      iframe Hwide
      ipureintro; exact ⟨hl, hL⟩
    inext
    iintro %resp %err ⟨Hlt, Hres, -⟩
    iapply HΨ
    iframe Hlt Hres
  iintro !> %b %Ψ !> ⟨Hlt, Hb, %hu⟩ HΨ
  obtain ⟨hsz, ht⟩ := hu
  obtain ⟨hro, hL⟩ := contender_leased _ ht
  iapply (kv_txn_commit_km_mode api tp addr γ ci cd b (W64 0) [] (contender_plain _ ht)
    (contender_under_all _ ht) (contender_gets _ ht) hsz
    (fun _ => hkeep.txn _ ht)) $$ [Hlt Hb]
  · iframe Pc Hlt Hb Htk Hkv Hinv H1
    isplitl []
    · unfold etcdReached
      ileft; ipureintro; word
    unfold kmCommitMode
    iright
    isplitl []
    · ipureintro; exact hro
    iright
    iframe Hwide
    ipureintro; exact ⟨hl, hL⟩
  inext
  iintro %resp %err ⟨Hlt, Hres, -⟩
  iapply HΨ
  iframe Hlt
  iapply contender_any γ [] (W64 0) b.model resp err $$ Hres

theorem isContenderTxnKV_of_km [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (api : Loc) (γ : KMNames)
    (P : GoString → Prop) (hW : γ.W = onePutLog P) (hl : γ.kv.lm = .revocable)
    (pfx : GoString) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ isKv api γ.kv false ∗
      isKvL api γ.kv none false ∗ kmInv γ ∗ kmReachedAt γ (W64 1) ∗ ctxErrClientAll ⊢
      isContenderTxnKV (EM := etcdModelOfKV γ) (kvIfaceOf api) pfx :=
  isContenderTxnKV_of_km_preserving api γ (ContenderWrites.of_fence γ P hW) hl pfx

end Perennial.EtcdGrove.etcd_dist_client
