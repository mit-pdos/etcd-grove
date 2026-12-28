/-
**The request `Cost` reads, with its model** (#89 step 2, 2026-12-10; `/shared/tmp/etcd-grove-d4/i89/STEP2.md`).
Lean-first (no Rocq counterpart).

`storage.quotaReqOkM t p rm`: `apply.quotaReqOk t p` at the request model `rm` (`storage.QuotaReq`): a put's
request (`txn.putRequestIs`), a transaction's wire request (`txn.txnRequestIsW`: every put's whole request,
no wire fact, as `quotaReqOk`'s `txn.txnRequestIs0`), a lease grant. `quotaReqOk_M`: every `quotaReqOk` is
one, so a caller holding `quotaReqOk` (the quota's `Available`, `isQuota`'s users) calls `Cost.spec` at
some model; `txnRequestIs0_W`: a transaction's `txnRequestIs0` is its wire request's (as
`txn.txnRequestIs_W` is for `txnRequestIs`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.QuotaCost
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Contracts

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **The request `Cost` reads, at the model `rm`**: `apply.quotaReqOk`'s three kinds, a transaction's
as the wire has it (`txn.txnRequestIsW`, whose puts keep their values). -/
def storage.quotaReqOkM (t : go.GoType) (p : Loc) : storage.QuotaReq → IProp GF
  | .put o => iprop(⌜t = go.GoType.PointerType etcdserverpb.PutRequest.ty⌝ ∗ txn.putRequestIs p o)
  | .txn tw => iprop(⌜t = go.GoType.PointerType etcdserverpb.TxnRequest.ty⌝ ∗ txn.txnRequestIsW p tw)
  | .leaseGrant => iprop(⌜t = go.GoType.PointerType etcdserverpb.LeaseGrantRequest.ty⌝)

instance storage.quotaReqOkM_persistent (t : go.GoType) (p : Loc) (rm : storage.QuotaReq) :
    Persistent (storage.quotaReqOkM (GF := GF) t p rm) := by
  cases rm <;> unfold storage.quotaReqOkM <;> infer_instance

end defs

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

open Iris.ProofMode

/-- A non-transaction operation's request, as the wire has it (`requestOpIs0`'s; as
`txn.requestOpIs_W_nontxn`, without the wire fact). -/
theorem txn.requestOpIs0_W_nontxn (p : Loc) (op : TxnOp) (hnt : ∀ cs ts es, op ≠ .txn cs ts es) :
    txn.requestOpIs0 (GF := GF) p op ⊢ ∃ ow : txn.TxnOpW, ⌜ow.toOp = op⌝ ∗ txn.requestOpIsW p ow := by
  cases op
  case txn cs ts es => exact absurd rfl (hnt cs ts es)
  all_goals
    iintro #Hp
    iunfold txn.requestOpIs0 at Hp
    icases Hp with ⟨%Hpn, %u, %w, %r, %o, #Hu, Hc⟩
    icases Hc with (⟨%Hc, #Hw, #Hr⟩ | ⟨%Hc, #Hw, #Hr⟩ | ⟨%Hc, #Hw, #Hr⟩)
    · obtain ⟨rfl, Hop⟩ := Hc
      iexists .get o
      isplitr; · ipureintro; simp only [txn.TxnOpW.toOp]; exact Hop.symm
      iunfold txn.requestOpIsW
      imodintro
      isplitr; · ipureintro; exact Hpn
      iexists w, r
      iframe Hu Hw Hr
    · obtain ⟨rfl, Hop⟩ := Hc
      iexists .put o
      isplitr; · ipureintro; simp only [txn.TxnOpW.toOp]; exact Hop.symm
      iunfold txn.requestOpIsW
      imodintro
      isplitr; · ipureintro; exact Hpn
      iexists w, r
      iframe Hu Hw Hr
    · obtain ⟨rfl, Hop⟩ := Hc
      iexists .delete o
      isplitr; · ipureintro; simp only [txn.TxnOpW.toOp]; exact Hop.symm
      iunfold txn.requestOpIsW
      imodintro
      isplitr; · ipureintro; exact Hpn
      iexists w, r
      iframe Hu Hw Hr

mutual
/-- **An operation's request, as the wire has it** (`requestOpIs0`'s; as `txn.requestOpIs_W`). -/
theorem txn.requestOpIs0_W : ∀ (p : Loc) (op : TxnOp),
    txn.requestOpIs0 (GF := GF) p op ⊢ ∃ ow : txn.TxnOpW, ⌜ow.toOp = op⌝ ∗ txn.requestOpIsW p ow
  | p, .get o => txn.requestOpIs0_W_nontxn p _ (by intro _ _ _ h; cases h)
  | p, .put k v l => txn.requestOpIs0_W_nontxn p _ (by intro _ _ _ h; cases h)
  | p, .putKeep k v => txn.requestOpIs0_W_nontxn p _ (by intro _ _ _ h; cases h)
  | p, .putIgnVal k l => txn.requestOpIs0_W_nontxn p _ (by intro _ _ _ h; cases h)
  | p, .delete o => txn.requestOpIs0_W_nontxn p _ (by intro _ _ _ h; cases h)
  | p, .txn cs ts es => by
    unfold txn.requestOpIs0
    iintro #⟨%Hpn, %w, %r, #HR, #Hw, %Hrn, %csl, %ssl, %fsl, %cps, %sps, %fps, #Hc, #Hcs, #Hcm,
      #Hs, #Hss, #Hsm, #Hf, #Hfs, #Hfm⟩
    ihave #⟨%ts', %Hts, #Hsm'⟩ := txn.requestOpsIs0_W sps ts $$ Hsm
    ihave #⟨%es', %Hes, #Hfm'⟩ := txn.requestOpsIs0_W fps es $$ Hfm
    iexists .txn cs ts' es'
    isplitr; · ipureintro; simp only [txn.TxnOpW.toOp, Hts, Hes]
    unfold txn.requestOpIsW
    imodintro
    isplitr; · ipureintro; exact Hpn
    iexists w, r
    iframe HR Hw
    isplitr; · ipureintro; exact Hrn
    iexists csl, ssl, fsl, cps, sps, fps
    iframe #

/-- Operations' requests, as the wire has them. -/
theorem txn.requestOpsIs0_W : ∀ (ps : List Loc) (ops : List TxnOp),
    txn.requestOpsIs0 (GF := GF) ps ops ⊢ ∃ ows : List txn.TxnOpW,
      ⌜txn.TxnOpW.toOps ows = ops⌝ ∗ txn.requestOpsIsW ps ows
  | [], [] => by
    unfold txn.requestOpsIs0
    iintro -
    iexists []
    isplitr; · ipureintro; rfl
    unfold txn.requestOpsIsW; itrivial
  | [], _ :: _ => by unfold txn.requestOpsIs0; iintro H; iexfalso; iexact H
  | _ :: _, [] => by unfold txn.requestOpsIs0; iintro H; iexfalso; iexact H
  | p :: ps, op :: ops => by
    unfold txn.requestOpsIs0
    iintro ⟨H, Hs⟩
    ihave ⟨%ow, %How, H'⟩ := txn.requestOpIs0_W p op $$ H
    ihave ⟨%ows, %Hows, Hs'⟩ := txn.requestOpsIs0_W ps ops $$ Hs
    iexists ow :: ows
    isplitr; · ipureintro; simp only [txn.TxnOpW.toOps, How, Hows]
    simp only [txn.requestOpsIsW]
    iframe H' Hs'
end

/-- **A transaction's request without the wire fact, as the wire has it** (`txnRequestIs0`'s; as
`txn.txnRequestIs_W`). -/
theorem txn.txnRequestIs0_W (rt : Loc) (t : TxnModel) :
    txn.txnRequestIs0 (GF := GF) rt t ⊢ ∃ tw : txn.TxnModelW, ⌜tw.toModel = t⌝ ∗ txn.txnRequestIsW rt tw := by
  obtain ⟨cs, ts, es⟩ := t
  unfold txn.txnRequestIs0 txn.txnFieldsIs0
  simp only []
  iintro ⟨%Hrn, %csl, %ssl, %fsl, %cps, %sps, %fps, #Hc, #Hcs, #Hcm, #Hs, #Hss, #Hsm, #Hf, #Hfs,
    #Hfm⟩
  ihave #⟨%ts', %Hts, #Hsm'⟩ := txn.requestOpsIs0_W sps ts $$ Hsm
  ihave #⟨%es', %Hes, #Hfm'⟩ := txn.requestOpsIs0_W fps es $$ Hfm
  iexists { cmps := cs, thenOps := ts', elseOps := es' }
  isplitr; · ipureintro; simp only [txn.TxnModelW.toModel, Hts, Hes]
  unfold txn.txnRequestIsW
  isplitr; · ipureintro; exact Hrn
  iexists csl, ssl, fsl, cps, sps, fps
  iframe #

/-- **Every request `Cost` takes is one at some model** (`apply.quotaReqOk` at a `storage.QuotaReq`). -/
theorem storage.quotaReqOk_M (t : go.GoType) (p : Loc) :
    apply.quotaReqOk (GF := GF) t p ⊢ ∃ rm : storage.QuotaReq, storage.quotaReqOkM t p rm := by
  iintro #Hq
  iunfold apply.quotaReqOk at Hq
  icases Hq with (⟨%Ht, %o, #Hr⟩ | ⟨%Ht, %m, #Hr⟩ | %Ht)
  · iexists .put o
    simp only [storage.quotaReqOkM]
    iframe Hr; ipureintro; exact Ht
  · ihave #⟨%tw, -, #Hw⟩ := txn.txnRequestIs0_W p m $$ Hr
    iexists .txn tw
    simp only [storage.quotaReqOkM]
    iframe Hw; ipureintro; exact Ht
  · iexists .leaseGrant
    simp only [storage.quotaReqOkM]
    ipureintro; exact Ht

end lemmas

section quota
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The `storage.Quota` `q`**: `Available` and `Cost` return, on the three request types. **A refusal is of a request
that costs** (`storage/quota.go:126-134`: at cost zero `Available` answers `true` before it reads the backend's size); which
requests that cost are refused is not said (the backend's size against the configured quota). (#89 piece H, 2026-12-24; until
then `Available` returned `true`, under the premise that the run stays below its quota.) -/
def apply.isQuota (q : GoInterface) : IProp GF :=
  iprop(∃ qi : GoInterfaceOk, ⌜q = GoInterface.ok qi⌝ ∗
    □ (∀ (t : go.GoType) (p : Loc) (rm : storage.QuotaReq), storage.quotaReqOkM t p rm -∗
      {{ True }} (App (Val #(methods qi.ty go!"Available" qi.v)) (Val #(interface.mkOk t #p)))
      {{ (b : Bool), RET #b; ⌜b = false → 0 < rm.cost⌝ }}) ∗
    □ (∀ (t : go.GoType) (p : Loc) (rm : storage.QuotaReq), storage.quotaReqOkM t p rm -∗
      {{ True }} (App (Val #(methods qi.ty go!"Cost" qi.v)) (Val #(interface.mkOk t #p)))
      {{ (c : w64), RET #c; True }}))

instance apply.isQuota_persistent (q : GoInterface) : Persistent (apply.isQuota (GF := GF) q) := by
  unfold apply.isQuota; infer_instance

end quota

end EtcdGrove
end Perennial
