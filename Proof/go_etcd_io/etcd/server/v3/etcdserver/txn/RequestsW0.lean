/-
A wire transaction's request (`txnRequestIsW`) gives the request a receiver of any sender's has (`txnRequestIs0` of its
model), with no premise on its puts' leases (`txnRequestIsW_plain`, whose conclusion says more, has one). For the
redacting stringer of a decoded transaction (as-warnof, 2026-12-23).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.Requests

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

namespace txn

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `requestOpIs0` of a put, whichever operation `putTxnOp` gives. -/
theorem requestOpIs0_putTxnOp (p w r : Loc) (o : OpFull) (hp : p ≠ null) :
    structFieldRef etcdserverpb.RequestOp go!"Request" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestPut.ty) #w : GoInterface) ∗
      structFieldRef etcdserverpb.RequestOp_RequestPut go!"RequestPut" w ↦□ r ∗ putRequestIs r o ⊢
      requestOpIs0 (GF := GF) p (putTxnOp o) := by
  have hgen : ∀ op, op = putTxnOp o → (∀ cs ts es, op ≠ .txn cs ts es) →
      structFieldRef etcdserverpb.RequestOp go!"Request" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestPut.ty) #w : GoInterface) ∗
      structFieldRef etcdserverpb.RequestOp_RequestPut go!"RequestPut" w ↦□ r ∗ putRequestIs r o ⊢
      requestOpIs0 (GF := GF) p op := by
    intro op hop hnt
    cases op with
    | txn cs ts es => exact absurd rfl (hnt cs ts es)
    | _ =>
      unfold requestOpIs0
      iintro ⟨#HR, #HW, #HQ⟩
      imodintro
      isplitr
      · ipureintro; exact hp
      iexists _, w, r, o
      iframe HR
      iright; ileft
      iframe HW HQ
      ipureintro; exact ⟨rfl, hop⟩
  exact hgen _ rfl (putTxnOp_ne_txn o)

mutual
/-- A wire operation's request is its model's (`requestOpIs0`). -/
theorem requestOpIsW_is0 : ∀ (p : Loc) (op : TxnOpW), requestOpIsW (GF := GF) p op ⊢ requestOpIs0 p op.toOp
  | p, .get o => by
    unfold requestOpIsW
    simp only [TxnOpW.toOp]
    unfold requestOpIs0
    iintro #⟨%Hpn, %w, %r, #HR, #Hw, #Hr⟩
    imodintro
    isplitr; · ipureintro; exact Hpn
    iexists _, w, r, o
    iframe HR
    ileft
    iframe Hw Hr
    ipureintro; exact ⟨rfl, rfl⟩
  | p, .put o => by
    unfold requestOpIsW
    simp only [TxnOpW.toOp]
    iintro #⟨%Hpn, %w, %r, #HR, #Hw, #Hr⟩
    iapply requestOpIs0_putTxnOp p w r o Hpn
    iframe HR Hw Hr
  | p, .delete o => by
    unfold requestOpIsW
    simp only [TxnOpW.toOp]
    unfold requestOpIs0
    iintro #⟨%Hpn, %w, %r, #HR, #Hw, #Hr⟩
    imodintro
    isplitr; · ipureintro; exact Hpn
    iexists _, w, r, o
    iframe HR
    iright; iright
    iframe Hw Hr
    ipureintro; exact ⟨rfl, rfl⟩
  | p, .txn cs ts es => by
    unfold requestOpIsW
    simp only [TxnOpW.toOp]
    unfold requestOpIs0
    iintro #⟨%Hpn, %w, %r, #HR, #Hw, %Hrn, %csl, %ssl, %fsl, %cps, %sps, %fps, #Hc, #Hcs, #Hcm,
      #Hs, #Hss, #Hsm, #Hf, #Hfs, #Hfm⟩
    ihave #Hsm' := requestOpsIsW_is0 sps ts $$ Hsm
    ihave #Hfm' := requestOpsIsW_is0 fps es $$ Hfm
    imodintro
    isplitr; · ipureintro; exact Hpn
    iexists w, r
    iframe HR Hw
    isplitr; · ipureintro; exact Hrn
    iexists csl, ssl, fsl, cps, sps, fps
    iframe #

/-- Wire operations' requests are their model's. -/
theorem requestOpsIsW_is0 : ∀ (ps : List Loc) (ops : List TxnOpW),
    requestOpsIsW (GF := GF) ps ops ⊢ requestOpsIs0 ps (TxnOpW.toOps ops)
  | [], [] => by
    unfold requestOpsIsW
    simp only [TxnOpW.toOps]
    unfold requestOpsIs0
    iintro -; itrivial
  | [], _ :: _ => by unfold requestOpsIsW; iintro H; iexfalso; iexact H
  | _ :: _, [] => by unfold requestOpsIsW; iintro H; iexfalso; iexact H
  | p :: ps, op :: ops => by
    unfold requestOpsIsW
    simp only [TxnOpW.toOps]
    unfold requestOpsIs0
    iintro ⟨H, Hs⟩
    isplitl [H]
    · iapply requestOpIsW_is0 p op $$ H
    · iapply requestOpsIsW_is0 ps ops $$ Hs
end

/-- **A wire transaction's request is its model's** (`txnRequestIs0` of `toModel`). -/
theorem txnRequestIsW_is0 (rt : Loc) (t : TxnModelW) :
    txnRequestIsW (GF := GF) rt t ⊢ txnRequestIs0 rt t.toModel := by
  unfold txnRequestIsW txnRequestIs0 txnFieldsIs0
  iintro ⟨%Hrn, %csl, %ssl, %fsl, %cps, %sps, %fps, #Hc, #Hcs, #Hcm, #Hs, #Hss, #Hsm, #Hf, #Hfs,
    #Hfm⟩
  ihave #Hsm' := requestOpsIsW_is0 sps t.thenOps $$ Hsm
  ihave #Hfm' := requestOpsIsW_is0 fps t.elseOps $$ Hfm
  simp only [TxnModelW.toModel]
  isplitr; · ipureintro; exact Hrn
  iexists csl, ssl, fsl, cps, sps, fps
  iframe #

end defs

end txn

end EtcdGrove
end Perennial
