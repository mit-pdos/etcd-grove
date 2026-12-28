/-
The unknown fields of a frozen transaction request: `EtcdPb.txnReqRoC` gives every level's (`EtcdPb.txnReqUfRo`).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbIrrElim
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnRequest

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

theorem cmpsRoC_ufRo : ∀ (ps : List Loc) (cs : List CmpC),
    ([∗list] q;c ∈ ps;cs, cmpRoC (GF := GF) q c) ⊢ [∗list] q;c ∈ ps;cs, pbUfRo etcdserverpb.Compare q c.uf :=
  fun ps cs => BigSepL2.bigSepL2_mono fun _ _ => by
    unfold cmpRoC
    iintro ⟨-, -, H, -⟩
    iapply pbMsg_ufRo $$ H

mutual
theorem reqOpRoC_ufRo (l : Loc) : ∀ c : ReqOpC, reqOpRoC (GF := GF) l c ⊢ reqOpUfRo l c
  | ⟨o, uf⟩ => by
    simp only [reqOpRoC, reqOpUfRo]
    iintro ⟨-, ⟨%iv, #HR, H⟩, #Hm, -⟩
    isplitr
    · iapply pbMsg_ufRo $$ Hm
    iexists iv
    iframe HR
    iapply reqOpURo_ufRo iv o $$ H
theorem reqOpURo_ufRo (iv : GoInterface) : ∀ o : Option ReqOpU, reqOpURo (GF := GF) iv o ⊢ reqOpUUfRo iv o
  | none => by simp only [reqOpURo, reqOpUUfRo]; iintro H; iexact H
  | some (.range r) => by
    simp only [reqOpURo, reqOpUUfRo, rangeReqRoC]
    iintro ⟨%w, %q, %h, #HW, -, -, #Hm, -⟩
    iexists w, q
    iframe HW
    isplitr
    · ipureintro; exact h.1
    iapply pbMsg_ufRo $$ Hm
  | some (.put r) => by
    simp only [reqOpURo, reqOpUUfRo, putReqRoC]
    iintro ⟨%w, %q, %h, #HW, -, -, #Hm, -⟩
    iexists w, q
    iframe HW
    isplitr
    · ipureintro; exact h.1
    iapply pbMsg_ufRo $$ Hm
  | some (.delRange r) => by
    simp only [reqOpURo, reqOpUUfRo, delRangeReqRoC]
    iintro ⟨%w, %q, %h, #HW, -, -, #Hm, -⟩
    iexists w, q
    iframe HW
    isplitr
    · ipureintro; exact h.1
    iapply pbMsg_ufRo $$ Hm
  | some (.txn t) => by
    simp only [reqOpURo, reqOpUUfRo]
    iintro ⟨%w, %q, %h, #HW, H⟩
    iexists w, q
    iframe HW
    isplitr
    · ipureintro; exact h.1
    iapply txnReqRoC_ufRo q t $$ H
theorem txnReqRoC_ufRo (l : Loc) : ∀ t : TxnReqC, txnReqRoC (GF := GF) l t ⊢ txnReqUfRo l t
  | .mk cs ss fs uf => by
    simp only [txnReqRoC, txnReqUfRo]
    iintro ⟨-, ⟨⟨%s1, %ps1, #A1, #A2, A3⟩, ⟨%s2, %ps2, #B1, #B2, B3⟩, ⟨%s3, %ps3, #C1, #C2, C3⟩⟩, #Hm, -⟩
    isplitr
    · iapply pbMsg_ufRo $$ Hm
    isplitl [A3]
    · iexists s1, ps1
      iframe A1 A2
      iapply cmpsRoC_ufRo $$ A3
    isplitl [B3]
    · iexists s2, ps2
      iframe B1 B2
      iapply reqOpsRoC_ufRo ps2 ss $$ B3
    · iexists s3, ps3
      iframe C1 C2
      iapply reqOpsRoC_ufRo ps3 fs $$ C3
theorem reqOpsRoC_ufRo : ∀ (ps : List Loc) (cs : List ReqOpC), reqOpsRoC (GF := GF) ps cs ⊢ reqOpsUfRo ps cs
  | [], [] => by simp only [reqOpsRoC, reqOpsUfRo]; iintro H; iexact H
  | q :: qs, c :: cs => by
    simp only [reqOpsRoC, reqOpsUfRo]
    iintro ⟨H1, H2⟩
    isplitl [H1]
    · iapply reqOpRoC_ufRo q c $$ H1
    · iapply reqOpsRoC_ufRo qs cs $$ H2
  | [], _ :: _ => by simp only [reqOpsRoC, reqOpsUfRo]; iintro H; iexact H
  | _ :: _, [] => by simp only [reqOpsRoC, reqOpsUfRo]; iintro H; iexact H
end

end defs

end EtcdGrove
end Perennial
