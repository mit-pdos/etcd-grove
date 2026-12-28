/-
**What `InternalRaftStringer.String`'s cases read of a decoded raft request** (`internalRaftRequestFullIs`, `irrUfIs`): the
header's text, the put redacted, the transaction redacted with a bound on its text's length (linear in the request's size).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.IrrText
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbText.RedactOfRoC

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.iris.style.nameCheck false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace apply

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- The header, nil or its text. -/
theorem irrHeader_text (p : Loc) (rq : IRRModel) (c : EtcdPb.IrrC) (hv : EtcdPb.irrUfValid c) :
    internalRaftRequestFullIs p rq ∗ EtcdPb.irrUfRo (GF := GF) p c ⊢
      ∃ f : Loc, p.[etcdserverpb.InternalRaftRequest, go!"Header"] ↦□ f ∗ (⌜f = null⌝ ∨ RequestHeader.textRo f) := by
  unfold internalRaftRequestFullIs internalRaftRequestIs EtcdPb.irrUfRo
  iintro ⟨⟨⟨-, -, #I, -⟩, -⟩, -, #U, -⟩
  iapply irrField_text p _ _ _ _ c.header (fun l x hx => optReq_text l _ _ _ _ (fun a => header_text l a _
    (ufWire_WFields (EtcdPb.irrUfValid_header hv x hx _ (List.mem_singleton_self _)))))
  isplitr
  · iexact I
  iexact U

/-- A set optional sub-request holds its content. -/
theorem optReqIs_nonnil {α : Type} (l : Loc) (o : Option α) (P : Loc → α → IProp GF) (h : l ≠ null) :
    optReqIs l o P ⊢ ∃ a, P l a := by
  cases o with
  | none => simp only [optReqIs]; iintro %h'; exact absurd h' h
  | some a => simp only [optReqIs]; iintro H; iexists a; iexact H

/-- A put's redacted text. -/
theorem putRequestIs_redact (l : Loc) (o : _) :
    txn.putRequestIs (GF := GF) l o ⊢ ∃ k, PutRequest.redactRoK l k := by
  unfold txn.putRequestIs PutRequest.redactRoK
  iintro ⟨%h, %ksl, %vsl, %k, %v, %lease, %pk, %iv, %il, #F1, #B1, #F2, -, #F3, #F4, #F5, #F6, -⟩
  iexists _
  isplitr
  · ipureintro; exact h
  iexists ksl, vsl, k, lease, pk, iv, il
  iframe F1 B1 F2 F3 F4 F5 F6
  ipureintro; exact Nat.le_refl _

/-- A request is at least as large as its transaction. -/
theorem txnReqSize_le_irrSize (c : EtcdPb.IrrC) (x : EtcdPb.irrWTxn.C) (h : c.txn = some x) :
    EtcdPb.txnReqSize x ≤ EtcdPb.irrSize c := by
  unfold EtcdPb.irrSize
  rw [h]
  have : EtcdPb.irrWTxn.size x = EtcdPb.txnReqSize x := rfl
  simp only [Option.map_some, EtcdPb.optLenSizeT, this]
  omega

/-- The transaction's redacted text. -/
theorem irrTxn_redact (p : Loc) (c : EtcdPb.IrrC) (hs : EtcdPb.irrSize c ≤ auth.reqFieldMax) :
    EtcdPb.irrUfField (GF := GF) p go!"Txn" (fun q => EtcdPb.optUfRo (fun q (x : EtcdPb.irrWTxn.C) => EtcdPb.txnReqRoC q x) q c.txn) ⊢
      ∃ f : Loc, p.[etcdserverpb.InternalRaftRequest, go!"Txn"] ↦□ f ∗
        (⌜f = null⌝ ∨ ∃ n k, TxnRequest.redactN n f k ∗ ⌜k < 2 ^ 61⌝) := by
  unfold EtcdPb.irrUfField
  iintro ⟨%q, #F, HU⟩
  iexists q
  isplitr
  · iexact F
  cases hc : c.txn with
  | none => simp only [EtcdPb.optUfRo]; ileft; iexact HU
  | some x =>
    simp only [EtcdPb.optUfRo]
    iright
    iexists _, _
    isplitl
    · iapply txnReqRoC_redact q x _ (Nat.le_refl _); iexact HU
    ipureintro
    exact redactCost_lt _ (Nat.le_trans (Nat.le_trans (txnReqSize_le_irrSize c x hc) hs) (by unfold auth.reqFieldMax; decide))

end laws

end apply
end EtcdGrove
end Perennial
