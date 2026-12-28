/-
A frozen transaction request (`EtcdPb.txnReqRoC`: every field and every level's unknown fields read-only, the latter as the
decoder leaves them) gives what the redacting stringers read (`TxnRequest.redactN`), its string bounded by the request's
size: `256 * (txnReqSize t + 1)` bytes.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbText.Redact
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbText.WireOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnRequest

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.api.v3

/-- The bound on the string of a message of size `n`. -/
def redactCost (n : Nat) : Nat := 256 * (n + 1)

/-- **The length of a redacted text** of a request of at most `2 ^ 48` bytes (`EtcdPb.reqSizeMax` is below that) is far
below what `strings.Join` takes. -/
theorem redactCost_lt (n : Nat) (h : n ≤ 2 ^ 48) : redactCost n < 2 ^ 61 := by
  unfold redactCost; omega

open EtcdPb in
private theorem lenSize_ge (bs : List w8) : bs.length ≤ EtcdPb.lenSize bs := by
  unfold EtcdPb.lenSize; split <;> simp_all <;> omega

theorem cmpLenSize64_ge (bs : List w8) : bs.length ≤ EtcdPb.cmpLenSize64 bs := by
  unfold EtcdPb.cmpLenSize64; split <;> simp_all <;> omega

theorem msgLen_ge (n : Nat) : n + 2 ≤ EtcdPb.msgLen n := by
  have : 1 ≤ varintSize n := by unfold varintSize varintEnc; split <;> simp
  unfold EtcdPb.msgLen; omega

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

theorem pbMsg_uf (T : Type) [PbGoType T] [PbLevelCells GF T] (l : Loc) (uf : List w8) :
    pbMsg (GF := GF) T l uf ⊢ EtcdPb.pbUfRo T l uf := by
  unfold pbMsg EtcdPb.pbUfRo
  iintro ⟨-, #H, -⟩
  iexact H

/-- The bytes a comparison's member holds (`Value`'s). -/
def cmpTUBytes : Option EtcdPb.CmpTU → List w8
  | some (.value bs) => bs
  | _ => []

theorem cmpRoC_text (l : Loc) (c : EtcdPb.CmpC) :
    EtcdPb.cmpRoC (GF := GF) l c ⊢ Compare.textRoK l (redactCost (EtcdPb.cmpSize c)) := by
  unfold EtcdPb.cmpRoC EtcdPb.cmpCells EtcdPb.cmpFields
  iintro ⟨%Hl, ⟨%s3, %s4, %iv, ⟨#H1, #H2, #H3, #H4, #H5⟩, #B3, #B4, #HT⟩, #HM, %Huf⟩
  ihave #HU := pbMsg_uf _ _ _ $$ HM
  unfold Compare.textRoK
  isplitr
  · ipureintro; exact Hl
  iexists c.key, cmpTUBytes c.targetUnion, c.rangeEnd, c.uf
  isplitr
  · iexists _; iexact H1
  isplitr
  · iexists _; iexact H2
  isplitr
  · iexists _; iframe H3 B3
  isplitr
  · iexists _
    iframe H5
    unfold Compare.unionRo
    rcases c.targetUnion with _ | (v | v | v | bs | v) <;> simp only [EtcdPb.cmpTUAt, cmpTUBytes]
    · ileft; iexact HT
    · icases HT with ⟨%p, %h, #Hp⟩
      iright; ileft; iexists p, v; iframe Hp; ipureintro; exact h.1
    · icases HT with ⟨%p, %h, #Hp⟩
      iright; iright; ileft; iexists p, v; iframe Hp; ipureintro; exact h.1
    · icases HT with ⟨%p, %h, #Hp⟩
      iright; iright; iright; ileft; iexists p, v; iframe Hp; ipureintro; exact h.1
    · icases HT with ⟨%p, %s, %h, #Hp, #Hs⟩
      iright; iright; iright; iright; ileft; iexists p, s; iframe Hp Hs; ipureintro; exact h.1
    · icases HT with ⟨%p, %h, #Hp⟩
      iright; iright; iright; iright; iright; iexists p, v; iframe Hp; ipureintro; exact h.1
  isplitr
  · iexists _; iframe H4 B4
  iframe HU
  ipureintro
  refine ⟨ufWire_WFields Huf, ?_⟩
  have h1 := lenSize_ge c.key
  have h2 := cmpLenSize64_ge c.rangeEnd
  have h3 : (cmpTUBytes c.targetUnion).length ≤ EtcdPb.cmpTUSize c.targetUnion := by
    rcases c.targetUnion with _ | (v | v | v | bs | v) <;> simp [cmpTUBytes, EtcdPb.cmpTUSize] <;> omega
  unfold redactCost EtcdPb.cmpSize
  omega

theorem putReqRoC_redact (l : Loc) (c : EtcdPb.PutReqC) :
    EtcdPb.putReqRoC (GF := GF) l c ⊢ PutRequest.redactRoK l (200 + 4 * EtcdPb.putReqSize c) := by
  unfold EtcdPb.putReqRoC EtcdPb.putReqCells EtcdPb.putReqFields
  iintro ⟨%Hl, ⟨%s1, %s2, ⟨#H1, #H2, #H3, #H4, #H5, #H6⟩, #B1, -⟩, -, -⟩
  unfold PutRequest.redactRoK
  isplitr
  · ipureintro; exact Hl
  iexists s1, s2, c.key, c.lease, c.prevKv, c.ignoreValue, c.ignoreLease
  iframe #
  ipureintro
  have := lenSize_ge c.key
  unfold EtcdPb.putReqSize; omega

theorem rangeReqRoC_text (l : Loc) (c : EtcdPb.RangeReqC) :
    EtcdPb.rangeReqRoC (GF := GF) l c ⊢ RangeRequest.textRoK l (619 + 64 * EtcdPb.rangeReqSize c) := by
  unfold EtcdPb.rangeReqRoC EtcdPb.rangeReqCells EtcdPb.rangeReqFields
  iintro ⟨%Hl, ⟨%s1, %s2, ⟨#H1, #H2, #H3, #H4, #H5, #H6, #H7, #H8, #H9, #H10, #H11, #H12, #H13⟩, #B1, #B2⟩, #HM, %Huf⟩
  ihave #HU := pbMsg_uf _ _ _ $$ HM
  unfold RangeRequest.textRoK
  isplitr
  · ipureintro; exact Hl
  iexists c.key, c.rangeEnd, c.uf
  isplitr
  · iexists _; iframe H1 B1
  isplitr
  · iexists _; iframe H2 B2
  isplitr
  · iexists _; iexact H3
  isplitr
  · iexists _; iexact H4
  isplitr
  · iexists _; iexact H5
  isplitr
  · iexists _; iexact H6
  isplitr
  · iexists _; iexact H7
  isplitr
  · iexists _; iexact H8
  isplitr
  · iexists _; iexact H9
  isplitr
  · iexists _; iexact H10
  isplitr
  · iexists _; iexact H11
  isplitr
  · iexists _; iexact H12
  isplitr
  · iexists _; iexact H13
  iframe HU
  ipureintro
  refine ⟨ufWire_WFields Huf, ?_⟩
  have h1 := lenSize_ge c.key
  have h2 := lenSize_ge c.rangeEnd
  unfold EtcdPb.rangeReqSize
  omega

theorem delRangeReqRoC_text (l : Loc) (c : EtcdPb.DelRangeReqC) :
    EtcdPb.delRangeReqRoC (GF := GF) l c ⊢ DeleteRangeRequest.textRoK l (73 + 64 * EtcdPb.delRangeReqSize c) := by
  unfold EtcdPb.delRangeReqRoC EtcdPb.delRangeReqCells EtcdPb.delRangeReqFields
  iintro ⟨%Hl, ⟨%s1, %s2, ⟨#H1, #H2, #H3⟩, #B1, #B2⟩, #HM, %Huf⟩
  ihave #HU := pbMsg_uf _ _ _ $$ HM
  unfold DeleteRangeRequest.textRoK
  isplitr
  · ipureintro; exact Hl
  iexists c.key, c.rangeEnd, c.uf
  isplitr
  · iexists _; iframe H1 B1
  isplitr
  · iexists _; iframe H2 B2
  isplitr
  · iexists _; iexact H3
  iframe HU
  ipureintro
  refine ⟨ufWire_WFields Huf, ?_⟩
  have h1 := lenSize_ge c.key
  have h2 := lenSize_ge c.rangeEnd
  unfold EtcdPb.delRangeReqSize
  omega

theorem cmpsRoC_text : ∀ (ps : List Loc) (cs : List EtcdPb.CmpC),
    ([∗list] q;c ∈ ps;cs, EtcdPb.cmpRoC (GF := GF) q c) ⊢
      [∗list] q;k ∈ ps;(cs.map fun c => redactCost (EtcdPb.cmpSize c)), Compare.textRoK q k
  | [], [] => by simp only [List.map_nil]; exact BIBase.Entails.rfl
  | [], _ :: _ => by iintro H; ihave %h := BigSepL2.bigSepL2_length $$ H; simp at h
  | _ :: _, [] => by iintro H; ihave %h := BigSepL2.bigSepL2_length $$ H; simp at h
  | q :: qs, c :: cs => by
    simp only [List.map_cons]
    iintro H
    icases BigSepL2.bigSepL2_cons.1 $$ H with ⟨H1, H2⟩
    iapply BigSepL2.bigSepL2_cons.2
    isplitl [H1]
    · iapply cmpRoC_text $$ H1
    · iapply cmpsRoC_text qs cs $$ H2

theorem cost_sum (l : List Nat) :
    ((l.map redactCost).map (· + 1)).sum ≤ 256 * (l.map EtcdPb.msgLen).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := msgLen_ge a
    simp only [List.map_cons, List.sum_cons, redactCost] at ih ⊢
    omega

mutual
theorem reqOpRoC_redact (l : Loc) : ∀ (c : EtcdPb.ReqOpC) (n : Nat), EtcdPb.reqOpDepth c ≤ n + 1 →
    EtcdPb.reqOpRoC (GF := GF) l c ⊢ RequestOp.redactWith (TxnRequest.redactN n) l (redactCost (EtcdPb.reqOpSize c))
  | ⟨none, uf⟩, n, _ => by
    simp only [EtcdPb.reqOpRoC, EtcdPb.reqOpURo, EtcdPb.reqOpSize]
    iintro ⟨%Hl, ⟨%iv, #H, %hu⟩, #HM, %Huf⟩
    ihave #HU := pbMsg_uf _ _ _ $$ HM
    unfold RequestOp.redactWith RequestOp.textRoWith RequestOp.unionRo
    isplitr
    · ipureintro; exact Hl
    iexists iv
    iframe H
    iright; iright
    isplitr
    · ipureintro; exact .inl hu
    isplitr
    · ipureintro; exact Hl
    iexists some 0, uf
    isplitr
    · ileft; ipureintro; exact hu
    iframe HU
    ipureintro
    refine ⟨ufWire_WFields Huf, fun c hc => ⟨0, rfl, ?_⟩⟩
    cases hc; unfold redactCost; omega
  | ⟨some (.range r), uf⟩, n, _ => by
    simp only [EtcdPb.reqOpRoC, EtcdPb.reqOpURo, EtcdPb.reqOpSize]
    iintro ⟨%Hl, ⟨%iv, #H, %w, %q, %hu, #HW, #HR⟩, #HM, %Huf⟩
    ihave #HU := pbMsg_uf _ _ _ $$ HM
    ihave #HR' := rangeReqRoC_text _ _ $$ HR
    unfold RequestOp.redactWith RequestOp.textRoWith RequestOp.unionRo
    isplitr
    · ipureintro; exact Hl
    iexists iv
    iframe H
    iright; iright
    isplitr
    · ipureintro; exact .inr (.inl ⟨w, hu.1⟩)
    isplitr
    · ipureintro; exact Hl
    iexists some (619 + 64 * EtcdPb.rangeReqSize r), uf
    isplitr
    · iright; ileft
      iexists w, q
      iframe HW
      isplitr
      · ipureintro; exact hu.1
      iexists _
      iframe HR'
      ipureintro; intro x hx; cases hx; exact Nat.le_refl _
    iframe HU
    ipureintro
    refine ⟨ufWire_WFields Huf, fun c hc => ⟨_, rfl, ?_⟩⟩
    have := msgLen_ge (EtcdPb.rangeReqSize r)
    cases hc; unfold redactCost; omega
  | ⟨some (.delRange r), uf⟩, n, _ => by
    simp only [EtcdPb.reqOpRoC, EtcdPb.reqOpURo, EtcdPb.reqOpSize]
    iintro ⟨%Hl, ⟨%iv, #H, %w, %q, %hu, #HW, #HR⟩, #HM, %Huf⟩
    ihave #HU := pbMsg_uf _ _ _ $$ HM
    ihave #HR' := delRangeReqRoC_text _ _ $$ HR
    unfold RequestOp.redactWith RequestOp.textRoWith RequestOp.unionRo
    isplitr
    · ipureintro; exact Hl
    iexists iv
    iframe H
    iright; iright
    isplitr
    · ipureintro; exact .inr (.inr ⟨w, hu.1⟩)
    isplitr
    · ipureintro; exact Hl
    iexists some (73 + 64 * EtcdPb.delRangeReqSize r), uf
    isplitr
    · iright; iright; iright; ileft
      iexists w, q
      iframe HW
      isplitr
      · ipureintro; exact hu.1
      iexists _
      iframe HR'
      ipureintro; intro x hx; cases hx; exact Nat.le_refl _
    iframe HU
    ipureintro
    refine ⟨ufWire_WFields Huf, fun c hc => ⟨_, rfl, ?_⟩⟩
    have := msgLen_ge (EtcdPb.delRangeReqSize r)
    cases hc; unfold redactCost; omega
  | ⟨some (.put r), uf⟩, n, _ => by
    simp only [EtcdPb.reqOpRoC, EtcdPb.reqOpURo, EtcdPb.reqOpSize]
    iintro ⟨%Hl, ⟨%iv, #H, %w, %q, %hu, #HW, #HR⟩, -, -⟩
    ihave #HR' := putReqRoC_redact _ _ $$ HR
    unfold RequestOp.redactWith
    isplitr
    · ipureintro; exact Hl
    iexists iv
    iframe H
    ileft
    iexists w, q, _
    iframe HW HR'
    ipureintro
    have := msgLen_ge (EtcdPb.putReqSize r)
    exact ⟨hu.1, by unfold redactCost; omega⟩
  | ⟨some (.txn t), uf⟩, n, hn => by
    have ih := fun q => txnReqRoC_redact q t n (by simp only [EtcdPb.reqOpDepth] at hn; omega)
    simp only [EtcdPb.reqOpRoC, EtcdPb.reqOpURo, EtcdPb.reqOpSize]
    iintro ⟨%Hl, ⟨%iv, #H, %w, %q, %hu, #HW, #HR⟩, -, -⟩
    ihave #HR' := ih q $$ HR
    unfold RequestOp.redactWith
    isplitr
    · ipureintro; exact Hl
    iexists iv
    iframe H
    iright; ileft
    iexists w, q, _
    iframe HW HR'
    ipureintro
    have := msgLen_ge (EtcdPb.txnReqSize t)
    exact ⟨hu.1, by unfold redactCost; omega⟩
/-- **A frozen transaction gives what the redacting stringer reads.** -/
theorem txnReqRoC_redact (l : Loc) : ∀ (t : EtcdPb.TxnReqC) (n : Nat), EtcdPb.txnReqDepth t ≤ n →
    EtcdPb.txnReqRoC (GF := GF) l t ⊢ TxnRequest.redactN n l (redactCost (EtcdPb.txnReqSize t))
  | .mk cs ss fs uf, 0, hn => by simp only [EtcdPb.txnReqDepth] at hn; omega
  | .mk cs ss fs uf, n + 1, hn => by
    simp only [EtcdPb.txnReqDepth] at hn
    have ih1 := fun ps => reqOpsRoC_redact ps ss n (by omega)
    have ih2 := fun ps => reqOpsRoC_redact ps fs n (by omega)
    simp only [EtcdPb.txnReqRoC, EtcdPb.txnReqSize]
    iintro ⟨%Hl, ⟨⟨%s1, %ps1, #A1, #A2, #A3⟩, ⟨%s2, %ps2, #B1, #B2, #B3⟩, ⟨%s3, %ps3, #C1, #C2, #C3⟩⟩, -, -⟩
    ihave #A3' := cmpsRoC_text _ _ $$ A3
    ihave #B3' := ih1 ps2 $$ B3
    ihave #C3' := ih2 ps3 $$ C3
    unfold TxnRequest.redactN
    isplitr
    · ipureintro; exact Hl
    iexists s1, s2, s3, ps1, ps2, ps3, _, _, _
    iframe A1 A2 A3' B1 B2 B3' C1 C2 C3'
    ipureintro
    have h1 := cost_sum (cs.map EtcdPb.cmpSize)
    have h2 := cost_sum (ss.map EtcdPb.reqOpSize)
    have h3 := cost_sum (fs.map EtcdPb.reqOpSize)
    rw [EtcdPb.reqOpsSize_eq, EtcdPb.reqOpsSize_eq]
    simp only [List.map_map, Function.comp_def] at h1 h2 h3 ⊢
    unfold redactCost at h1 h2 h3 ⊢
    omega
theorem reqOpsRoC_redact : ∀ (ps : List Loc) (cs : List EtcdPb.ReqOpC) (n : Nat), EtcdPb.reqOpsDepth cs ≤ n + 1 →
    EtcdPb.reqOpsRoC (GF := GF) ps cs ⊢
      [∗list] q;k ∈ ps;(cs.map fun c => redactCost (EtcdPb.reqOpSize c)), RequestOp.redactWith (TxnRequest.redactN n) q k
  | [], [], _, _ => by
    simp only [List.map_nil]
    iintro -
    iapply BigSepL2.bigSepL2_nil.2
    itrivial
  | [], _ :: _, _, _ => by simp only [EtcdPb.reqOpsRoC]; iintro H; iexfalso; iexact H
  | _ :: _, [], _, _ => by simp only [EtcdPb.reqOpsRoC]; iintro H; iexfalso; iexact H
  | q :: qs, c :: cs, n, hn => by
    simp only [EtcdPb.reqOpsDepth] at hn
    have h1 := reqOpRoC_redact q c n (by omega)
    have h2 := reqOpsRoC_redact qs cs n (by omega)
    simp only [EtcdPb.reqOpsRoC, List.map_cons]
    iintro ⟨H1, H2⟩
    iapply BigSepL2.bigSepL2_cons.2
    isplitl [H1]
    · iapply h1 $$ H1
    · iapply h2 $$ H2
end

end laws

end EtcdGrove
end Perennial
