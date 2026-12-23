/-
**A partly filled read-only transaction reply's runtime cells** (the axiom `proto.Size.wp_proof`'s retirement,
2026-12-23): what `executeTxn`, `txn` and `Txn` return beside the shared view (`txn.roRespsRd`, `txn.roTxnRespRd`)
when the context is done during a range, as `TxnReplyRt.lean`'s `respsRt`/`txnRespRt` for a complete reply. Its
elements are `EtcdPb.respOpPart`: answered (frozen as protobuf's `ResponseOp`), or `newTxnResp`'s wrapper with
`ResponseRange` still nil. With the header's owned ids they make `EtcdPb.txnRespPart`, which the server's deferred
`proto.Size` takes (`WarnSizeOk.lean`: `sizeOk_txnRespPart`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.InvWarn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.TxnReplyRt
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnResponsePart

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A partly filled reply's elements** (persistent; beside `txn.roRespsRd`). -/
def txn.respsPartRt (resp : Loc) : IProp GF :=
  iprop(∃ (sl : GoSlice) (ps : List Loc),
    resp.[etcdserverpb.TxnResponse, go!"Responses"] ↦□ sl ∗ sl ↦*□ ps ∗ [∗list] p ∈ ps, respOpPart p)

instance txn.respsPartRt_persistent (resp : Loc) : Persistent (txn.respsPartRt (GF := GF) resp) := by
  unfold txn.respsPartRt; infer_instance

/-- **A partly filled reply's runtime cells** (persistent; beside `txn.roTxnRespRd`): both levels' hidden cells in
protobuf's invariant, unknown fields nil, and its elements (`txn.respsPartRt`). -/
def txn.txnRespPartRt (resp : Loc) : IProp GF :=
  iprop(pbMsg etcdserverpb.TxnResponse resp [] ∗ ∃ h : Loc,
    resp.[etcdserverpb.TxnResponse, go!"Header"] ↦□ h ∗ pbMsg etcdserverpb.ResponseHeader h [] ∗
    txn.respsPartRt resp)

instance txn.txnRespPartRt_persistent (resp : Loc) : Persistent (txn.txnRespPartRt (GF := GF) resp) := by
  unfold txn.txnRespPartRt; infer_instance

end defs

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.txn.Assumptions]

/-- The answered elements. -/
theorem txn.respOpPart_of_roC : ∀ (ps : List Loc) (cs : List RespOpC),
    respOpsRoC (GF := GF) ps cs ⊢ [∗list] p ∈ ps, respOpPart p
  | [], _ => by iintro -; iapply BigSepL.bigSepL_nil.2; itrivial
  | p :: ps, c :: cs => by
    have ih := txn.respOpPart_of_roC ps cs
    simp only [respOpsRoC]
    iintro ⟨Hp, H⟩
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hp]
    · iunfold respOpPart
      iright; iexists c; iexact Hp
    · iapply ih $$ H
  | _ :: _, [] => by simp only [respOpsRoC]; iintro H; iexfalso; iexact H

/-- The skeletons of gets, made read-only: the shared view, and protobuf's. -/
theorem txn.respOpPart_of_skel (s0 : List EtcdKv) :
    ∀ (ps : List Loc) (ops : List TxnOp), ops.all txn.opIsGet = true →
      txn.opsSkel (GF := GF) s0 ps ops ⊢ |==> (([∗list] p ∈ ps, txn.roOpRd p) ∗ [∗list] p ∈ ps, respOpPart p)
  | [], [], _ => by
    iintro -; imodintro
    isplitl
    · iapply BigSepL.bigSepL_nil.2; itrivial
    · iapply BigSepL.bigSepL_nil.2; itrivial
  | p :: ps, op :: ops, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    unfold txn.opsSkel
    iintro ⟨Hp, H⟩
    imod txn.respOpPart_of_skel s0 ps ops h.2 $$ H with ⟨H1, H2⟩
    cases op with
    | get o =>
      iunfold txn.opSkel at Hp
      icases Hp with ⟨%Hpn, #Hpb, %w, %Hwn, #Hu, Hw⟩
      ipersist Hw
      imodintro
      isplitl [H1]
      · iapply BigSepL.bigSepL_cons.2
        iframe H1
        iunfold txn.roOpRd
        isplitl []; · ipureintro; exact Hpn
        iexists w, null
        iframe Hu Hw
        ileft; ipureintro; rfl
      · iapply BigSepL.bigSepL_cons.2
        iframe H2
        iunfold respOpPart
        ileft
        iunfold respOpRangeNil
        iframe Hpb
        isplitl []; · ipureintro; exact Hpn
        iexists w
        iframe Hu Hw
        ipureintro; exact Hwn
    | _ => simp [txn.opIsGet] at h
  | [], _ :: _, _ => by unfold txn.opsSkel; iintro H; iexfalso; iexact H
  | _ :: _, [], _ => by unfold txn.opsSkel; iintro H; iexfalso; iexact H

/-- **A partly filled read-only transaction's responses** (`txn.roOps_split`, with protobuf's view of each): the
ranges before the `n`-th answered, the others' skeletons. -/
theorem txn.roOps_splitPart (skip : Bool) (s0 : List EtcdKv) (rv : w64) (s : List EtcdKv) (ps : List Loc)
    (ops : List TxnOp) (rs : List TxnOpResult) (cs : List RespOpC) (n : Nat) (hg : ops.all txn.opIsGet = true) :
    txn.responseOpsIs (GF := GF) skip s0 rv s (ps.take n) (ops.take n) rs ⊢ respOpsRoC (ps.take n) cs -∗
      txn.opsSkel s0 (ps.drop n) (ops.drop n) -∗
        |==> (([∗list] p ∈ ps, txn.roOpRd p) ∗ [∗list] p ∈ ps, respOpPart p) := by
  iintro #Hd #Hc Hs
  have hg1 : (ops.take n).all txn.opIsGet = true := by
    rw [List.all_eq_true] at hg ⊢; intro x hx; exact hg x (List.mem_of_mem_take hx)
  have hg2 : (ops.drop n).all txn.opIsGet = true := by
    rw [List.all_eq_true] at hg ⊢; intro x hx; exact hg x (List.mem_of_mem_drop hx)
  ihave H1 := txn.roOps_of_responseOpsIs skip s0 rv s _ _ rs hg1 $$ Hd
  ihave H2 := txn.respOpPart_of_roC _ cs $$ Hc
  imod txn.respOpPart_of_skel s0 _ _ hg2 $$ Hs with ⟨H3, H4⟩
  have hsplit (Φ : Loc → IProp GF) : (([∗list] p ∈ ps.take n, Φ p) ∗ ([∗list] p ∈ ps.drop n, Φ p)) ⊢
      [∗list] p ∈ ps, Φ p := by
    conv => rhs; rw [← List.take_append_drop n ps]
    exact BigSepL.bigSepL_append.2
  imodintro
  isplitl [H1 H3]
  · iapply hsplit; iframe H1 H3
  · iapply hsplit; iframe H2 H4

omit package_sem in
/-- **A partly filled reply with its header's owned ids is `EtcdPb.txnRespPart`**, with the way back to the ids. -/
theorem txn.txnRespPartRt_lent (resp : Loc) :
    txn.roTxnRespRd (GF := GF) resp ∗ txn.txnRespPartRt resp ∗
      txn.respHdrOwn (resp.[etcdserverpb.TxnResponse, go!"Header"]) ⊢
    ∃ c : HdrC, txnRespPart resp c ∗
      (txnRespPart resp c -∗ txn.respHdrOwn (resp.[etcdserverpb.TxnResponse, go!"Header"])) := by
  iintro ⟨#Hv, #Hrt, Hown⟩
  iunfold txn.roTxnRespRd at Hv
  icases Hv with ⟨%Hn, %h, %rev, %ok, #HH, %Hhn, #HR, #HS, -⟩
  iunfold txn.txnRespPartRt at Hrt
  icases Hrt with ⟨#Hpb, %h2, #HH2, #Hpbh, #Hrs⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH2
  subst e1
  iunfold txn.respsPartRt at Hrs
  icases Hrs with ⟨%sl, %ps, #Hsl, #Hps, #Hel⟩
  iunfold txn.respHdrOwn at Hown
  icases Hown with ⟨%h3, #HH3, -, %c0, %m0, %t0, %l0, H1, H2, H3, H4⟩
  ihave %e3 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH3
  subst e3
  iexists ⟨c0, m0, rev, t0, l0, []⟩
  isplitl [H1 H2 H3 H4]
  · iunfold txnRespPart
    isplitr
    · ipureintro; exact Hn
    isplitl
    · iexists h, ok, sl, ps
      iframe HH HS Hsl Hps Hel
      simp only [hdrLent, hdrFieldsQ]
      iframe Hpbh H1 H2 H3 H4 HR
      ipureintro; exact ⟨Hhn, ufWire_nil _⟩
    · iexact Hpb
  · iintro Hl
    iunfold txnRespPart at Hl
    icases Hl with ⟨-, ⟨%ph, %ok', %sl', %ps', #HH', -, -, -, -, Hh⟩, -⟩
    ihave %e' := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
    subst e'
    simp only [hdrLent, hdrFieldsQ]
    icases Hh with ⟨-, ⟨H1, H2, -, H4, H5⟩, -, -⟩
    iunfold txn.respHdrOwn
    iexists h
    iframe HH
    isplitr
    · ipureintro; exact Hhn
    iexists _, _, _, _
    iframe H1 H2 H4 H5

end lemmas

end EtcdGrove
end Perennial
