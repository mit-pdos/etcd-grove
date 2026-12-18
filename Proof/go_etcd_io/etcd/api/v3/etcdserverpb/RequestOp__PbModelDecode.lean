/-
The proofs of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/RequestOp__PbModelDecode.lean`,
`RequestOp__PbModelDecodeField.lean`, `TxnRequest__PbModelDecode.lean` and `TxnRequest__PbModelDecodeField.lean`,
together (a recursive group, `etc/recursive-groups.txt`): each `PbModelDecode` loops over its records with its
`PbModelDecodeField` at the same depth, which decodes a nested message at `depth - 1`, a transaction by
`TxnRequest.PbModelDecode`, an operation by `RequestOp.PbModelDecode`. By induction on the depth (`decode_joint`):
both `PbModelDecodeField`s at depth `d + 1` over both `PbModelDecode`s at `d`, both `PbModelDecode`s at `d + 1` over
their `PbModelDecodeField`s at `d + 1`; at depth 0 the decoders fail at once (`reqOpDecodeD 0 = none`), as Go's
recursion limit. Each loop as `RangeResponse`'s; `RequestOp`'s member decoded in place when the message holds
the same member, else into a new wrapper and an empty message, set only once decoded (as the generated code).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RequestOp__PbModelDecode
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RequestOp__PbModelDecodeField
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.TxnRequest__PbModelDecode
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.TxnRequest__PbModelDecodeField
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest__PbModelDecode
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest__PbModelDecode
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest__PbModelDecode
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.Compare__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnRequestFresh
public import Net.Spec.models_lab.pbcodec.ConsumeFieldTag
public import Net.Spec.models_lab.pbcodec.ConsumeBytes
public import Net.Spec.models_lab.pbcodec.SkipField
public import Net.Spec.models_lab.pbcodec.AppendTag
public import Net.Proof.models_lab.pbcodec.WireDefs
public import Proof.go_etcd_io.raft.v3.PbEncLoop

@[expose] public section

-- Build speed: the unused-variables linter cost 0.8s of this module's CPU (2026-12-18; notes/STATUS.md,
-- "Build performance (2026-12-18)").
set_option linter.unusedVariables false

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]
variable [models_lab.pbcodec.Assumptions]

/-! ## The triples, one depth at a time -/

abbrev reqOpDecT (d : Nat) : Prop :=
  ∀ (l : Loc) (c : ReqOpC) (b : GoSlice) (dq : DFrac) (bs : List w8) (depth : w64), uint.nat depth = d →
  {{ reqOpDecSt (GF := GF) l c ∗ b ↦*{dq} bs }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.RequestOp.ty @!! go!"PbModelDecode"))
      (Val #b)) (Val #depth))
  {{ (ok : Bool), RET #ok; b ↦*{dq} bs ∗ ∃ c', reqOpDecSt l c' ∗
      ⌜match reqOpDecodeD d c bs with
        | none => ok = false
        | some c'' => ok = true ∧ c' = c''⌝ }}

abbrev txnReqDecT (d : Nat) : Prop :=
  ∀ (l : Loc) (t : TxnReqC) (b : GoSlice) (dq : DFrac) (bs : List w8) (depth : w64), uint.nat depth = d →
  {{ txnReqDecSt (GF := GF) l t ∗ b ↦*{dq} bs }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.TxnRequest.ty @!! go!"PbModelDecode"))
      (Val #b)) (Val #depth))
  {{ (ok : Bool), RET #ok; b ↦*{dq} bs ∗ ∃ t', txnReqDecSt l t' ∗
      ⌜match txnReqDecodeD d t bs with
        | none => ok = false
        | some t'' => ok = true ∧ t' = t''⌝ }}

abbrev reqOpFieldT (d : Nat) : Prop :=
  ∀ (l : Loc) (c : ReqOpC) (b : GoSlice) (dq : DFrac) (bs : List w8) (num typ depth : w64),
  uint.nat num < 2 ^ 29 → uint.nat typ < 8 → uint.nat depth = d + 1 →
  {{ reqOpDecSt (GF := GF) l c ∗ b ↦*{dq} bs }}
    (App (App (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.RequestOp.ty
      @!! go!"PbModelDecodeField")) (Val #b)) (Val #num)) (Val #typ)) (Val #depth))
  {{ (k : w64) (ok : Bool), RET (PairV #k #ok); b ↦*{dq} bs ∗
      match reqOpStep d c (uint.nat num) (uint.nat typ) bs with
      | none => ⌜ok = false⌝ ∗ ∃ c', reqOpDecSt l c'
      | some (c', r) => ⌜ok = true ∧ uint.nat k = bs.length - r.length⌝ ∗ reqOpDecSt l c' }}

abbrev txnReqFieldT (d : Nat) : Prop :=
  ∀ (l : Loc) (t : TxnReqC) (b : GoSlice) (dq : DFrac) (bs : List w8) (num typ depth : w64),
  uint.nat num < 2 ^ 29 → uint.nat typ < 8 → uint.nat depth = d + 1 →
  {{ txnReqDecSt (GF := GF) l t ∗ b ↦*{dq} bs }}
    (App (App (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.TxnRequest.ty
      @!! go!"PbModelDecodeField")) (Val #b)) (Val #num)) (Val #typ)) (Val #depth))
  {{ (k : w64) (ok : Bool), RET (PairV #k #ok); b ↦*{dq} bs ∗
      match txnReqStep d t (uint.nat num) (uint.nat typ) bs with
      | none => ⌜ok = false⌝ ∗ ∃ t', txnReqDecSt l t'
      | some (t', r) => ⌜ok = true ∧ uint.nat k = bs.length - r.length⌝ ∗ txnReqDecSt l t' }}

theorem reqOpDec_depth0 (depth : w64) (d : Nat) (h : uint.nat depth = d + 1) :
    (depth - W64 1 = W64 0) ↔ d = 0 := by
  constructor
  · intro e; have := congrArg uint.nat e; word
  · intro e; subst e; word

theorem reqOpDec_depth1 (depth : w64) (d : Nat) (h : uint.nat depth = d + 1) : uint.nat (depth - W64 1) = d := by
  word

theorem reqOpUDec_peek (iv : GoInterface) (o : Option ReqOpU) :
    reqOpUDec (GF := GF) iv o ⊢
      ⌜match o with
        | none => iv = interface.nil
        | some (.range _) => ∃ w : Loc, iv = interface.mkOk reqOpTyR #w
        | some (.put _) => ∃ w : Loc, iv = interface.mkOk reqOpTyP #w
        | some (.delRange _) => ∃ w : Loc, iv = interface.mkOk reqOpTyD #w
        | some (.txn _) => ∃ w : Loc, iv = interface.mkOk reqOpTyT #w⌝ ∗ reqOpUDec iv o := by
  rcases o with _ | (r | r | r | t) <;> simp only [reqOpUDec]
  · iintro %h; isplitr <;> ipureintro <;> exact h
  all_goals
    iintro ⟨%w, %q, %h, HW, HQ⟩
    isplitr
    · ipureintro; exact ⟨w, h.1⟩
    iexists w, q
    iframe
    ipureintro; exact h

set_option goose.wp.extras true

/-! ## `RequestOp.PbModelDecodeField` at `d + 1`, over `TxnRequest.PbModelDecode` at `d` -/

set_option maxHeartbeats 400000000 in
theorem reqOpField_step
    (wp_ConsumeBytes : models_lab.pbcodec.ConsumeBytes.spec (GF := GF) (hG := hG))
    (wp_SkipField : models_lab.pbcodec.SkipField.spec (GF := GF) (hG := hG))
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_RangeDecode : RangeRequest.PbModelDecode.spec (GF := GF) (hG := hG))
    (wp_PutDecode : PutRequest.PbModelDecode.spec (GF := GF) (hG := hG))
    (wp_DelRangeDecode : DeleteRangeRequest.PbModelDecode.spec (GF := GF) (hG := hG))
    (d : Nat) (IH : txnReqDecT (GF := GF) (hG := hG) d) : reqOpFieldT (GF := GF) (hG := hG) d := by
  intro l c b dq bs num typ depth hnum htyp hdepth
  rcases c with ⟨o, u⟩
  wp_start as ⟨Hst, Hb⟩
  iunfold reqOpDecSt at Hst
  icases Hst with ⟨%sv, Hl, HO, Hu, Hucap⟩
  obtain ⟨N, hN⟩ : ∃ N, uint.nat num = N := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, uint.nat typ = T := ⟨_, rfl⟩
  rw [hN, hT]
  have hw0 : uint.nat (W64 0) = 0 := rfl
  have hw1 : uint.nat (W64 1) = 1 := rfl
  have hw2 : uint.nat (W64 2) = 2 := rfl
  have hw3 : uint.nat (W64 3) = 3 := rfl
  have hw4 : uint.nat (W64 4) = 4 := rfl
  wp_auto
  repeat' wp_if_destruct
  all_goals first
    | (have hN' : N = 2 := by simp only [hw0, hw1, hw2, hw3, hw4] at hN; omega
       have hT' : T = 2 := by simp only [hw0, hw1, hw2, hw3, hw4] at hT; omega
       subst hN' hT'
       try simp only [hw2, hw2]
       rw [reqOpStep_len d ⟨o, u⟩ 2 (by decide)]
       wp_apply wp_ConsumeBytes $$ [$Hb] as %s %n %ok Hr
       cases hrl : EtcdGrove.Wire.readLen bs with
       | none =>
         simp only [hrl]
         icases Hr with ⟨%Hok, Hb⟩
         subst Hok
         wp_auto
         iapply HΦ
         iframe Hb
         isplitr
         · ipureintro; first | rfl | trivial
         iexists ⟨o, u⟩
         iunfold reqOpDecSt
         iexists sv
         iframe
       | some p =>
         obtain ⟨body, r⟩ := p
         simp only [hrl]
         icases Hr with ⟨%Hok, Hbody, Hw⟩
         obtain ⟨rfl, hn⟩ := Hok
         ihave ⟨%hpk, HO⟩ := reqOpUDec_peek _ _ $$ HO
         rcases o with _ | (r0 | r0 | r0 | t0)
         · try wp_auto
           rw [hpk]
           wp_auto
           irename : («$r0_ptr» ↦ (zero_val etcdserverpb.PutRequest) : IProp GF) => HZ
           ihave HQ := putReqDecSt_zero _ $$ HZ
           wp_apply (wp_PutDecode _ putReqEmpty s dq body (depth - W64 1)) $$ [$HQ $Hbody]
             as %ok2 ⟨Hbody, %c2, HQ, %Hok2⟩
           ihave Hb := Hw $$ Hbody
           simp only [reqOpApplyK, ReqOpN.rangeOr, ReqOpN.putOr, ReqOpN.delRangeOr, ReqOpN.txnOr]
           by_cases hz : d = 0
           · rw [ite_eq_left_of_eq_true _ _ (eq_true ((reqOpDec_depth0 depth d hdepth).2 hz))] at Hok2
             subst Hok2
             simp only [atDepth, hz, ite_true, Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨none, u⟩
             iunfold reqOpDecSt
             iexists sv
             iframe Hl Hu Hucap
             rw [hpk]
             iexact HO
           rw [ite_eq_right_of_eq_false _ _ (eq_false (fun e => hz ((reqOpDec_depth0 depth d hdepth).1 e)))] at Hok2
           simp only [atDepth, hz, ite_false]
           cases hd : putReqDecodeInto putReqEmpty body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             simp only [Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨none, u⟩
             iunfold reqOpDecSt
             iexists sv
             iframe Hl Hu Hucap
             rw [hpk]
             iexact HO
           | some c3 =>
             rw [hd] at Hok2
             obtain ⟨rfl, rfl⟩ := Hok2
             simp only [Option.map_some]
             wp_auto
             try simp only
             ihave HO' := reqOpUDec_put_intro _ _ _ $$ [HQ «$r0»]
             · iframe
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             iunfold reqOpDecSt
             iexists _
             iframe Hl Hu Hucap
             try simp only
             iframe
         · obtain ⟨w, hiv⟩ := hpk
           try wp_auto
           rw [hiv]
           wp_auto
           irename : («$r0_ptr» ↦ (zero_val etcdserverpb.PutRequest) : IProp GF) => HZ
           ihave HQ := putReqDecSt_zero _ $$ HZ
           wp_apply (wp_PutDecode _ putReqEmpty s dq body (depth - W64 1)) $$ [$HQ $Hbody]
             as %ok2 ⟨Hbody, %c2, HQ, %Hok2⟩
           ihave Hb := Hw $$ Hbody
           simp only [reqOpApplyK, ReqOpN.rangeOr, ReqOpN.putOr, ReqOpN.delRangeOr, ReqOpN.txnOr]
           by_cases hz : d = 0
           · rw [ite_eq_left_of_eq_true _ _ (eq_true ((reqOpDec_depth0 depth d hdepth).2 hz))] at Hok2
             subst Hok2
             simp only [atDepth, hz, ite_true, Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.range r0), u⟩
             iunfold reqOpDecSt
             iexists sv
             iframe Hl Hu Hucap
             rw [hiv]
             iexact HO
           rw [ite_eq_right_of_eq_false _ _ (eq_false (fun e => hz ((reqOpDec_depth0 depth d hdepth).1 e)))] at Hok2
           simp only [atDepth, hz, ite_false]
           cases hd : putReqDecodeInto putReqEmpty body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             simp only [Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.range r0), u⟩
             iunfold reqOpDecSt
             iexists sv
             iframe Hl Hu Hucap
             rw [hiv]
             iexact HO
           | some c3 =>
             rw [hd] at Hok2
             obtain ⟨rfl, rfl⟩ := Hok2
             simp only [Option.map_some]
             wp_auto
             try simp only
             ihave HO' := reqOpUDec_put_intro _ _ _ $$ [HQ «$r0»]
             · iframe
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             iunfold reqOpDecSt
             iexists _
             iframe Hl Hu Hucap
             try simp only
             iframe
         · obtain ⟨w, hiv⟩ := hpk
           try wp_auto
           rw [hiv]
           ihave ⟨%w', %q, %hiv', HW, HQ⟩ := reqOpUDec_put_elim _ _ $$ HO
           obtain ⟨hiv', hw⟩ := hiv'
           have ew : w = w' := (mkOk_inj (sem := sem) hiv').2
           subst ew
           ihave ⟨%hq, HQ⟩ := putReqDecSt_nn _ _ $$ HQ
           wp_auto
           try simp only [decide_eq_false hw]
           try wp_auto
           try simp only [decide_eq_false hq]
           try wp_auto
           wp_apply (wp_PutDecode q r0 s dq body (depth - W64 1)) $$ [$HQ $Hbody]
             as %ok2 ⟨Hbody, %c2, HQ, %Hok2⟩
           ihave Hb := Hw $$ Hbody
           simp only [reqOpApplyK, ReqOpN.rangeOr, ReqOpN.putOr, ReqOpN.delRangeOr, ReqOpN.txnOr]
           by_cases hz : d = 0
           · rw [ite_eq_left_of_eq_true _ _ (eq_true ((reqOpDec_depth0 depth d hdepth).2 hz))] at Hok2
             subst Hok2
             simp only [atDepth, hz, ite_true, Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.put c2), u⟩
             iunfold reqOpDecSt
             iexists sv
             iframe Hl Hu Hucap
             rw [hiv]
             iapply reqOpUDec_put_field w q c2 hw
             iframe
           rw [ite_eq_right_of_eq_false _ _ (eq_false (fun e => hz ((reqOpDec_depth0 depth d hdepth).1 e)))] at Hok2
           simp only [atDepth, hz, ite_false]
           cases hd : putReqDecodeInto r0 body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             simp only [Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.put c2), u⟩
             iunfold reqOpDecSt
             iexists sv
             iframe Hl Hu Hucap
             rw [hiv]
             iapply reqOpUDec_put_field w q c2 hw
             iframe
           | some c3 =>
             rw [hd] at Hok2
             obtain ⟨rfl, rfl⟩ := Hok2
             simp only [Option.map_some]
             wp_auto
             try simp only
             ihave HO' := reqOpUDec_put_field w q _ hw $$ [HW HQ]
             · iframe
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             iunfold reqOpDecSt
             iexists _
             iframe Hl Hu Hucap
             try simp only
             iframe
         · obtain ⟨w, hiv⟩ := hpk
           try wp_auto
           rw [hiv]
           wp_auto
           irename : («$r0_ptr» ↦ (zero_val etcdserverpb.PutRequest) : IProp GF) => HZ
           ihave HQ := putReqDecSt_zero _ $$ HZ
           wp_apply (wp_PutDecode _ putReqEmpty s dq body (depth - W64 1)) $$ [$HQ $Hbody]
             as %ok2 ⟨Hbody, %c2, HQ, %Hok2⟩
           ihave Hb := Hw $$ Hbody
           simp only [reqOpApplyK, ReqOpN.rangeOr, ReqOpN.putOr, ReqOpN.delRangeOr, ReqOpN.txnOr]
           by_cases hz : d = 0
           · rw [ite_eq_left_of_eq_true _ _ (eq_true ((reqOpDec_depth0 depth d hdepth).2 hz))] at Hok2
             subst Hok2
             simp only [atDepth, hz, ite_true, Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.delRange r0), u⟩
             iunfold reqOpDecSt
             iexists sv
             iframe Hl Hu Hucap
             rw [hiv]
             iexact HO
           rw [ite_eq_right_of_eq_false _ _ (eq_false (fun e => hz ((reqOpDec_depth0 depth d hdepth).1 e)))] at Hok2
           simp only [atDepth, hz, ite_false]
           cases hd : putReqDecodeInto putReqEmpty body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             simp only [Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.delRange r0), u⟩
             iunfold reqOpDecSt
             iexists sv
             iframe Hl Hu Hucap
             rw [hiv]
             iexact HO
           | some c3 =>
             rw [hd] at Hok2
             obtain ⟨rfl, rfl⟩ := Hok2
             simp only [Option.map_some]
             wp_auto
             try simp only
             ihave HO' := reqOpUDec_put_intro _ _ _ $$ [HQ «$r0»]
             · iframe
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             iunfold reqOpDecSt
             iexists _
             iframe Hl Hu Hucap
             try simp only
             iframe
         · obtain ⟨w, hiv⟩ := hpk
           try wp_auto
           rw [hiv]
           wp_auto
           irename : («$r0_ptr» ↦ (zero_val etcdserverpb.PutRequest) : IProp GF) => HZ
           ihave HQ := putReqDecSt_zero _ $$ HZ
           wp_apply (wp_PutDecode _ putReqEmpty s dq body (depth - W64 1)) $$ [$HQ $Hbody]
             as %ok2 ⟨Hbody, %c2, HQ, %Hok2⟩
           ihave Hb := Hw $$ Hbody
           simp only [reqOpApplyK, ReqOpN.rangeOr, ReqOpN.putOr, ReqOpN.delRangeOr, ReqOpN.txnOr]
           by_cases hz : d = 0
           · rw [ite_eq_left_of_eq_true _ _ (eq_true ((reqOpDec_depth0 depth d hdepth).2 hz))] at Hok2
             subst Hok2
             simp only [atDepth, hz, ite_true, Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.txn t0), u⟩
             iunfold reqOpDecSt
             iexists sv
             iframe Hl Hu Hucap
             rw [hiv]
             iexact HO
           rw [ite_eq_right_of_eq_false _ _ (eq_false (fun e => hz ((reqOpDec_depth0 depth d hdepth).1 e)))] at Hok2
           simp only [atDepth, hz, ite_false]
           cases hd : putReqDecodeInto putReqEmpty body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             simp only [Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.txn t0), u⟩
             iunfold reqOpDecSt
             iexists sv
             iframe Hl Hu Hucap
             rw [hiv]
             iexact HO
           | some c3 =>
             rw [hd] at Hok2
             obtain ⟨rfl, rfl⟩ := Hok2
             simp only [Option.map_some]
             wp_auto
             try simp only
             ihave HO' := reqOpUDec_put_intro _ _ _ $$ [HQ «$r0»]
             · iframe
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             iunfold reqOpDecSt
             iexists _
             iframe Hl Hu Hucap
             try simp only
             iframe
      )
    | (have hN' : N = 3 := by simp only [hw0, hw1, hw2, hw3, hw4] at hN; omega
       have hT' : T = 2 := by simp only [hw0, hw1, hw2, hw3, hw4] at hT; omega
       subst hN' hT'
       try simp only [hw3, hw2]
       rw [reqOpStep_len d ⟨o, u⟩ 3 (by decide)]
       wp_apply wp_ConsumeBytes $$ [$Hb] as %s %n %ok Hr
       cases hrl : EtcdGrove.Wire.readLen bs with
       | none =>
         simp only [hrl]
         icases Hr with ⟨%Hok, Hb⟩
         subst Hok
         wp_auto
         iapply HΦ
         iframe Hb
         isplitr
         · ipureintro; first | rfl | trivial
         iexists ⟨o, u⟩
         iunfold reqOpDecSt
         iexists sv
         iframe
       | some p =>
         obtain ⟨body, r⟩ := p
         simp only [hrl]
         icases Hr with ⟨%Hok, Hbody, Hw⟩
         obtain ⟨rfl, hn⟩ := Hok
         ihave ⟨%hpk, HO⟩ := reqOpUDec_peek _ _ $$ HO
         rcases o with _ | (r0 | r0 | r0 | t0)
         · try wp_auto
           rw [hpk]
           wp_auto
           irename : («$r0_ptr» ↦ (zero_val etcdserverpb.DeleteRangeRequest) : IProp GF) => HZ
           ihave HQ := delRangeReqDecSt_zero _ $$ HZ
           wp_apply (wp_DelRangeDecode _ delRangeReqEmpty s dq body (depth - W64 1)) $$ [$HQ $Hbody]
             as %ok2 ⟨Hbody, %c2, HQ, %Hok2⟩
           ihave Hb := Hw $$ Hbody
           simp only [reqOpApplyK, ReqOpN.rangeOr, ReqOpN.putOr, ReqOpN.delRangeOr, ReqOpN.txnOr]
           by_cases hz : d = 0
           · rw [ite_eq_left_of_eq_true _ _ (eq_true ((reqOpDec_depth0 depth d hdepth).2 hz))] at Hok2
             subst Hok2
             simp only [atDepth, hz, ite_true, Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨none, u⟩
             iunfold reqOpDecSt
             iexists sv
             iframe Hl Hu Hucap
             rw [hpk]
             iexact HO
           rw [ite_eq_right_of_eq_false _ _ (eq_false (fun e => hz ((reqOpDec_depth0 depth d hdepth).1 e)))] at Hok2
           simp only [atDepth, hz, ite_false]
           cases hd : delRangeReqDecodeInto delRangeReqEmpty body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             simp only [Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨none, u⟩
             iunfold reqOpDecSt
             iexists sv
             iframe Hl Hu Hucap
             rw [hpk]
             iexact HO
           | some c3 =>
             rw [hd] at Hok2
             obtain ⟨rfl, rfl⟩ := Hok2
             simp only [Option.map_some]
             wp_auto
             try simp only
             ihave HO' := reqOpUDec_delRange_intro _ _ _ $$ [HQ «$r0»]
             · iframe
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             iunfold reqOpDecSt
             iexists _
             iframe Hl Hu Hucap
             try simp only
             iframe
         · obtain ⟨w, hiv⟩ := hpk
           try wp_auto
           rw [hiv]
           wp_auto
           irename : («$r0_ptr» ↦ (zero_val etcdserverpb.DeleteRangeRequest) : IProp GF) => HZ
           ihave HQ := delRangeReqDecSt_zero _ $$ HZ
           wp_apply (wp_DelRangeDecode _ delRangeReqEmpty s dq body (depth - W64 1)) $$ [$HQ $Hbody]
             as %ok2 ⟨Hbody, %c2, HQ, %Hok2⟩
           ihave Hb := Hw $$ Hbody
           simp only [reqOpApplyK, ReqOpN.rangeOr, ReqOpN.putOr, ReqOpN.delRangeOr, ReqOpN.txnOr]
           by_cases hz : d = 0
           · rw [ite_eq_left_of_eq_true _ _ (eq_true ((reqOpDec_depth0 depth d hdepth).2 hz))] at Hok2
             subst Hok2
             simp only [atDepth, hz, ite_true, Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.range r0), u⟩
             iunfold reqOpDecSt
             iexists sv
             iframe Hl Hu Hucap
             rw [hiv]
             iexact HO
           rw [ite_eq_right_of_eq_false _ _ (eq_false (fun e => hz ((reqOpDec_depth0 depth d hdepth).1 e)))] at Hok2
           simp only [atDepth, hz, ite_false]
           cases hd : delRangeReqDecodeInto delRangeReqEmpty body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             simp only [Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.range r0), u⟩
             iunfold reqOpDecSt
             iexists sv
             iframe Hl Hu Hucap
             rw [hiv]
             iexact HO
           | some c3 =>
             rw [hd] at Hok2
             obtain ⟨rfl, rfl⟩ := Hok2
             simp only [Option.map_some]
             wp_auto
             try simp only
             ihave HO' := reqOpUDec_delRange_intro _ _ _ $$ [HQ «$r0»]
             · iframe
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             iunfold reqOpDecSt
             iexists _
             iframe Hl Hu Hucap
             try simp only
             iframe
         · obtain ⟨w, hiv⟩ := hpk
           try wp_auto
           rw [hiv]
           wp_auto
           irename : («$r0_ptr» ↦ (zero_val etcdserverpb.DeleteRangeRequest) : IProp GF) => HZ
           ihave HQ := delRangeReqDecSt_zero _ $$ HZ
           wp_apply (wp_DelRangeDecode _ delRangeReqEmpty s dq body (depth - W64 1)) $$ [$HQ $Hbody]
             as %ok2 ⟨Hbody, %c2, HQ, %Hok2⟩
           ihave Hb := Hw $$ Hbody
           simp only [reqOpApplyK, ReqOpN.rangeOr, ReqOpN.putOr, ReqOpN.delRangeOr, ReqOpN.txnOr]
           by_cases hz : d = 0
           · rw [ite_eq_left_of_eq_true _ _ (eq_true ((reqOpDec_depth0 depth d hdepth).2 hz))] at Hok2
             subst Hok2
             simp only [atDepth, hz, ite_true, Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.put r0), u⟩
             iunfold reqOpDecSt
             iexists sv
             iframe Hl Hu Hucap
             rw [hiv]
             iexact HO
           rw [ite_eq_right_of_eq_false _ _ (eq_false (fun e => hz ((reqOpDec_depth0 depth d hdepth).1 e)))] at Hok2
           simp only [atDepth, hz, ite_false]
           cases hd : delRangeReqDecodeInto delRangeReqEmpty body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             simp only [Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.put r0), u⟩
             iunfold reqOpDecSt
             iexists sv
             iframe Hl Hu Hucap
             rw [hiv]
             iexact HO
           | some c3 =>
             rw [hd] at Hok2
             obtain ⟨rfl, rfl⟩ := Hok2
             simp only [Option.map_some]
             wp_auto
             try simp only
             ihave HO' := reqOpUDec_delRange_intro _ _ _ $$ [HQ «$r0»]
             · iframe
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             iunfold reqOpDecSt
             iexists _
             iframe Hl Hu Hucap
             try simp only
             iframe
         · obtain ⟨w, hiv⟩ := hpk
           try wp_auto
           rw [hiv]
           ihave ⟨%w', %q, %hiv', HW, HQ⟩ := reqOpUDec_delRange_elim _ _ $$ HO
           obtain ⟨hiv', hw⟩ := hiv'
           have ew : w = w' := (mkOk_inj (sem := sem) hiv').2
           subst ew
           ihave ⟨%hq, HQ⟩ := delRangeReqDecSt_nn _ _ $$ HQ
           wp_auto
           try simp only [decide_eq_false hw]
           try wp_auto
           try simp only [decide_eq_false hq]
           try wp_auto
           wp_apply (wp_DelRangeDecode q r0 s dq body (depth - W64 1)) $$ [$HQ $Hbody]
             as %ok2 ⟨Hbody, %c2, HQ, %Hok2⟩
           ihave Hb := Hw $$ Hbody
           simp only [reqOpApplyK, ReqOpN.rangeOr, ReqOpN.putOr, ReqOpN.delRangeOr, ReqOpN.txnOr]
           by_cases hz : d = 0
           · rw [ite_eq_left_of_eq_true _ _ (eq_true ((reqOpDec_depth0 depth d hdepth).2 hz))] at Hok2
             subst Hok2
             simp only [atDepth, hz, ite_true, Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.delRange c2), u⟩
             iunfold reqOpDecSt
             iexists sv
             iframe Hl Hu Hucap
             rw [hiv]
             iapply reqOpUDec_delRange_field w q c2 hw
             iframe
           rw [ite_eq_right_of_eq_false _ _ (eq_false (fun e => hz ((reqOpDec_depth0 depth d hdepth).1 e)))] at Hok2
           simp only [atDepth, hz, ite_false]
           cases hd : delRangeReqDecodeInto r0 body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             simp only [Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.delRange c2), u⟩
             iunfold reqOpDecSt
             iexists sv
             iframe Hl Hu Hucap
             rw [hiv]
             iapply reqOpUDec_delRange_field w q c2 hw
             iframe
           | some c3 =>
             rw [hd] at Hok2
             obtain ⟨rfl, rfl⟩ := Hok2
             simp only [Option.map_some]
             wp_auto
             try simp only
             ihave HO' := reqOpUDec_delRange_field w q _ hw $$ [HW HQ]
             · iframe
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             iunfold reqOpDecSt
             iexists _
             iframe Hl Hu Hucap
             try simp only
             iframe
         · obtain ⟨w, hiv⟩ := hpk
           try wp_auto
           rw [hiv]
           wp_auto
           irename : («$r0_ptr» ↦ (zero_val etcdserverpb.DeleteRangeRequest) : IProp GF) => HZ
           ihave HQ := delRangeReqDecSt_zero _ $$ HZ
           wp_apply (wp_DelRangeDecode _ delRangeReqEmpty s dq body (depth - W64 1)) $$ [$HQ $Hbody]
             as %ok2 ⟨Hbody, %c2, HQ, %Hok2⟩
           ihave Hb := Hw $$ Hbody
           simp only [reqOpApplyK, ReqOpN.rangeOr, ReqOpN.putOr, ReqOpN.delRangeOr, ReqOpN.txnOr]
           by_cases hz : d = 0
           · rw [ite_eq_left_of_eq_true _ _ (eq_true ((reqOpDec_depth0 depth d hdepth).2 hz))] at Hok2
             subst Hok2
             simp only [atDepth, hz, ite_true, Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.txn t0), u⟩
             iunfold reqOpDecSt
             iexists sv
             iframe Hl Hu Hucap
             rw [hiv]
             iexact HO
           rw [ite_eq_right_of_eq_false _ _ (eq_false (fun e => hz ((reqOpDec_depth0 depth d hdepth).1 e)))] at Hok2
           simp only [atDepth, hz, ite_false]
           cases hd : delRangeReqDecodeInto delRangeReqEmpty body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             simp only [Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.txn t0), u⟩
             iunfold reqOpDecSt
             iexists sv
             iframe Hl Hu Hucap
             rw [hiv]
             iexact HO
           | some c3 =>
             rw [hd] at Hok2
             obtain ⟨rfl, rfl⟩ := Hok2
             simp only [Option.map_some]
             wp_auto
             try simp only
             ihave HO' := reqOpUDec_delRange_intro _ _ _ $$ [HQ «$r0»]
             · iframe
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             iunfold reqOpDecSt
             iexists _
             iframe Hl Hu Hucap
             try simp only
             iframe
      )
    | (have hN' : N = 4 := by simp only [hw0, hw1, hw2, hw3, hw4] at hN; omega
       have hT' : T = 2 := by simp only [hw0, hw1, hw2, hw3, hw4] at hT; omega
       subst hN' hT'
       try simp only [hw4, hw2]
       rw [reqOpStep_len d ⟨o, u⟩ 4 (by decide)]
       wp_apply wp_ConsumeBytes $$ [$Hb] as %s %n %ok Hr
       cases hrl : EtcdGrove.Wire.readLen bs with
       | none =>
         simp only [hrl]
         icases Hr with ⟨%Hok, Hb⟩
         subst Hok
         wp_auto
         iapply HΦ
         iframe Hb
         isplitr
         · ipureintro; first | rfl | trivial
         iexists ⟨o, u⟩
         iunfold reqOpDecSt
         iexists sv
         iframe
       | some p =>
         obtain ⟨body, r⟩ := p
         simp only [hrl]
         icases Hr with ⟨%Hok, Hbody, Hw⟩
         obtain ⟨rfl, hn⟩ := Hok
         ihave ⟨%hpk, HO⟩ := reqOpUDec_peek _ _ $$ HO
         rcases o with _ | (r0 | r0 | r0 | t0)
         · try wp_auto
           rw [hpk]
           wp_auto
           irename : («$r0_ptr» ↦ (zero_val etcdserverpb.TxnRequest) : IProp GF) => HZ
           ihave HQ := txnReqDecSt_zero _ $$ HZ
           wp_apply (IH _ txnReqEmpty s dq body (depth - W64 1) (reqOpDec_depth1 depth d hdepth)) $$ [$HQ $Hbody]
             as %ok2 ⟨Hbody, %c2, HQ, %Hok2⟩
           ihave Hb := Hw $$ Hbody
           simp only [reqOpApplyK, ReqOpN.rangeOr, ReqOpN.putOr, ReqOpN.delRangeOr, ReqOpN.txnOr]
           cases hd : txnReqDecodeD d txnReqEmpty body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             simp only [Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨none, u⟩
             iunfold reqOpDecSt
             iexists sv
             iframe Hl Hu Hucap
             rw [hpk]
             iexact HO
           | some c3 =>
             rw [hd] at Hok2
             obtain ⟨rfl, rfl⟩ := Hok2
             simp only [Option.map_some]
             wp_auto
             try simp only
             ihave HO' := reqOpUDec_txn_intro _ _ _ $$ [HQ «$r0»]
             · iframe
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             iunfold reqOpDecSt
             iexists _
             iframe Hl Hu Hucap
             try simp only
             iframe
         · obtain ⟨w, hiv⟩ := hpk
           try wp_auto
           rw [hiv]
           wp_auto
           irename : («$r0_ptr» ↦ (zero_val etcdserverpb.TxnRequest) : IProp GF) => HZ
           ihave HQ := txnReqDecSt_zero _ $$ HZ
           wp_apply (IH _ txnReqEmpty s dq body (depth - W64 1) (reqOpDec_depth1 depth d hdepth)) $$ [$HQ $Hbody]
             as %ok2 ⟨Hbody, %c2, HQ, %Hok2⟩
           ihave Hb := Hw $$ Hbody
           simp only [reqOpApplyK, ReqOpN.rangeOr, ReqOpN.putOr, ReqOpN.delRangeOr, ReqOpN.txnOr]
           cases hd : txnReqDecodeD d txnReqEmpty body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             simp only [Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.range r0), u⟩
             iunfold reqOpDecSt
             iexists sv
             iframe Hl Hu Hucap
             rw [hiv]
             iexact HO
           | some c3 =>
             rw [hd] at Hok2
             obtain ⟨rfl, rfl⟩ := Hok2
             simp only [Option.map_some]
             wp_auto
             try simp only
             ihave HO' := reqOpUDec_txn_intro _ _ _ $$ [HQ «$r0»]
             · iframe
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             iunfold reqOpDecSt
             iexists _
             iframe Hl Hu Hucap
             try simp only
             iframe
         · obtain ⟨w, hiv⟩ := hpk
           try wp_auto
           rw [hiv]
           wp_auto
           irename : («$r0_ptr» ↦ (zero_val etcdserverpb.TxnRequest) : IProp GF) => HZ
           ihave HQ := txnReqDecSt_zero _ $$ HZ
           wp_apply (IH _ txnReqEmpty s dq body (depth - W64 1) (reqOpDec_depth1 depth d hdepth)) $$ [$HQ $Hbody]
             as %ok2 ⟨Hbody, %c2, HQ, %Hok2⟩
           ihave Hb := Hw $$ Hbody
           simp only [reqOpApplyK, ReqOpN.rangeOr, ReqOpN.putOr, ReqOpN.delRangeOr, ReqOpN.txnOr]
           cases hd : txnReqDecodeD d txnReqEmpty body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             simp only [Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.put r0), u⟩
             iunfold reqOpDecSt
             iexists sv
             iframe Hl Hu Hucap
             rw [hiv]
             iexact HO
           | some c3 =>
             rw [hd] at Hok2
             obtain ⟨rfl, rfl⟩ := Hok2
             simp only [Option.map_some]
             wp_auto
             try simp only
             ihave HO' := reqOpUDec_txn_intro _ _ _ $$ [HQ «$r0»]
             · iframe
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             iunfold reqOpDecSt
             iexists _
             iframe Hl Hu Hucap
             try simp only
             iframe
         · obtain ⟨w, hiv⟩ := hpk
           try wp_auto
           rw [hiv]
           wp_auto
           irename : («$r0_ptr» ↦ (zero_val etcdserverpb.TxnRequest) : IProp GF) => HZ
           ihave HQ := txnReqDecSt_zero _ $$ HZ
           wp_apply (IH _ txnReqEmpty s dq body (depth - W64 1) (reqOpDec_depth1 depth d hdepth)) $$ [$HQ $Hbody]
             as %ok2 ⟨Hbody, %c2, HQ, %Hok2⟩
           ihave Hb := Hw $$ Hbody
           simp only [reqOpApplyK, ReqOpN.rangeOr, ReqOpN.putOr, ReqOpN.delRangeOr, ReqOpN.txnOr]
           cases hd : txnReqDecodeD d txnReqEmpty body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             simp only [Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.delRange r0), u⟩
             iunfold reqOpDecSt
             iexists sv
             iframe Hl Hu Hucap
             rw [hiv]
             iexact HO
           | some c3 =>
             rw [hd] at Hok2
             obtain ⟨rfl, rfl⟩ := Hok2
             simp only [Option.map_some]
             wp_auto
             try simp only
             ihave HO' := reqOpUDec_txn_intro _ _ _ $$ [HQ «$r0»]
             · iframe
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             iunfold reqOpDecSt
             iexists _
             iframe Hl Hu Hucap
             try simp only
             iframe
         · obtain ⟨w, hiv⟩ := hpk
           try wp_auto
           rw [hiv]
           ihave ⟨%w', %q, %hiv', HW, HQ⟩ := reqOpUDec_txn_elim _ _ $$ HO
           obtain ⟨hiv', hw⟩ := hiv'
           have ew : w = w' := (mkOk_inj (sem := sem) hiv').2
           subst ew
           ihave ⟨%hq, HQ⟩ := txnReqDecSt_nn _ _ $$ HQ
           wp_auto
           try simp only [decide_eq_false hw]
           try wp_auto
           try simp only [decide_eq_false hq]
           try wp_auto
           wp_apply (IH q t0 s dq body (depth - W64 1) (reqOpDec_depth1 depth d hdepth)) $$ [$HQ $Hbody]
             as %ok2 ⟨Hbody, %c2, HQ, %Hok2⟩
           ihave Hb := Hw $$ Hbody
           simp only [reqOpApplyK, ReqOpN.rangeOr, ReqOpN.putOr, ReqOpN.delRangeOr, ReqOpN.txnOr]
           cases hd : txnReqDecodeD d t0 body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             simp only [Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.txn c2), u⟩
             iunfold reqOpDecSt
             iexists sv
             iframe Hl Hu Hucap
             rw [hiv]
             iapply reqOpUDec_txn_field w q c2 hw
             iframe
           | some c3 =>
             rw [hd] at Hok2
             obtain ⟨rfl, rfl⟩ := Hok2
             simp only [Option.map_some]
             wp_auto
             try simp only
             ihave HO' := reqOpUDec_txn_field w q _ hw $$ [HW HQ]
             · iframe
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             iunfold reqOpDecSt
             iexists _
             iframe Hl Hu Hucap
             try simp only
             iframe
      )
    | (have hN' : N = 1 := by simp only [hw0, hw1, hw2, hw3, hw4] at hN; omega
       have hT' : T = 2 := by simp only [hw0, hw1, hw2, hw3, hw4] at hT; omega
       subst hN' hT'
       try simp only [hw1, hw2]
       rw [reqOpStep_len d ⟨o, u⟩ 1 (by decide)]
       wp_apply wp_ConsumeBytes $$ [$Hb] as %s %n %ok Hr
       cases hrl : EtcdGrove.Wire.readLen bs with
       | none =>
         simp only [hrl]
         icases Hr with ⟨%Hok, Hb⟩
         subst Hok
         wp_auto
         iapply HΦ
         iframe Hb
         isplitr
         · ipureintro; first | rfl | trivial
         iexists ⟨o, u⟩
         iunfold reqOpDecSt
         iexists sv
         iframe
       | some p =>
         obtain ⟨body, r⟩ := p
         simp only [hrl]
         icases Hr with ⟨%Hok, Hbody, Hw⟩
         obtain ⟨rfl, hn⟩ := Hok
         ihave ⟨%hpk, HO⟩ := reqOpUDec_peek _ _ $$ HO
         rcases o with _ | (r0 | r0 | r0 | t0)
         · try wp_auto
           rw [hpk]
           wp_auto
           irename : («$r0_ptr» ↦ (zero_val etcdserverpb.RangeRequest) : IProp GF) => HZ
           ihave HQ := rangeReqDecSt_zero _ $$ HZ
           wp_apply (wp_RangeDecode _ rangeReqEmpty s dq body (depth - W64 1)) $$ [$HQ $Hbody]
             as %ok2 ⟨Hbody, %c2, HQ, %Hok2⟩
           ihave Hb := Hw $$ Hbody
           simp only [reqOpApplyK, ReqOpN.rangeOr, ReqOpN.putOr, ReqOpN.delRangeOr, ReqOpN.txnOr]
           by_cases hz : d = 0
           · rw [ite_eq_left_of_eq_true _ _ (eq_true ((reqOpDec_depth0 depth d hdepth).2 hz))] at Hok2
             subst Hok2
             simp only [atDepth, hz, ite_true, Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨none, u⟩
             iunfold reqOpDecSt
             iexists sv
             iframe Hl Hu Hucap
             rw [hpk]
             iexact HO
           rw [ite_eq_right_of_eq_false _ _ (eq_false (fun e => hz ((reqOpDec_depth0 depth d hdepth).1 e)))] at Hok2
           simp only [atDepth, hz, ite_false]
           cases hd : rangeReqDecodeInto rangeReqEmpty body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             simp only [Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨none, u⟩
             iunfold reqOpDecSt
             iexists sv
             iframe Hl Hu Hucap
             rw [hpk]
             iexact HO
           | some c3 =>
             rw [hd] at Hok2
             obtain ⟨rfl, rfl⟩ := Hok2
             simp only [Option.map_some]
             wp_auto
             try simp only
             ihave HO' := reqOpUDec_range_intro _ _ _ $$ [HQ «$r0»]
             · iframe
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             iunfold reqOpDecSt
             iexists _
             iframe Hl Hu Hucap
             try simp only
             iframe
         · obtain ⟨w, hiv⟩ := hpk
           try wp_auto
           rw [hiv]
           ihave ⟨%w', %q, %hiv', HW, HQ⟩ := reqOpUDec_range_elim _ _ $$ HO
           obtain ⟨hiv', hw⟩ := hiv'
           have ew : w = w' := (mkOk_inj (sem := sem) hiv').2
           subst ew
           ihave ⟨%hq, HQ⟩ := rangeReqDecSt_nn _ _ $$ HQ
           wp_auto
           try simp only [decide_eq_false hw]
           try wp_auto
           try simp only [decide_eq_false hq]
           try wp_auto
           wp_apply (wp_RangeDecode q r0 s dq body (depth - W64 1)) $$ [$HQ $Hbody]
             as %ok2 ⟨Hbody, %c2, HQ, %Hok2⟩
           ihave Hb := Hw $$ Hbody
           simp only [reqOpApplyK, ReqOpN.rangeOr, ReqOpN.putOr, ReqOpN.delRangeOr, ReqOpN.txnOr]
           by_cases hz : d = 0
           · rw [ite_eq_left_of_eq_true _ _ (eq_true ((reqOpDec_depth0 depth d hdepth).2 hz))] at Hok2
             subst Hok2
             simp only [atDepth, hz, ite_true, Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.range c2), u⟩
             iunfold reqOpDecSt
             iexists sv
             iframe Hl Hu Hucap
             rw [hiv]
             iapply reqOpUDec_range_field w q c2 hw
             iframe
           rw [ite_eq_right_of_eq_false _ _ (eq_false (fun e => hz ((reqOpDec_depth0 depth d hdepth).1 e)))] at Hok2
           simp only [atDepth, hz, ite_false]
           cases hd : rangeReqDecodeInto r0 body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             simp only [Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.range c2), u⟩
             iunfold reqOpDecSt
             iexists sv
             iframe Hl Hu Hucap
             rw [hiv]
             iapply reqOpUDec_range_field w q c2 hw
             iframe
           | some c3 =>
             rw [hd] at Hok2
             obtain ⟨rfl, rfl⟩ := Hok2
             simp only [Option.map_some]
             wp_auto
             try simp only
             ihave HO' := reqOpUDec_range_field w q _ hw $$ [HW HQ]
             · iframe
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             iunfold reqOpDecSt
             iexists _
             iframe Hl Hu Hucap
             try simp only
             iframe
         · obtain ⟨w, hiv⟩ := hpk
           try wp_auto
           rw [hiv]
           wp_auto
           irename : («$r0_ptr» ↦ (zero_val etcdserverpb.RangeRequest) : IProp GF) => HZ
           ihave HQ := rangeReqDecSt_zero _ $$ HZ
           wp_apply (wp_RangeDecode _ rangeReqEmpty s dq body (depth - W64 1)) $$ [$HQ $Hbody]
             as %ok2 ⟨Hbody, %c2, HQ, %Hok2⟩
           ihave Hb := Hw $$ Hbody
           simp only [reqOpApplyK, ReqOpN.rangeOr, ReqOpN.putOr, ReqOpN.delRangeOr, ReqOpN.txnOr]
           by_cases hz : d = 0
           · rw [ite_eq_left_of_eq_true _ _ (eq_true ((reqOpDec_depth0 depth d hdepth).2 hz))] at Hok2
             subst Hok2
             simp only [atDepth, hz, ite_true, Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.put r0), u⟩
             iunfold reqOpDecSt
             iexists sv
             iframe Hl Hu Hucap
             rw [hiv]
             iexact HO
           rw [ite_eq_right_of_eq_false _ _ (eq_false (fun e => hz ((reqOpDec_depth0 depth d hdepth).1 e)))] at Hok2
           simp only [atDepth, hz, ite_false]
           cases hd : rangeReqDecodeInto rangeReqEmpty body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             simp only [Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.put r0), u⟩
             iunfold reqOpDecSt
             iexists sv
             iframe Hl Hu Hucap
             rw [hiv]
             iexact HO
           | some c3 =>
             rw [hd] at Hok2
             obtain ⟨rfl, rfl⟩ := Hok2
             simp only [Option.map_some]
             wp_auto
             try simp only
             ihave HO' := reqOpUDec_range_intro _ _ _ $$ [HQ «$r0»]
             · iframe
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             iunfold reqOpDecSt
             iexists _
             iframe Hl Hu Hucap
             try simp only
             iframe
         · obtain ⟨w, hiv⟩ := hpk
           try wp_auto
           rw [hiv]
           wp_auto
           irename : («$r0_ptr» ↦ (zero_val etcdserverpb.RangeRequest) : IProp GF) => HZ
           ihave HQ := rangeReqDecSt_zero _ $$ HZ
           wp_apply (wp_RangeDecode _ rangeReqEmpty s dq body (depth - W64 1)) $$ [$HQ $Hbody]
             as %ok2 ⟨Hbody, %c2, HQ, %Hok2⟩
           ihave Hb := Hw $$ Hbody
           simp only [reqOpApplyK, ReqOpN.rangeOr, ReqOpN.putOr, ReqOpN.delRangeOr, ReqOpN.txnOr]
           by_cases hz : d = 0
           · rw [ite_eq_left_of_eq_true _ _ (eq_true ((reqOpDec_depth0 depth d hdepth).2 hz))] at Hok2
             subst Hok2
             simp only [atDepth, hz, ite_true, Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.delRange r0), u⟩
             iunfold reqOpDecSt
             iexists sv
             iframe Hl Hu Hucap
             rw [hiv]
             iexact HO
           rw [ite_eq_right_of_eq_false _ _ (eq_false (fun e => hz ((reqOpDec_depth0 depth d hdepth).1 e)))] at Hok2
           simp only [atDepth, hz, ite_false]
           cases hd : rangeReqDecodeInto rangeReqEmpty body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             simp only [Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.delRange r0), u⟩
             iunfold reqOpDecSt
             iexists sv
             iframe Hl Hu Hucap
             rw [hiv]
             iexact HO
           | some c3 =>
             rw [hd] at Hok2
             obtain ⟨rfl, rfl⟩ := Hok2
             simp only [Option.map_some]
             wp_auto
             try simp only
             ihave HO' := reqOpUDec_range_intro _ _ _ $$ [HQ «$r0»]
             · iframe
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             iunfold reqOpDecSt
             iexists _
             iframe Hl Hu Hucap
             try simp only
             iframe
         · obtain ⟨w, hiv⟩ := hpk
           try wp_auto
           rw [hiv]
           wp_auto
           irename : («$r0_ptr» ↦ (zero_val etcdserverpb.RangeRequest) : IProp GF) => HZ
           ihave HQ := rangeReqDecSt_zero _ $$ HZ
           wp_apply (wp_RangeDecode _ rangeReqEmpty s dq body (depth - W64 1)) $$ [$HQ $Hbody]
             as %ok2 ⟨Hbody, %c2, HQ, %Hok2⟩
           ihave Hb := Hw $$ Hbody
           simp only [reqOpApplyK, ReqOpN.rangeOr, ReqOpN.putOr, ReqOpN.delRangeOr, ReqOpN.txnOr]
           by_cases hz : d = 0
           · rw [ite_eq_left_of_eq_true _ _ (eq_true ((reqOpDec_depth0 depth d hdepth).2 hz))] at Hok2
             subst Hok2
             simp only [atDepth, hz, ite_true, Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.txn t0), u⟩
             iunfold reqOpDecSt
             iexists sv
             iframe Hl Hu Hucap
             rw [hiv]
             iexact HO
           rw [ite_eq_right_of_eq_false _ _ (eq_false (fun e => hz ((reqOpDec_depth0 depth d hdepth).1 e)))] at Hok2
           simp only [atDepth, hz, ite_false]
           cases hd : rangeReqDecodeInto rangeReqEmpty body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             simp only [Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.txn t0), u⟩
             iunfold reqOpDecSt
             iexists sv
             iframe Hl Hu Hucap
             rw [hiv]
             iexact HO
           | some c3 =>
             rw [hd] at Hok2
             obtain ⟨rfl, rfl⟩ := Hok2
             simp only [Option.map_some]
             wp_auto
             try simp only
             ihave HO' := reqOpUDec_range_intro _ _ _ $$ [HQ «$r0»]
             · iframe
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             iunfold reqOpDecSt
             iexists _
             iframe Hl Hu Hucap
             try simp only
             iframe
      )
    | -- any other record: skipped, kept in the unknown fields
      (have hnk : ¬ ((N = 1 ∨ N = 2 ∨ N = 3 ∨ N = 4) ∧ T = 2) := by
         intro h
         rcases h with ⟨h1 | h1 | h1 | h1, h2⟩ <;> word
       wp_apply wp_SkipField $$ [$Hb] as %k %ok ⟨Hb, %Hr⟩
       have hU := reqOpStep_unknown d ⟨o, u⟩ N T bs hnk
       rw [hN, hT] at Hr
       cases hsk : EtcdGrove.Wire.skipE 10001 N T bs with
       | none =>
         rw [hsk] at Hr; subst Hr
         wp_auto
         iapply HΦ
         rw [hU, hsk]
         simp only [Option.map_none]
         iframe Hb
         isplitr
         · ipureintro; trivial
         iexists ⟨o, u⟩
         iunfold reqOpDecSt
         iexists sv
         iframe
       | some r =>
         rw [hsk] at Hr
         obtain ⟨rfl, hk⟩ := Hr
         wp_auto
         wp_apply (wp_AppendTag _ _ _ _ (Nat.lt_trans hnum (by decide)) htyp) $$ [$Hu $Hucap] as %u1 ⟨Hu, Hucap, -⟩
         try rw [hN]
         try rw [hT]
         ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
         ihave %Hbl := ownSlice_len _ _ _ $$ Hb
         have hks : sint.nat k = bs.length - r.length := by word
         rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word, by word⟩)]
         icases (ownSlice_split_all k b dq bs ⟨by word, by word⟩).1 $$ Hb with ⟨Hb1, Hb2⟩
         wp_apply wp_slice_append $$ [$Hu $Hucap $Hb1] as %u2 ⟨Hu, Hucap, Hb1⟩
         ihave Hb : b ↦*{dq} bs $$ [Hb1 Hb2]
         · iapply (ownSlice_split_all k b dq bs ⟨by word, by word⟩).2
           iframe
         iapply HΦ
         rw [hU, hsk]
         simp only [Option.map_some]
         iframe Hb
         isplitr
         · ipureintro; simp [hk]
         iunfold reqOpDecSt
         subst N T
         try simp only [hw0, hw1, hw2, hw3, hw4]
         iexists _
         iframe Hl HO
         rw [hks]
         try simp only
         iframe)

theorem reqOpDec_decide_true {P : Prop} [Decidable P] (h : (#(decide P) : val) = #true) : P := by
  have := GoGlobalContext.intoVal_inj_bool h; simpa using this

theorem reqOpDec_decide_false {P : Prop} [Decidable P] (h : ¬ (#(decide P) : val) = #true) : ¬ P :=
  fun hp => h (by simp [hp])

/-! ## `TxnRequest.PbModelDecodeField` at `d + 1`, over `RequestOp.PbModelDecode` at `d` -/

set_option maxHeartbeats 400000000 in
theorem txnReqField_step
    (wp_ConsumeBytes : models_lab.pbcodec.ConsumeBytes.spec (GF := GF) (hG := hG))
    (wp_SkipField : models_lab.pbcodec.SkipField.spec (GF := GF) (hG := hG))
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_CmpDecode : Compare.PbModelDecode.spec (GF := GF) (hG := hG))
    (d : Nat) (IH : reqOpDecT (GF := GF) (hG := hG) d) : txnReqFieldT (GF := GF) (hG := hG) d := by
  intro l t b dq bs num typ depth hnum htyp hdepth
  rcases t with ⟨tc, tsu, tf, tu⟩
  wp_start as ⟨Hst, Hb⟩
  iunfold txnReqDecSt at Hst
  icases Hst with ⟨%sv, Hl, H1, H2, H3, Hu, Hucap⟩
  obtain ⟨N, hN⟩ : ∃ N, uint.nat num = N := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, uint.nat typ = T := ⟨_, rfl⟩
  rw [hN, hT]
  have hw0 : uint.nat (W64 0) = 0 := rfl
  have hw1 : uint.nat (W64 1) = 1 := rfl
  have hw2 : uint.nat (W64 2) = 2 := rfl
  have hw3 : uint.nat (W64 3) = 3 := rfl
  wp_auto
  repeat' wp_if_destruct
  all_goals first
    | (have hN' : N = 1 := by simp only [hw0, hw1, hw2, hw3] at hN; omega
       have hT' : T = 2 := by simp only [hw0, hw1, hw2, hw3] at hT; omega
       subst hN' hT'
       try simp only [hw1, hw2]
       rw [txnReqStep_len d (.mk tc tsu tf tu) 1 (by decide)]
       wp_apply wp_ConsumeBytes $$ [$Hb] as %s %n %ok Hr
       cases hrl : EtcdGrove.Wire.readLen bs with
       | none =>
         simp only [hrl]
         icases Hr with ⟨%Hok, Hb⟩
         subst Hok
         wp_auto
         iapply HΦ
         iframe Hb
         isplitr
         · ipureintro; first | rfl | trivial
         iexists (.mk tc tsu tf tu)
         iunfold txnReqDecSt
         iexists sv
         iframe
       | some p =>
         obtain ⟨body, r⟩ := p
         simp only [hrl]
         icases Hr with ⟨%Hok, Hbody, Hw⟩
         obtain ⟨rfl, hn⟩ := Hok
         wp_auto
         irename : («$r0_ptr» ↦ (zero_val etcdserverpb.Compare) : IProp GF) => HZ
         ihave HE := cmpDecSt_zero _ $$ HZ
         wp_apply (wp_CmpDecode _ cmpEmpty s dq body (depth - W64 1)) $$ [$HE $Hbody] as %ok2 ⟨Hbody, %c2, HE, %Hok2⟩
         ihave Hb := Hw $$ Hbody
         simp only [txnReqApplyK]
         by_cases hz : d = 0
         · rw [ite_eq_left_of_eq_true _ _ (eq_true ((reqOpDec_depth0 depth d hdepth).2 hz))] at Hok2
           subst Hok2
           simp only [atDepth, hz, ite_true, Option.map_none]
           wp_auto
           iapply HΦ
           iframe Hb
           isplitr
           · ipureintro; first | rfl | trivial
           iexists (.mk tc tsu tf tu)
           iunfold txnReqDecSt
           iexists sv
           iframe
         rw [ite_eq_right_of_eq_false _ _ (eq_false (fun e => hz ((reqOpDec_depth0 depth d hdepth).1 e)))] at Hok2
         simp only [atDepth, hz, ite_false]
         cases hd : cmpDecodeInto cmpEmpty body with
         | none =>
           rw [hd] at Hok2; subst Hok2
           simp only [Option.map_none]
           wp_auto
           iapply HΦ
           iframe Hb
           isplitr
           · ipureintro; first | rfl | trivial
           iexists (.mk tc tsu tf tu)
           iunfold txnReqDecSt
           iexists sv
           iframe
         | some c3 =>
           rw [hd] at Hok2
           obtain ⟨rfl, rfl⟩ := Hok2
           simp only [Option.map_some]
           wp_auto
           icases H1 with ⟨%ps, Hps, Hpscap, Hbig⟩
           wp_apply (wp_slice_literal_nonnull (V := Loc) [«$r0_ptr»])
           isplitr
           · ipureintro; rfl
           iintro %pl %Hpl ⟨Hsl, Hslc⟩
           wp_auto
           wp_apply wp_slice_append $$ [$Hps $Hpscap $Hsl] as %ns ⟨Hps, Hpscap, -⟩
           try wp_auto
           iapply HΦ
           iframe Hb
           isplitr
           · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
           simp only [TxnReqC.addCompare, TxnReqC.compare_mk, TxnReqC.success_mk, TxnReqC.failure_mk, TxnReqC.uf_mk]
           iunfold txnReqDecSt
           iexists _
           iframe Hl Hu Hucap H2 H3
           iexists (ps ++ [«$r0_ptr»])
           iframe Hps Hpscap
           iapply BigSepL2.bigSepL2_snoc.2
           iframe
)
    | (have hN' : N = 2 := by simp only [hw0, hw1, hw2, hw3] at hN; omega
       have hT' : T = 2 := by simp only [hw0, hw1, hw2, hw3] at hT; omega
       subst hN' hT'
       try simp only [hw2, hw2]
       rw [txnReqStep_len d (.mk tc tsu tf tu) 2 (by decide)]
       wp_apply wp_ConsumeBytes $$ [$Hb] as %s %n %ok Hr
       cases hrl : EtcdGrove.Wire.readLen bs with
       | none =>
         simp only [hrl]
         icases Hr with ⟨%Hok, Hb⟩
         subst Hok
         wp_auto
         iapply HΦ
         iframe Hb
         isplitr
         · ipureintro; first | rfl | trivial
         iexists (.mk tc tsu tf tu)
         iunfold txnReqDecSt
         iexists sv
         iframe
       | some p =>
         obtain ⟨body, r⟩ := p
         simp only [hrl]
         icases Hr with ⟨%Hok, Hbody, Hw⟩
         obtain ⟨rfl, hn⟩ := Hok
         wp_auto
         irename : («$r0_ptr» ↦ (zero_val etcdserverpb.RequestOp) : IProp GF) => HZ
         ihave HE := reqOpDecSt_zero _ $$ HZ
         wp_apply (IH _ reqOpEmpty s dq body (depth - W64 1) (reqOpDec_depth1 depth d hdepth)) $$ [$HE $Hbody] as %ok2 ⟨Hbody, %c2, HE, %Hok2⟩
         ihave Hb := Hw $$ Hbody
         simp only [txnReqApplyK]
         cases hd : reqOpDecodeD d reqOpEmpty body with
         | none =>
           rw [hd] at Hok2; subst Hok2
           simp only [Option.map_none]
           wp_auto
           iapply HΦ
           iframe Hb
           isplitr
           · ipureintro; first | rfl | trivial
           iexists (.mk tc tsu tf tu)
           iunfold txnReqDecSt
           iexists sv
           iframe
         | some c3 =>
           rw [hd] at Hok2
           obtain ⟨rfl, rfl⟩ := Hok2
           simp only [Option.map_some]
           wp_auto
           icases H2 with ⟨%ps, Hps, Hpscap, Hbig⟩
           wp_apply (wp_slice_literal_nonnull (V := Loc) [«$r0_ptr»])
           isplitr
           · ipureintro; rfl
           iintro %pl %Hpl ⟨Hsl, Hslc⟩
           wp_auto
           wp_apply wp_slice_append $$ [$Hps $Hpscap $Hsl] as %ns ⟨Hps, Hpscap, -⟩
           try wp_auto
           iapply HΦ
           iframe Hb
           isplitr
           · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
           simp only [TxnReqC.addSuccess, TxnReqC.compare_mk, TxnReqC.success_mk, TxnReqC.failure_mk, TxnReqC.uf_mk]
           iunfold txnReqDecSt
           iexists _
           iframe Hl Hu Hucap H1 H3
           iexists (ps ++ [«$r0_ptr»])
           iframe Hps Hpscap
           iapply reqOpsDecSt_of
           ihave Hbig := reqOpsDecSt_to _ _ $$ Hbig
           iapply BigSepL2.bigSepL2_snoc.2
           iframe
)
    | (have hN' : N = 3 := by simp only [hw0, hw1, hw2, hw3] at hN; omega
       have hT' : T = 2 := by simp only [hw0, hw1, hw2, hw3] at hT; omega
       subst hN' hT'
       try simp only [hw3, hw2]
       rw [txnReqStep_len d (.mk tc tsu tf tu) 3 (by decide)]
       wp_apply wp_ConsumeBytes $$ [$Hb] as %s %n %ok Hr
       cases hrl : EtcdGrove.Wire.readLen bs with
       | none =>
         simp only [hrl]
         icases Hr with ⟨%Hok, Hb⟩
         subst Hok
         wp_auto
         iapply HΦ
         iframe Hb
         isplitr
         · ipureintro; first | rfl | trivial
         iexists (.mk tc tsu tf tu)
         iunfold txnReqDecSt
         iexists sv
         iframe
       | some p =>
         obtain ⟨body, r⟩ := p
         simp only [hrl]
         icases Hr with ⟨%Hok, Hbody, Hw⟩
         obtain ⟨rfl, hn⟩ := Hok
         wp_auto
         irename : («$r0_ptr» ↦ (zero_val etcdserverpb.RequestOp) : IProp GF) => HZ
         ihave HE := reqOpDecSt_zero _ $$ HZ
         wp_apply (IH _ reqOpEmpty s dq body (depth - W64 1) (reqOpDec_depth1 depth d hdepth)) $$ [$HE $Hbody] as %ok2 ⟨Hbody, %c2, HE, %Hok2⟩
         ihave Hb := Hw $$ Hbody
         simp only [txnReqApplyK]
         cases hd : reqOpDecodeD d reqOpEmpty body with
         | none =>
           rw [hd] at Hok2; subst Hok2
           simp only [Option.map_none]
           wp_auto
           iapply HΦ
           iframe Hb
           isplitr
           · ipureintro; first | rfl | trivial
           iexists (.mk tc tsu tf tu)
           iunfold txnReqDecSt
           iexists sv
           iframe
         | some c3 =>
           rw [hd] at Hok2
           obtain ⟨rfl, rfl⟩ := Hok2
           simp only [Option.map_some]
           wp_auto
           icases H3 with ⟨%ps, Hps, Hpscap, Hbig⟩
           wp_apply (wp_slice_literal_nonnull (V := Loc) [«$r0_ptr»])
           isplitr
           · ipureintro; rfl
           iintro %pl %Hpl ⟨Hsl, Hslc⟩
           wp_auto
           wp_apply wp_slice_append $$ [$Hps $Hpscap $Hsl] as %ns ⟨Hps, Hpscap, -⟩
           try wp_auto
           iapply HΦ
           iframe Hb
           isplitr
           · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
           simp only [TxnReqC.addFailure, TxnReqC.compare_mk, TxnReqC.success_mk, TxnReqC.failure_mk, TxnReqC.uf_mk]
           iunfold txnReqDecSt
           iexists _
           iframe Hl Hu Hucap H1 H2
           iexists (ps ++ [«$r0_ptr»])
           iframe Hps Hpscap
           iapply reqOpsDecSt_of
           ihave Hbig := reqOpsDecSt_to _ _ $$ Hbig
           iapply BigSepL2.bigSepL2_snoc.2
           iframe
)
    | -- any other record: skipped, kept in the unknown fields
      (have hnk : ¬ ((N = 1 ∨ N = 2 ∨ N = 3) ∧ T = 2) := by
         intro h
         rcases h with ⟨h1 | h1 | h1, h2⟩ <;> word
       wp_apply wp_SkipField $$ [$Hb] as %k %ok ⟨Hb, %Hr⟩
       have hU := txnReqStep_unknown d (.mk tc tsu tf tu) N T bs hnk
       rw [hN, hT] at Hr
       cases hsk : EtcdGrove.Wire.skipE 10001 N T bs with
       | none =>
         rw [hsk] at Hr; subst Hr
         wp_auto
         iapply HΦ
         rw [hU, hsk]
         simp only [Option.map_none]
         iframe Hb
         isplitr
         · ipureintro; trivial
         iexists (.mk tc tsu tf tu)
         iunfold txnReqDecSt
         iexists sv
         iframe
       | some r =>
         rw [hsk] at Hr
         obtain ⟨rfl, hk⟩ := Hr
         wp_auto
         wp_apply (wp_AppendTag _ _ _ _ (Nat.lt_trans hnum (by decide)) htyp) $$ [$Hu $Hucap] as %u1 ⟨Hu, Hucap, -⟩
         try rw [hN]
         try rw [hT]
         ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
         ihave %Hbl := ownSlice_len _ _ _ $$ Hb
         have hks : sint.nat k = bs.length - r.length := by word
         rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word, by word⟩)]
         icases (ownSlice_split_all k b dq bs ⟨by word, by word⟩).1 $$ Hb with ⟨Hb1, Hb2⟩
         wp_apply wp_slice_append $$ [$Hu $Hucap $Hb1] as %u2 ⟨Hu, Hucap, Hb1⟩
         ihave Hb : b ↦*{dq} bs $$ [Hb1 Hb2]
         · iapply (ownSlice_split_all k b dq bs ⟨by word, by word⟩).2
           iframe
         iapply HΦ
         rw [hU, hsk]
         simp only [Option.map_some]
         iframe Hb
         isplitr
         · ipureintro; simp [hk]
         simp only [TxnReqC.setUf, TxnReqC.compare_mk, TxnReqC.success_mk, TxnReqC.failure_mk, TxnReqC.uf_mk]
         iunfold txnReqDecSt
         subst N T
         try simp only [hw0, hw1, hw2, hw3]
         iexists _
         iframe Hl H1 H2 H3
         rw [hks]
         try simp only
         iframe)

/-! ## `RequestOp.PbModelDecode` at depth 0, and at `d + 1` over its `PbModelDecodeField` -/

theorem reqOpDecode_zero : reqOpDecT (GF := GF) (hG := hG) 0 := by
  intro l c b dq bs depth hdepth
  wp_start as ⟨Hst, Hb⟩
  wp_auto
  wp_if_destruct
  all_goals first
    | (iapply HΦ
       iframe Hb
       iexists c
       iframe
       ipureintro; simp [reqOpDecodeD])
    | (exfalso; word)

set_option maxHeartbeats 400000000 in
theorem reqOpDecode_step
    (wp_ConsumeFieldTag : models_lab.pbcodec.ConsumeFieldTag.spec (GF := GF) (hG := hG))
    (d : Nat) (wp_F : reqOpFieldT (GF := GF) (hG := hG) d) : reqOpDecT (GF := GF) (hG := hG) (d + 1) := by
  intro l c b dq bs depth hdepth
  wp_start as ⟨Hst, Hb⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  wp_auto
  wp_if_destruct
  · exfalso; word
  · have Hdepth := Hif
    ihave HI : (∃ (c' : ReqOpC) (iw : w64), "Hst" ∷ reqOpDecSt l c' ∗ "i" ∷ i_ptr ↦ iw ∗
        "%Hinv" ∷ ⌜uint.nat iw ≤ bs.length ∧
          reqOpDecodeD (d + 1) c bs = reqOpDecodeD (d + 1) c' (bs.drop (uint.nat iw))⌝ : IProp GF) $$ [Hst i]
    · iexists c, (W64 0)
      iframe
      ipureintro
      exact ⟨by word, by simp⟩
    wp_for HI
    obtain ⟨Hiw, Heq⟩ := Hinv
    wp_if_destruct
    · -- an iteration
      try replace Hif := reqOpDec_decide_true Hif
      ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
      have hsu : sint.nat iw = uint.nat iw := by word
      have hlt : uint.nat iw < bs.length := by word
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word, by have := Hwf.2; omega⟩)]
      icases (ownSlice_split_all iw b dq bs ⟨by word, by word⟩).1 $$ Hb with ⟨Hb1, Hb2⟩
      rw [hsu]
      wp_apply wp_ConsumeFieldTag $$ [$Hb2] as %num %typ %n %ok ⟨Hb2, %Hr⟩
      ihave Hb : b ↦*{dq} bs $$ [Hb1 Hb2]
      · iapply (ownSlice_split_all iw b dq bs ⟨by word, by word⟩).2
        rw [hsu]
        iframe
      have hne : bs.drop (uint.nat iw) ≠ [] := by
        intro e; have := congrArg List.length e; simp at this; omega
      have hstep := reqOpDecodeD_step d c' _ hne
      cases ht : EtcdGrove.Wire.readTag (2 ^ 29) (bs.drop (uint.nat iw)) with
      | none =>
        rw [ht] at Hr; subst Hr
        rw [ht] at hstep
        wp_auto
        wp_for_post
        iapply HΦ
        iframe
        ipureintro
        rw [Heq, hstep]
      | some t =>
        obtain ⟨n2, w2, r1⟩ := t
        rw [ht] at Hr
        obtain ⟨rfl, hn2, hw2, hn⟩ := Hr
        rw [ht] at hstep
        simp only at hstep
        obtain ⟨hb1, hb2, hb3⟩ := EtcdGrove.Wire.readTag_bounds ht
        have hr1 := EtcdGrove.Wire.readTag_drop ht
        have hs1 := EtcdGrove.Wire.readTag_suffix ht
        have hrl : (bs.drop (uint.nat iw)).length = bs.length - uint.nat iw := List.length_drop
        have hi' : uint.nat (iw + n) = uint.nat iw + ((bs.drop (uint.nat iw)).length - r1.length) := by
          word
        have hdrop' : bs.drop (uint.nat (iw + n)) = r1 := by
          rw [hi', ← List.drop_drop, ← hr1]
        have hi'le : uint.nat (iw + n) ≤ bs.length := by rw [hi']; omega
        wp_auto
        wp_if_destruct
        · -- an end-group tag at a message's level
          have hw4 : w2 = 4 := by rw [← hw2]; rfl
          rw [ite_eq_left_of_eq_true _ _ (eq_true hw4)] at hstep
          wp_for_post
          iapply HΦ
          iframe
          ipureintro
          rw [Heq, hstep]
        · have hw4 : w2 ≠ 4 := fun e => by apply Hif; rw [e] at hw2; word
          rw [ite_eq_right_of_eq_false _ _ (eq_false hw4)] at hstep
          have hsu' : sint.nat (iw + n) = uint.nat (iw + n) := by word
          rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word, by have := Hwf.2; omega⟩)]
          icases (ownSlice_split_all (iw + n) b dq bs ⟨by word, by word⟩).1 $$ Hb with ⟨Hb1, Hb2⟩
          rw [hsu', hdrop']
          wp_auto
          wp_apply (wp_F l c' _ dq r1 num typ depth (by rw [hn2]; exact hb2)
            (by rw [hw2]; exact hb3) hdepth) $$ [$Hst $Hb2] as %k %ok2 ⟨Hb2, HR⟩
          ihave Hb : b ↦*{dq} bs $$ [Hb1 Hb2]
          · iapply (ownSlice_split_all (iw + n) b dq bs ⟨by word, by word⟩).2
            rw [hsu', hdrop']
            iframe
          rw [hn2, hw2]
          cases hrs : reqOpStep d c' n2 w2 r1 with
          | none =>
            rw [hrs] at hstep
            simp only
            icases HR with ⟨%Hok2, %c'', Hst⟩
            subst Hok2
            wp_auto
            wp_for_post
            iapply HΦ
            iframe
            ipureintro
            rw [Heq, hstep]
          | some q =>
            obtain ⟨c'', r2⟩ := q
            rw [hrs] at hstep
            simp only
            icases HR with ⟨%Hok2, Hst⟩
            obtain ⟨rfl, hk⟩ := Hok2
            obtain ⟨hr2, hr2l⟩ := reqOpStep_drop hrs
            have hi'' : uint.nat (iw + n + k) = uint.nat (iw + n) + (r1.length - r2.length) := by
              rw [hi'] at hi'le ⊢
              have := congrArg List.length hdrop'
              simp only [List.length_drop] at this
              word
            wp_auto
            wp_for_post
            iframe
            iexists c'', (iw + n + k)
            iframe
            ipureintro
            refine ⟨?_, ?_⟩
            · rw [hi'']
              have := congrArg List.length hdrop'
              simp only [List.length_drop] at this
              omega
            · rw [Heq, hstep, hi'', ← List.drop_drop, hdrop', ← hr2]
    · -- the end of the input
      try replace Hif := reqOpDec_decide_false Hif
      have hend : bs.drop (uint.nat iw) = [] := by
        apply List.drop_eq_nil_of_le; word
      iapply HΦ
      iframe
      ipureintro
      rw [Heq, hend, reqOpDecodeD_nil]
      exact ⟨rfl, rfl⟩

/-! ## `TxnRequest.PbModelDecode` at depth 0, and at `d + 1` over its `PbModelDecodeField` -/

theorem txnReqDecode_zero : txnReqDecT (GF := GF) (hG := hG) 0 := by
  intro l t b dq bs depth hdepth
  wp_start as ⟨Hst, Hb⟩
  wp_auto
  wp_if_destruct
  all_goals first
    | (iapply HΦ
       iframe Hb
       iexists t
       iframe
       ipureintro; simp [txnReqDecodeD])
    | (exfalso; word)

set_option maxHeartbeats 400000000 in
theorem txnReqDecode_step
    (wp_ConsumeFieldTag : models_lab.pbcodec.ConsumeFieldTag.spec (GF := GF) (hG := hG))
    (d : Nat) (wp_F : txnReqFieldT (GF := GF) (hG := hG) d) : txnReqDecT (GF := GF) (hG := hG) (d + 1) := by
  intro l t b dq bs depth hdepth
  wp_start as ⟨Hst, Hb⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  wp_auto
  wp_if_destruct
  · exfalso; word
  · have Hdepth := Hif
    ihave HI : (∃ (c' : TxnReqC) (iw : w64), "Hst" ∷ txnReqDecSt l c' ∗ "i" ∷ i_ptr ↦ iw ∗
        "%Hinv" ∷ ⌜uint.nat iw ≤ bs.length ∧
          txnReqDecodeD (d + 1) t bs = txnReqDecodeD (d + 1) c' (bs.drop (uint.nat iw))⌝ : IProp GF) $$ [Hst i]
    · iexists t, (W64 0)
      iframe
      ipureintro
      exact ⟨by word, by simp⟩
    wp_for HI
    obtain ⟨Hiw, Heq⟩ := Hinv
    wp_if_destruct
    · -- an iteration
      try replace Hif := reqOpDec_decide_true Hif
      ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
      have hsu : sint.nat iw = uint.nat iw := by word
      have hlt : uint.nat iw < bs.length := by word
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word, by have := Hwf.2; omega⟩)]
      icases (ownSlice_split_all iw b dq bs ⟨by word, by word⟩).1 $$ Hb with ⟨Hb1, Hb2⟩
      rw [hsu]
      wp_apply wp_ConsumeFieldTag $$ [$Hb2] as %num %typ %n %ok ⟨Hb2, %Hr⟩
      ihave Hb : b ↦*{dq} bs $$ [Hb1 Hb2]
      · iapply (ownSlice_split_all iw b dq bs ⟨by word, by word⟩).2
        rw [hsu]
        iframe
      have hne : bs.drop (uint.nat iw) ≠ [] := by
        intro e; have := congrArg List.length e; simp at this; omega
      have hstep := txnReqDecodeD_step d c' _ hne
      cases ht : EtcdGrove.Wire.readTag (2 ^ 29) (bs.drop (uint.nat iw)) with
      | none =>
        rw [ht] at Hr; subst Hr
        rw [ht] at hstep
        wp_auto
        wp_for_post
        iapply HΦ
        iframe
        ipureintro
        rw [Heq, hstep]
      | some t =>
        obtain ⟨n2, w2, r1⟩ := t
        rw [ht] at Hr
        obtain ⟨rfl, hn2, hw2, hn⟩ := Hr
        rw [ht] at hstep
        simp only at hstep
        obtain ⟨hb1, hb2, hb3⟩ := EtcdGrove.Wire.readTag_bounds ht
        have hr1 := EtcdGrove.Wire.readTag_drop ht
        have hs1 := EtcdGrove.Wire.readTag_suffix ht
        have hrl : (bs.drop (uint.nat iw)).length = bs.length - uint.nat iw := List.length_drop
        have hi' : uint.nat (iw + n) = uint.nat iw + ((bs.drop (uint.nat iw)).length - r1.length) := by
          word
        have hdrop' : bs.drop (uint.nat (iw + n)) = r1 := by
          rw [hi', ← List.drop_drop, ← hr1]
        have hi'le : uint.nat (iw + n) ≤ bs.length := by rw [hi']; omega
        wp_auto
        wp_if_destruct
        · -- an end-group tag at a message's level
          have hw4 : w2 = 4 := by rw [← hw2]; rfl
          rw [ite_eq_left_of_eq_true _ _ (eq_true hw4)] at hstep
          wp_for_post
          iapply HΦ
          iframe
          ipureintro
          rw [Heq, hstep]
        · have hw4 : w2 ≠ 4 := fun e => by apply Hif; rw [e] at hw2; word
          rw [ite_eq_right_of_eq_false _ _ (eq_false hw4)] at hstep
          have hsu' : sint.nat (iw + n) = uint.nat (iw + n) := by word
          rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word, by have := Hwf.2; omega⟩)]
          icases (ownSlice_split_all (iw + n) b dq bs ⟨by word, by word⟩).1 $$ Hb with ⟨Hb1, Hb2⟩
          rw [hsu', hdrop']
          wp_auto
          wp_apply (wp_F l c' _ dq r1 num typ depth (by rw [hn2]; exact hb2)
            (by rw [hw2]; exact hb3) hdepth) $$ [$Hst $Hb2] as %k %ok2 ⟨Hb2, HR⟩
          ihave Hb : b ↦*{dq} bs $$ [Hb1 Hb2]
          · iapply (ownSlice_split_all (iw + n) b dq bs ⟨by word, by word⟩).2
            rw [hsu', hdrop']
            iframe
          rw [hn2, hw2]
          cases hrs : txnReqStep d c' n2 w2 r1 with
          | none =>
            rw [hrs] at hstep
            simp only
            icases HR with ⟨%Hok2, %c'', Hst⟩
            subst Hok2
            wp_auto
            wp_for_post
            iapply HΦ
            iframe
            ipureintro
            rw [Heq, hstep]
          | some q =>
            obtain ⟨c'', r2⟩ := q
            rw [hrs] at hstep
            simp only
            icases HR with ⟨%Hok2, Hst⟩
            obtain ⟨rfl, hk⟩ := Hok2
            obtain ⟨hr2, hr2l⟩ := txnReqStep_drop hrs
            have hi'' : uint.nat (iw + n + k) = uint.nat (iw + n) + (r1.length - r2.length) := by
              rw [hi'] at hi'le ⊢
              have := congrArg List.length hdrop'
              simp only [List.length_drop] at this
              word
            wp_auto
            wp_for_post
            iframe
            iexists c'', (iw + n + k)
            iframe
            ipureintro
            refine ⟨?_, ?_⟩
            · rw [hi'']
              have := congrArg List.length hdrop'
              simp only [List.length_drop] at this
              omega
            · rw [Heq, hstep, hi'', ← List.drop_drop, hdrop', ← hr2]
    · -- the end of the input
      try replace Hif := reqOpDec_decide_false Hif
      have hend : bs.drop (uint.nat iw) = [] := by
        apply List.drop_eq_nil_of_le; word
      iapply HΦ
      iframe
      ipureintro
      rw [Heq, hend, txnReqDecodeD_nil]
      exact ⟨rfl, rfl⟩

/-! ## The group, by induction on the depth -/

section joint
variable
    (wp_ConsumeFieldTag : models_lab.pbcodec.ConsumeFieldTag.spec (GF := GF) (hG := hG))
    (wp_ConsumeBytes : models_lab.pbcodec.ConsumeBytes.spec (GF := GF) (hG := hG))
    (wp_SkipField : models_lab.pbcodec.SkipField.spec (GF := GF) (hG := hG))
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_RangeDecode : RangeRequest.PbModelDecode.spec (GF := GF) (hG := hG))
    (wp_PutDecode : PutRequest.PbModelDecode.spec (GF := GF) (hG := hG))
    (wp_DelRangeDecode : DeleteRangeRequest.PbModelDecode.spec (GF := GF) (hG := hG))
    (wp_CmpDecode : Compare.PbModelDecode.spec (GF := GF) (hG := hG))

include wp_ConsumeFieldTag wp_ConsumeBytes wp_SkipField wp_AppendTag wp_RangeDecode wp_PutDecode
  wp_DelRangeDecode wp_CmpDecode in
/-- **Both `PbModelDecode`s at every depth** (by induction on the depth). -/
private theorem decode_joint : ∀ d : Nat,
    reqOpDecT (GF := GF) (hG := hG) d ∧ txnReqDecT (GF := GF) (hG := hG) d
  | 0 => ⟨reqOpDecode_zero, txnReqDecode_zero⟩
  | d + 1 =>
    ⟨reqOpDecode_step wp_ConsumeFieldTag d
        (reqOpField_step wp_ConsumeBytes wp_SkipField wp_AppendTag wp_RangeDecode wp_PutDecode wp_DelRangeDecode d
          (decode_joint d).2),
     txnReqDecode_step wp_ConsumeFieldTag d
        (txnReqField_step wp_ConsumeBytes wp_SkipField wp_AppendTag wp_CmpDecode d (decode_joint d).1)⟩

include wp_ConsumeFieldTag wp_ConsumeBytes wp_SkipField wp_AppendTag wp_RangeDecode wp_PutDecode
  wp_DelRangeDecode wp_CmpDecode in
theorem RequestOp.PbModelDecode.wp_proof : RequestOp.PbModelDecode.spec (GF := GF) (hG := hG) :=
  fun l c b dq bs depth =>
    (decode_joint wp_ConsumeFieldTag wp_ConsumeBytes wp_SkipField wp_AppendTag wp_RangeDecode wp_PutDecode
      wp_DelRangeDecode wp_CmpDecode (uint.nat depth)).1 l c b dq bs depth rfl

include wp_ConsumeFieldTag wp_ConsumeBytes wp_SkipField wp_AppendTag wp_RangeDecode wp_PutDecode
  wp_DelRangeDecode wp_CmpDecode in
theorem TxnRequest.PbModelDecode.wp_proof : TxnRequest.PbModelDecode.spec (GF := GF) (hG := hG) :=
  fun l t b dq bs depth =>
    (decode_joint wp_ConsumeFieldTag wp_ConsumeBytes wp_SkipField wp_AppendTag wp_RangeDecode wp_PutDecode
      wp_DelRangeDecode wp_CmpDecode (uint.nat depth)).2 l t b dq bs depth rfl

include wp_ConsumeFieldTag wp_ConsumeBytes wp_SkipField wp_AppendTag wp_RangeDecode wp_PutDecode
  wp_DelRangeDecode wp_CmpDecode in
theorem RequestOp.PbModelDecodeField.wp_proof : RequestOp.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  fun l c b dq bs num typ depth hnum htyp hdepth =>
    reqOpField_step wp_ConsumeBytes wp_SkipField wp_AppendTag wp_RangeDecode wp_PutDecode wp_DelRangeDecode
      (uint.nat depth - 1)
      (decode_joint wp_ConsumeFieldTag wp_ConsumeBytes wp_SkipField wp_AppendTag wp_RangeDecode wp_PutDecode
        wp_DelRangeDecode wp_CmpDecode (uint.nat depth - 1)).2
      l c b dq bs num typ depth hnum htyp (by omega)

include wp_ConsumeFieldTag wp_ConsumeBytes wp_SkipField wp_AppendTag wp_RangeDecode wp_PutDecode
  wp_DelRangeDecode wp_CmpDecode in
theorem TxnRequest.PbModelDecodeField.wp_proof : TxnRequest.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  fun l t b dq bs num typ depth hnum htyp hdepth =>
    txnReqField_step wp_ConsumeBytes wp_SkipField wp_AppendTag wp_CmpDecode (uint.nat depth - 1)
      (decode_joint wp_ConsumeFieldTag wp_ConsumeBytes wp_SkipField wp_AppendTag wp_RangeDecode wp_PutDecode
        wp_DelRangeDecode wp_CmpDecode (uint.nat depth - 1)).1
      l t b dq bs num typ depth hnum htyp (by omega)

end joint

end proof

end EtcdGrove
end Perennial
