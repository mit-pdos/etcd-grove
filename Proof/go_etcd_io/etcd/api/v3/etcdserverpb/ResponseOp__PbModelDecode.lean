/-
The proofs of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/ResponseOp__PbModelDecode.lean`,
`ResponseOp__PbModelDecodeField.lean`, `TxnResponse__PbModelDecode.lean` and `TxnResponse__PbModelDecodeField.lean`,
together (a recursive group, `etc/recursive-groups.txt`): each `PbModelDecode` loops over its records with its
`PbModelDecodeField` at the same depth, which decodes a nested message at `depth - 1`, a transaction by
`TxnResponse.PbModelDecode`, an operation by `ResponseOp.PbModelDecode`. By induction on the depth (`decode_joint`):
both `PbModelDecodeField`s at depth `d + 1` over both `PbModelDecode`s at `d`, both `PbModelDecode`s at `d + 1` over
their `PbModelDecodeField`s at `d + 1`; at depth 0 the decoders fail at once (`respOpDecodeD 0 = none`), as Go's
recursion limit. Each loop as `RangeResponse`'s; `ResponseOp`'s member decoded in place when the message holds
the same member, else into a new wrapper and an empty message, set only once decoded (as the generated code).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseOp__PbModelDecode
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseOp__PbModelDecodeField
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse__PbModelDecode
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse__PbModelDecodeField
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse__PbModelDecode
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse__PbModelDecode
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse__PbModelDecode
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader__PbModelDecode
public import Net.Spec.models_lab.pbcodec.ConsumeVarint
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnResponseFresh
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

abbrev respOpDecT (d : Nat) : Prop :=
  ∀ (l : Loc) (c : RespOpC) (b : GoSlice) (dq : DFrac) (bs : List w8) (depth : w64), uint.nat depth = d →
  {{ respOpDecSt (GF := GF) l c ∗ b ↦*{dq} bs }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.ResponseOp.ty @!! go!"PbModelDecode"))
      (Val #b)) (Val #depth))
  {{ (ok : Bool), RET #ok; b ↦*{dq} bs ∗ ∃ c', respOpDecSt l c' ∗
      ⌜match respOpDecodeD d c bs with
        | none => ok = false
        | some c'' => ok = true ∧ c' = c''⌝ }}

abbrev txnRespDecT (d : Nat) : Prop :=
  ∀ (l : Loc) (t : TxnRespC) (b : GoSlice) (dq : DFrac) (bs : List w8) (depth : w64), uint.nat depth = d →
  {{ txnRespDecSt (GF := GF) l t ∗ b ↦*{dq} bs }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.TxnResponse.ty @!! go!"PbModelDecode"))
      (Val #b)) (Val #depth))
  {{ (ok : Bool), RET #ok; b ↦*{dq} bs ∗ ∃ t', txnRespDecSt l t' ∗
      ⌜match txnRespDecodeD d t bs with
        | none => ok = false
        | some t'' => ok = true ∧ t' = t''⌝ }}

abbrev respOpFieldT (d : Nat) : Prop :=
  ∀ (l : Loc) (c : RespOpC) (b : GoSlice) (dq : DFrac) (bs : List w8) (num typ depth : w64),
  uint.nat num < 2 ^ 29 → uint.nat typ < 8 → uint.nat depth = d + 1 →
  {{ respOpDecSt (GF := GF) l c ∗ b ↦*{dq} bs }}
    (App (App (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.ResponseOp.ty
      @!! go!"PbModelDecodeField")) (Val #b)) (Val #num)) (Val #typ)) (Val #depth))
  {{ (k : w64) (ok : Bool), RET (PairV #k #ok); b ↦*{dq} bs ∗
      match respOpStep d c (uint.nat num) (uint.nat typ) bs with
      | none => ⌜ok = false⌝ ∗ ∃ c', respOpDecSt l c'
      | some (c', r) => ⌜ok = true ∧ uint.nat k = bs.length - r.length⌝ ∗ respOpDecSt l c' }}

abbrev txnRespFieldT (d : Nat) : Prop :=
  ∀ (l : Loc) (t : TxnRespC) (b : GoSlice) (dq : DFrac) (bs : List w8) (num typ depth : w64),
  uint.nat num < 2 ^ 29 → uint.nat typ < 8 → uint.nat depth = d + 1 →
  {{ txnRespDecSt (GF := GF) l t ∗ b ↦*{dq} bs }}
    (App (App (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.TxnResponse.ty
      @!! go!"PbModelDecodeField")) (Val #b)) (Val #num)) (Val #typ)) (Val #depth))
  {{ (k : w64) (ok : Bool), RET (PairV #k #ok); b ↦*{dq} bs ∗
      match txnRespStep d t (uint.nat num) (uint.nat typ) bs with
      | none => ⌜ok = false⌝ ∗ ∃ t', txnRespDecSt l t'
      | some (t', r) => ⌜ok = true ∧ uint.nat k = bs.length - r.length⌝ ∗ txnRespDecSt l t' }}

theorem respOpDec_depth0 (depth : w64) (d : Nat) (h : uint.nat depth = d + 1) :
    (depth - W64 1 = W64 0) ↔ d = 0 := by
  constructor
  · intro e; have := congrArg uint.nat e; word
  · intro e; subst e; word

theorem respOpDec_depth1 (depth : w64) (d : Nat) (h : uint.nat depth = d + 1) : uint.nat (depth - W64 1) = d := by
  word

theorem respOpUDec_peek (iv : GoInterface) (o : Option RespOpU) :
    respOpUDec (GF := GF) iv o ⊢
      ⌜match o with
        | none => iv = interface.nil
        | some (.range _) => ∃ w : Loc, iv = interface.mkOk respOpTyR #w
        | some (.put _) => ∃ w : Loc, iv = interface.mkOk respOpTyP #w
        | some (.delRange _) => ∃ w : Loc, iv = interface.mkOk respOpTyD #w
        | some (.txn _) => ∃ w : Loc, iv = interface.mkOk respOpTyT #w⌝ ∗ respOpUDec iv o := by
  rcases o with _ | (r | r | r | t) <;> simp only [respOpUDec]
  · iintro %h; isplitr <;> ipureintro <;> exact h
  all_goals
    iintro ⟨%w, %q, %h, HW, HQ⟩
    isplitr
    · ipureintro; exact ⟨w, h.1⟩
    iexists w, q
    iframe
    ipureintro; exact h

set_option goose.wp.extras true

/-! ## `ResponseOp.PbModelDecodeField` at `d + 1`, over `TxnResponse.PbModelDecode` at `d` -/

set_option maxHeartbeats 400000000 in
theorem respOpField_step
    (wp_ConsumeBytes : models_lab.pbcodec.ConsumeBytes.spec (GF := GF) (hG := hG))
    (wp_SkipField : models_lab.pbcodec.SkipField.spec (GF := GF) (hG := hG))
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_RangeDecode : RangeResponse.PbModelDecode.spec (GF := GF) (hG := hG))
    (wp_PutDecode : PutResponse.PbModelDecode.spec (GF := GF) (hG := hG))
    (wp_DelRangeDecode : DeleteRangeResponse.PbModelDecode.spec (GF := GF) (hG := hG))
    (d : Nat) (IH : txnRespDecT (GF := GF) (hG := hG) d) : respOpFieldT (GF := GF) (hG := hG) d := by
  intro l c b dq bs num typ depth hnum htyp hdepth
  rcases c with ⟨o, u⟩
  wp_start as ⟨Hst, Hb⟩
  iunfold respOpDecSt at Hst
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
       rw [respOpStep_len d ⟨o, u⟩ 2 (by decide)]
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
         iunfold respOpDecSt
         iexists sv
         iframe
       | some p =>
         obtain ⟨body, r⟩ := p
         simp only [hrl]
         icases Hr with ⟨%Hok, Hbody, Hw⟩
         obtain ⟨rfl, hn⟩ := Hok
         ihave ⟨%hpk, HO⟩ := respOpUDec_peek _ _ $$ HO
         rcases o with _ | (r0 | r0 | r0 | t0)
         · try wp_auto
           rw [hpk]
           wp_auto
           irename : («$r0_ptr» ↦ (zero_val etcdserverpb.PutResponse) : IProp GF) => HZ
           ihave HQ := putRespDecSt_zero _ $$ HZ
           wp_apply (wp_PutDecode _ putRespEmpty s dq body (depth - W64 1)) $$ [$HQ $Hbody]
             as %ok2 ⟨Hbody, %c2, HQ, %Hok2⟩
           ihave Hb := Hw $$ Hbody
           simp only [respOpApplyK, RespOpN.rangeOr, RespOpN.putOr, RespOpN.delRangeOr, RespOpN.txnOr]
           rw [respOpDec_depth1 depth d hdepth] at Hok2
           cases hd : putRespDecodeD d putRespEmpty body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             simp only [Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨none, u⟩
             iunfold respOpDecSt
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
             ihave HO' := respOpUDec_put_intro _ _ _ $$ [HQ «$r0»]
             · iframe
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             iunfold respOpDecSt
             iexists _
             iframe Hl Hu Hucap
             try simp only
             iframe
         · obtain ⟨w, hiv⟩ := hpk
           try wp_auto
           rw [hiv]
           wp_auto
           irename : («$r0_ptr» ↦ (zero_val etcdserverpb.PutResponse) : IProp GF) => HZ
           ihave HQ := putRespDecSt_zero _ $$ HZ
           wp_apply (wp_PutDecode _ putRespEmpty s dq body (depth - W64 1)) $$ [$HQ $Hbody]
             as %ok2 ⟨Hbody, %c2, HQ, %Hok2⟩
           ihave Hb := Hw $$ Hbody
           simp only [respOpApplyK, RespOpN.rangeOr, RespOpN.putOr, RespOpN.delRangeOr, RespOpN.txnOr]
           rw [respOpDec_depth1 depth d hdepth] at Hok2
           cases hd : putRespDecodeD d putRespEmpty body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             simp only [Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.range r0), u⟩
             iunfold respOpDecSt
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
             ihave HO' := respOpUDec_put_intro _ _ _ $$ [HQ «$r0»]
             · iframe
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             iunfold respOpDecSt
             iexists _
             iframe Hl Hu Hucap
             try simp only
             iframe
         · obtain ⟨w, hiv⟩ := hpk
           try wp_auto
           rw [hiv]
           ihave ⟨%w', %q, %hiv', HW, HQ⟩ := respOpUDec_put_elim _ _ $$ HO
           obtain ⟨hiv', hw⟩ := hiv'
           have ew : w = w' := (mkOk_inj (sem := sem) hiv').2
           subst ew
           ihave ⟨%hq, HQ⟩ := putRespDecSt_nn _ _ $$ HQ
           wp_auto
           try simp only [decide_eq_false hw]
           try wp_auto
           try simp only [decide_eq_false hq]
           try wp_auto
           wp_apply (wp_PutDecode q r0 s dq body (depth - W64 1)) $$ [$HQ $Hbody]
             as %ok2 ⟨Hbody, %c2, HQ, %Hok2⟩
           ihave Hb := Hw $$ Hbody
           simp only [respOpApplyK, RespOpN.rangeOr, RespOpN.putOr, RespOpN.delRangeOr, RespOpN.txnOr]
           rw [respOpDec_depth1 depth d hdepth] at Hok2
           cases hd : putRespDecodeD d r0 body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             simp only [Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.put c2), u⟩
             iunfold respOpDecSt
             iexists sv
             iframe Hl Hu Hucap
             rw [hiv]
             iapply respOpUDec_put_field w q c2 hw
             iframe
           | some c3 =>
             rw [hd] at Hok2
             obtain ⟨rfl, rfl⟩ := Hok2
             simp only [Option.map_some]
             wp_auto
             try simp only
             ihave HO' := respOpUDec_put_field w q _ hw $$ [HW HQ]
             · iframe
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             iunfold respOpDecSt
             iexists _
             iframe Hl Hu Hucap
             try simp only
             iframe
         · obtain ⟨w, hiv⟩ := hpk
           try wp_auto
           rw [hiv]
           wp_auto
           irename : («$r0_ptr» ↦ (zero_val etcdserverpb.PutResponse) : IProp GF) => HZ
           ihave HQ := putRespDecSt_zero _ $$ HZ
           wp_apply (wp_PutDecode _ putRespEmpty s dq body (depth - W64 1)) $$ [$HQ $Hbody]
             as %ok2 ⟨Hbody, %c2, HQ, %Hok2⟩
           ihave Hb := Hw $$ Hbody
           simp only [respOpApplyK, RespOpN.rangeOr, RespOpN.putOr, RespOpN.delRangeOr, RespOpN.txnOr]
           rw [respOpDec_depth1 depth d hdepth] at Hok2
           cases hd : putRespDecodeD d putRespEmpty body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             simp only [Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.delRange r0), u⟩
             iunfold respOpDecSt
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
             ihave HO' := respOpUDec_put_intro _ _ _ $$ [HQ «$r0»]
             · iframe
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             iunfold respOpDecSt
             iexists _
             iframe Hl Hu Hucap
             try simp only
             iframe
         · obtain ⟨w, hiv⟩ := hpk
           try wp_auto
           rw [hiv]
           wp_auto
           irename : («$r0_ptr» ↦ (zero_val etcdserverpb.PutResponse) : IProp GF) => HZ
           ihave HQ := putRespDecSt_zero _ $$ HZ
           wp_apply (wp_PutDecode _ putRespEmpty s dq body (depth - W64 1)) $$ [$HQ $Hbody]
             as %ok2 ⟨Hbody, %c2, HQ, %Hok2⟩
           ihave Hb := Hw $$ Hbody
           simp only [respOpApplyK, RespOpN.rangeOr, RespOpN.putOr, RespOpN.delRangeOr, RespOpN.txnOr]
           rw [respOpDec_depth1 depth d hdepth] at Hok2
           cases hd : putRespDecodeD d putRespEmpty body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             simp only [Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.txn t0), u⟩
             iunfold respOpDecSt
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
             ihave HO' := respOpUDec_put_intro _ _ _ $$ [HQ «$r0»]
             · iframe
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             iunfold respOpDecSt
             iexists _
             iframe Hl Hu Hucap
             try simp only
             iframe
      )
    | (have hN' : N = 3 := by simp only [hw0, hw1, hw2, hw3, hw4] at hN; omega
       have hT' : T = 2 := by simp only [hw0, hw1, hw2, hw3, hw4] at hT; omega
       subst hN' hT'
       try simp only [hw3, hw2]
       rw [respOpStep_len d ⟨o, u⟩ 3 (by decide)]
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
         iunfold respOpDecSt
         iexists sv
         iframe
       | some p =>
         obtain ⟨body, r⟩ := p
         simp only [hrl]
         icases Hr with ⟨%Hok, Hbody, Hw⟩
         obtain ⟨rfl, hn⟩ := Hok
         ihave ⟨%hpk, HO⟩ := respOpUDec_peek _ _ $$ HO
         rcases o with _ | (r0 | r0 | r0 | t0)
         · try wp_auto
           rw [hpk]
           wp_auto
           irename : («$r0_ptr» ↦ (zero_val etcdserverpb.DeleteRangeResponse) : IProp GF) => HZ
           ihave HQ := delRangeRespDecSt_zero _ $$ HZ
           wp_apply (wp_DelRangeDecode _ delRangeRespEmpty s dq body (depth - W64 1)) $$ [$HQ $Hbody]
             as %ok2 ⟨Hbody, %c2, HQ, %Hok2⟩
           ihave Hb := Hw $$ Hbody
           simp only [respOpApplyK, RespOpN.rangeOr, RespOpN.putOr, RespOpN.delRangeOr, RespOpN.txnOr]
           rw [respOpDec_depth1 depth d hdepth] at Hok2
           cases hd : delRangeRespDecodeD d delRangeRespEmpty body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             simp only [Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨none, u⟩
             iunfold respOpDecSt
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
             ihave HO' := respOpUDec_delRange_intro _ _ _ $$ [HQ «$r0»]
             · iframe
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             iunfold respOpDecSt
             iexists _
             iframe Hl Hu Hucap
             try simp only
             iframe
         · obtain ⟨w, hiv⟩ := hpk
           try wp_auto
           rw [hiv]
           wp_auto
           irename : («$r0_ptr» ↦ (zero_val etcdserverpb.DeleteRangeResponse) : IProp GF) => HZ
           ihave HQ := delRangeRespDecSt_zero _ $$ HZ
           wp_apply (wp_DelRangeDecode _ delRangeRespEmpty s dq body (depth - W64 1)) $$ [$HQ $Hbody]
             as %ok2 ⟨Hbody, %c2, HQ, %Hok2⟩
           ihave Hb := Hw $$ Hbody
           simp only [respOpApplyK, RespOpN.rangeOr, RespOpN.putOr, RespOpN.delRangeOr, RespOpN.txnOr]
           rw [respOpDec_depth1 depth d hdepth] at Hok2
           cases hd : delRangeRespDecodeD d delRangeRespEmpty body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             simp only [Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.range r0), u⟩
             iunfold respOpDecSt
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
             ihave HO' := respOpUDec_delRange_intro _ _ _ $$ [HQ «$r0»]
             · iframe
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             iunfold respOpDecSt
             iexists _
             iframe Hl Hu Hucap
             try simp only
             iframe
         · obtain ⟨w, hiv⟩ := hpk
           try wp_auto
           rw [hiv]
           wp_auto
           irename : («$r0_ptr» ↦ (zero_val etcdserverpb.DeleteRangeResponse) : IProp GF) => HZ
           ihave HQ := delRangeRespDecSt_zero _ $$ HZ
           wp_apply (wp_DelRangeDecode _ delRangeRespEmpty s dq body (depth - W64 1)) $$ [$HQ $Hbody]
             as %ok2 ⟨Hbody, %c2, HQ, %Hok2⟩
           ihave Hb := Hw $$ Hbody
           simp only [respOpApplyK, RespOpN.rangeOr, RespOpN.putOr, RespOpN.delRangeOr, RespOpN.txnOr]
           rw [respOpDec_depth1 depth d hdepth] at Hok2
           cases hd : delRangeRespDecodeD d delRangeRespEmpty body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             simp only [Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.put r0), u⟩
             iunfold respOpDecSt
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
             ihave HO' := respOpUDec_delRange_intro _ _ _ $$ [HQ «$r0»]
             · iframe
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             iunfold respOpDecSt
             iexists _
             iframe Hl Hu Hucap
             try simp only
             iframe
         · obtain ⟨w, hiv⟩ := hpk
           try wp_auto
           rw [hiv]
           ihave ⟨%w', %q, %hiv', HW, HQ⟩ := respOpUDec_delRange_elim _ _ $$ HO
           obtain ⟨hiv', hw⟩ := hiv'
           have ew : w = w' := (mkOk_inj (sem := sem) hiv').2
           subst ew
           ihave ⟨%hq, HQ⟩ := delRangeRespDecSt_nn _ _ $$ HQ
           wp_auto
           try simp only [decide_eq_false hw]
           try wp_auto
           try simp only [decide_eq_false hq]
           try wp_auto
           wp_apply (wp_DelRangeDecode q r0 s dq body (depth - W64 1)) $$ [$HQ $Hbody]
             as %ok2 ⟨Hbody, %c2, HQ, %Hok2⟩
           ihave Hb := Hw $$ Hbody
           simp only [respOpApplyK, RespOpN.rangeOr, RespOpN.putOr, RespOpN.delRangeOr, RespOpN.txnOr]
           rw [respOpDec_depth1 depth d hdepth] at Hok2
           cases hd : delRangeRespDecodeD d r0 body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             simp only [Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.delRange c2), u⟩
             iunfold respOpDecSt
             iexists sv
             iframe Hl Hu Hucap
             rw [hiv]
             iapply respOpUDec_delRange_field w q c2 hw
             iframe
           | some c3 =>
             rw [hd] at Hok2
             obtain ⟨rfl, rfl⟩ := Hok2
             simp only [Option.map_some]
             wp_auto
             try simp only
             ihave HO' := respOpUDec_delRange_field w q _ hw $$ [HW HQ]
             · iframe
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             iunfold respOpDecSt
             iexists _
             iframe Hl Hu Hucap
             try simp only
             iframe
         · obtain ⟨w, hiv⟩ := hpk
           try wp_auto
           rw [hiv]
           wp_auto
           irename : («$r0_ptr» ↦ (zero_val etcdserverpb.DeleteRangeResponse) : IProp GF) => HZ
           ihave HQ := delRangeRespDecSt_zero _ $$ HZ
           wp_apply (wp_DelRangeDecode _ delRangeRespEmpty s dq body (depth - W64 1)) $$ [$HQ $Hbody]
             as %ok2 ⟨Hbody, %c2, HQ, %Hok2⟩
           ihave Hb := Hw $$ Hbody
           simp only [respOpApplyK, RespOpN.rangeOr, RespOpN.putOr, RespOpN.delRangeOr, RespOpN.txnOr]
           rw [respOpDec_depth1 depth d hdepth] at Hok2
           cases hd : delRangeRespDecodeD d delRangeRespEmpty body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             simp only [Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.txn t0), u⟩
             iunfold respOpDecSt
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
             ihave HO' := respOpUDec_delRange_intro _ _ _ $$ [HQ «$r0»]
             · iframe
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             iunfold respOpDecSt
             iexists _
             iframe Hl Hu Hucap
             try simp only
             iframe
      )
    | (have hN' : N = 4 := by simp only [hw0, hw1, hw2, hw3, hw4] at hN; omega
       have hT' : T = 2 := by simp only [hw0, hw1, hw2, hw3, hw4] at hT; omega
       subst hN' hT'
       try simp only [hw4, hw2]
       rw [respOpStep_len d ⟨o, u⟩ 4 (by decide)]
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
         iunfold respOpDecSt
         iexists sv
         iframe
       | some p =>
         obtain ⟨body, r⟩ := p
         simp only [hrl]
         icases Hr with ⟨%Hok, Hbody, Hw⟩
         obtain ⟨rfl, hn⟩ := Hok
         ihave ⟨%hpk, HO⟩ := respOpUDec_peek _ _ $$ HO
         rcases o with _ | (r0 | r0 | r0 | t0)
         · try wp_auto
           rw [hpk]
           wp_auto
           irename : («$r0_ptr» ↦ (zero_val etcdserverpb.TxnResponse) : IProp GF) => HZ
           ihave HQ := txnRespDecSt_zero _ $$ HZ
           wp_apply (IH _ txnRespEmpty s dq body (depth - W64 1) (respOpDec_depth1 depth d hdepth)) $$ [$HQ $Hbody]
             as %ok2 ⟨Hbody, %c2, HQ, %Hok2⟩
           ihave Hb := Hw $$ Hbody
           simp only [respOpApplyK, RespOpN.rangeOr, RespOpN.putOr, RespOpN.delRangeOr, RespOpN.txnOr]
           cases hd : txnRespDecodeD d txnRespEmpty body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             simp only [Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨none, u⟩
             iunfold respOpDecSt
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
             ihave HO' := respOpUDec_txn_intro _ _ _ $$ [HQ «$r0»]
             · iframe
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             iunfold respOpDecSt
             iexists _
             iframe Hl Hu Hucap
             try simp only
             iframe
         · obtain ⟨w, hiv⟩ := hpk
           try wp_auto
           rw [hiv]
           wp_auto
           irename : («$r0_ptr» ↦ (zero_val etcdserverpb.TxnResponse) : IProp GF) => HZ
           ihave HQ := txnRespDecSt_zero _ $$ HZ
           wp_apply (IH _ txnRespEmpty s dq body (depth - W64 1) (respOpDec_depth1 depth d hdepth)) $$ [$HQ $Hbody]
             as %ok2 ⟨Hbody, %c2, HQ, %Hok2⟩
           ihave Hb := Hw $$ Hbody
           simp only [respOpApplyK, RespOpN.rangeOr, RespOpN.putOr, RespOpN.delRangeOr, RespOpN.txnOr]
           cases hd : txnRespDecodeD d txnRespEmpty body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             simp only [Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.range r0), u⟩
             iunfold respOpDecSt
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
             ihave HO' := respOpUDec_txn_intro _ _ _ $$ [HQ «$r0»]
             · iframe
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             iunfold respOpDecSt
             iexists _
             iframe Hl Hu Hucap
             try simp only
             iframe
         · obtain ⟨w, hiv⟩ := hpk
           try wp_auto
           rw [hiv]
           wp_auto
           irename : («$r0_ptr» ↦ (zero_val etcdserverpb.TxnResponse) : IProp GF) => HZ
           ihave HQ := txnRespDecSt_zero _ $$ HZ
           wp_apply (IH _ txnRespEmpty s dq body (depth - W64 1) (respOpDec_depth1 depth d hdepth)) $$ [$HQ $Hbody]
             as %ok2 ⟨Hbody, %c2, HQ, %Hok2⟩
           ihave Hb := Hw $$ Hbody
           simp only [respOpApplyK, RespOpN.rangeOr, RespOpN.putOr, RespOpN.delRangeOr, RespOpN.txnOr]
           cases hd : txnRespDecodeD d txnRespEmpty body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             simp only [Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.put r0), u⟩
             iunfold respOpDecSt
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
             ihave HO' := respOpUDec_txn_intro _ _ _ $$ [HQ «$r0»]
             · iframe
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             iunfold respOpDecSt
             iexists _
             iframe Hl Hu Hucap
             try simp only
             iframe
         · obtain ⟨w, hiv⟩ := hpk
           try wp_auto
           rw [hiv]
           wp_auto
           irename : («$r0_ptr» ↦ (zero_val etcdserverpb.TxnResponse) : IProp GF) => HZ
           ihave HQ := txnRespDecSt_zero _ $$ HZ
           wp_apply (IH _ txnRespEmpty s dq body (depth - W64 1) (respOpDec_depth1 depth d hdepth)) $$ [$HQ $Hbody]
             as %ok2 ⟨Hbody, %c2, HQ, %Hok2⟩
           ihave Hb := Hw $$ Hbody
           simp only [respOpApplyK, RespOpN.rangeOr, RespOpN.putOr, RespOpN.delRangeOr, RespOpN.txnOr]
           cases hd : txnRespDecodeD d txnRespEmpty body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             simp only [Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.delRange r0), u⟩
             iunfold respOpDecSt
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
             ihave HO' := respOpUDec_txn_intro _ _ _ $$ [HQ «$r0»]
             · iframe
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             iunfold respOpDecSt
             iexists _
             iframe Hl Hu Hucap
             try simp only
             iframe
         · obtain ⟨w, hiv⟩ := hpk
           try wp_auto
           rw [hiv]
           ihave ⟨%w', %q, %hiv', HW, HQ⟩ := respOpUDec_txn_elim _ _ $$ HO
           obtain ⟨hiv', hw⟩ := hiv'
           have ew : w = w' := (mkOk_inj (sem := sem) hiv').2
           subst ew
           ihave ⟨%hq, HQ⟩ := txnRespDecSt_nn _ _ $$ HQ
           wp_auto
           try simp only [decide_eq_false hw]
           try wp_auto
           try simp only [decide_eq_false hq]
           try wp_auto
           wp_apply (IH q t0 s dq body (depth - W64 1) (respOpDec_depth1 depth d hdepth)) $$ [$HQ $Hbody]
             as %ok2 ⟨Hbody, %c2, HQ, %Hok2⟩
           ihave Hb := Hw $$ Hbody
           simp only [respOpApplyK, RespOpN.rangeOr, RespOpN.putOr, RespOpN.delRangeOr, RespOpN.txnOr]
           cases hd : txnRespDecodeD d t0 body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             simp only [Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.txn c2), u⟩
             iunfold respOpDecSt
             iexists sv
             iframe Hl Hu Hucap
             rw [hiv]
             iapply respOpUDec_txn_field w q c2 hw
             iframe
           | some c3 =>
             rw [hd] at Hok2
             obtain ⟨rfl, rfl⟩ := Hok2
             simp only [Option.map_some]
             wp_auto
             try simp only
             ihave HO' := respOpUDec_txn_field w q _ hw $$ [HW HQ]
             · iframe
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             iunfold respOpDecSt
             iexists _
             iframe Hl Hu Hucap
             try simp only
             iframe
      )
    | (have hN' : N = 1 := by simp only [hw0, hw1, hw2, hw3, hw4] at hN; omega
       have hT' : T = 2 := by simp only [hw0, hw1, hw2, hw3, hw4] at hT; omega
       subst hN' hT'
       try simp only [hw1, hw2]
       rw [respOpStep_len d ⟨o, u⟩ 1 (by decide)]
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
         iunfold respOpDecSt
         iexists sv
         iframe
       | some p =>
         obtain ⟨body, r⟩ := p
         simp only [hrl]
         icases Hr with ⟨%Hok, Hbody, Hw⟩
         obtain ⟨rfl, hn⟩ := Hok
         ihave ⟨%hpk, HO⟩ := respOpUDec_peek _ _ $$ HO
         rcases o with _ | (r0 | r0 | r0 | t0)
         · try wp_auto
           rw [hpk]
           wp_auto
           irename : («$r0_ptr» ↦ (zero_val etcdserverpb.RangeResponse) : IProp GF) => HZ
           ihave HQ := rangeRespDecSt_zero _ $$ HZ
           wp_apply (wp_RangeDecode _ rangeRespEmpty s dq body (depth - W64 1)) $$ [$HQ $Hbody]
             as %ok2 ⟨Hbody, %c2, HQ, %Hok2⟩
           ihave Hb := Hw $$ Hbody
           simp only [respOpApplyK, RespOpN.rangeOr, RespOpN.putOr, RespOpN.delRangeOr, RespOpN.txnOr]
           rw [respOpDec_depth1 depth d hdepth] at Hok2
           cases hd : rangeRespDecodeD d rangeRespEmpty body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             simp only [Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨none, u⟩
             iunfold respOpDecSt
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
             ihave HO' := respOpUDec_range_intro _ _ _ $$ [HQ «$r0»]
             · iframe
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             iunfold respOpDecSt
             iexists _
             iframe Hl Hu Hucap
             try simp only
             iframe
         · obtain ⟨w, hiv⟩ := hpk
           try wp_auto
           rw [hiv]
           ihave ⟨%w', %q, %hiv', HW, HQ⟩ := respOpUDec_range_elim _ _ $$ HO
           obtain ⟨hiv', hw⟩ := hiv'
           have ew : w = w' := (mkOk_inj (sem := sem) hiv').2
           subst ew
           ihave ⟨%hq, HQ⟩ := rangeRespDecSt_nn _ _ $$ HQ
           wp_auto
           try simp only [decide_eq_false hw]
           try wp_auto
           try simp only [decide_eq_false hq]
           try wp_auto
           wp_apply (wp_RangeDecode q r0 s dq body (depth - W64 1)) $$ [$HQ $Hbody]
             as %ok2 ⟨Hbody, %c2, HQ, %Hok2⟩
           ihave Hb := Hw $$ Hbody
           simp only [respOpApplyK, RespOpN.rangeOr, RespOpN.putOr, RespOpN.delRangeOr, RespOpN.txnOr]
           rw [respOpDec_depth1 depth d hdepth] at Hok2
           cases hd : rangeRespDecodeD d r0 body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             simp only [Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.range c2), u⟩
             iunfold respOpDecSt
             iexists sv
             iframe Hl Hu Hucap
             rw [hiv]
             iapply respOpUDec_range_field w q c2 hw
             iframe
           | some c3 =>
             rw [hd] at Hok2
             obtain ⟨rfl, rfl⟩ := Hok2
             simp only [Option.map_some]
             wp_auto
             try simp only
             ihave HO' := respOpUDec_range_field w q _ hw $$ [HW HQ]
             · iframe
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             iunfold respOpDecSt
             iexists _
             iframe Hl Hu Hucap
             try simp only
             iframe
         · obtain ⟨w, hiv⟩ := hpk
           try wp_auto
           rw [hiv]
           wp_auto
           irename : («$r0_ptr» ↦ (zero_val etcdserverpb.RangeResponse) : IProp GF) => HZ
           ihave HQ := rangeRespDecSt_zero _ $$ HZ
           wp_apply (wp_RangeDecode _ rangeRespEmpty s dq body (depth - W64 1)) $$ [$HQ $Hbody]
             as %ok2 ⟨Hbody, %c2, HQ, %Hok2⟩
           ihave Hb := Hw $$ Hbody
           simp only [respOpApplyK, RespOpN.rangeOr, RespOpN.putOr, RespOpN.delRangeOr, RespOpN.txnOr]
           rw [respOpDec_depth1 depth d hdepth] at Hok2
           cases hd : rangeRespDecodeD d rangeRespEmpty body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             simp only [Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.put r0), u⟩
             iunfold respOpDecSt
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
             ihave HO' := respOpUDec_range_intro _ _ _ $$ [HQ «$r0»]
             · iframe
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             iunfold respOpDecSt
             iexists _
             iframe Hl Hu Hucap
             try simp only
             iframe
         · obtain ⟨w, hiv⟩ := hpk
           try wp_auto
           rw [hiv]
           wp_auto
           irename : («$r0_ptr» ↦ (zero_val etcdserverpb.RangeResponse) : IProp GF) => HZ
           ihave HQ := rangeRespDecSt_zero _ $$ HZ
           wp_apply (wp_RangeDecode _ rangeRespEmpty s dq body (depth - W64 1)) $$ [$HQ $Hbody]
             as %ok2 ⟨Hbody, %c2, HQ, %Hok2⟩
           ihave Hb := Hw $$ Hbody
           simp only [respOpApplyK, RespOpN.rangeOr, RespOpN.putOr, RespOpN.delRangeOr, RespOpN.txnOr]
           rw [respOpDec_depth1 depth d hdepth] at Hok2
           cases hd : rangeRespDecodeD d rangeRespEmpty body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             simp only [Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.delRange r0), u⟩
             iunfold respOpDecSt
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
             ihave HO' := respOpUDec_range_intro _ _ _ $$ [HQ «$r0»]
             · iframe
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             iunfold respOpDecSt
             iexists _
             iframe Hl Hu Hucap
             try simp only
             iframe
         · obtain ⟨w, hiv⟩ := hpk
           try wp_auto
           rw [hiv]
           wp_auto
           irename : («$r0_ptr» ↦ (zero_val etcdserverpb.RangeResponse) : IProp GF) => HZ
           ihave HQ := rangeRespDecSt_zero _ $$ HZ
           wp_apply (wp_RangeDecode _ rangeRespEmpty s dq body (depth - W64 1)) $$ [$HQ $Hbody]
             as %ok2 ⟨Hbody, %c2, HQ, %Hok2⟩
           ihave Hb := Hw $$ Hbody
           simp only [respOpApplyK, RespOpN.rangeOr, RespOpN.putOr, RespOpN.delRangeOr, RespOpN.txnOr]
           rw [respOpDec_depth1 depth d hdepth] at Hok2
           cases hd : rangeRespDecodeD d rangeRespEmpty body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             simp only [Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.txn t0), u⟩
             iunfold respOpDecSt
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
             ihave HO' := respOpUDec_range_intro _ _ _ $$ [HQ «$r0»]
             · iframe
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             iunfold respOpDecSt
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
       have hU := respOpStep_unknown d ⟨o, u⟩ N T bs hnk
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
         iunfold respOpDecSt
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
         iunfold respOpDecSt
         subst N T
         try simp only [hw0, hw1, hw2, hw3, hw4]
         iexists _
         iframe Hl HO
         rw [hks]
         try simp only
         iframe)

theorem respOpDec_decide_true {P : Prop} [Decidable P] (h : (#(decide P) : val) = #true) : P := by
  have := GoGlobalContext.intoVal_inj_bool h; simpa using this

theorem respOpDec_decide_false {P : Prop} [Decidable P] (h : ¬ (#(decide P) : val) = #true) : ¬ P :=
  fun hp => h (by simp [hp])

/-! ## `TxnResponse.PbModelDecodeField` at `d + 1`, over `ResponseOp.PbModelDecode` at `d` -/

set_option maxHeartbeats 400000000 in
theorem txnRespField_step
    (wp_ConsumeBytes : models_lab.pbcodec.ConsumeBytes.spec (GF := GF) (hG := hG))
    (wp_SkipField : models_lab.pbcodec.SkipField.spec (GF := GF) (hG := hG))
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_ConsumeVarint : models_lab.pbcodec.ConsumeVarint.spec (GF := GF) (hG := hG))
    (wp_HdrDecode : ResponseHeader.PbModelDecode.spec (GF := GF) (hG := hG))
    (d : Nat) (IH : respOpDecT (GF := GF) (hG := hG) d) : txnRespFieldT (GF := GF) (hG := hG) d := by
  intro l t b dq bs num typ depth hnum htyp hdepth
  rcases t with ⟨th, ts, trs, tu⟩
  wp_start as ⟨Hst, Hb⟩
  iunfold txnRespDecSt at Hst
  icases Hst with ⟨%sv, Hl, Hh, %Hs, Hrs, Hu, Hucap⟩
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
    | -- `Header`: the bytes decoded into the sub-message (allocated empty if nil)
      (have hN' : N = 1 := by simp only [hw0, hw1, hw2, hw3] at hN; omega
       have hT' : T = 2 := by simp only [hw0, hw1, hw2, hw3] at hT; omega
       subst hN' hT'
       try simp only [hw1, hw2]
       rw [txnRespStep_len d (.mk th ts trs tu) 1 (Or.inl rfl)]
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
         iexists (.mk th ts trs tu)
         iunfold txnRespDecSt
         iexists sv
         iframe
         try (ipureintro; exact Hs)
       | some p =>
         obtain ⟨body, r⟩ := p
         simp only [hrl]
         icases Hr with ⟨%Hok, Hbody, Hw⟩
         obtain ⟨rfl, hn⟩ := Hok
         simp only [txnRespApplyK, TxnRespC.header_mk]
         cases th with
         | none =>
           simp only [optHdrDec]
           icases Hh with %Hpn
           wp_auto
           rw [Hpn]
           wp_auto
           ihave Hcs : hdrDecSt (GF := GF) «$r0_ptr» hdrEmpty $$ [«$r0»]
           · unfold hdrDecSt
             iexists _
             iframe «$r0»
             simp only [hdrEmpty]
             isplitr
             · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
             isplitr
             · iapply ownSlice_nil
             · iapply ownSliceCap_nil
           try wp_auto
           wp_apply (wp_HdrDecode «$r0_ptr» hdrEmpty s dq body (depth - W64 1)) $$ [$Hcs $Hbody]
             as %ok2 ⟨Hbody, %c2, Hcs, %Hok2⟩
           ihave Hb := Hw $$ Hbody
           by_cases hz : d = 0
           · rw [ite_eq_left_of_eq_true _ _ (eq_true ((respOpDec_depth0 depth d hdepth).2 hz))] at Hok2
             subst Hok2
             simp only [atDepth, hz, ite_true, Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists (.mk (some c2) ts trs tu)
             iunfold txnRespDecSt
             iexists _
             iframe Hl
             simp only [optHdrDec]
             iframe
             try (ipureintro; first | exact Hs | simp_all)
           rw [ite_eq_right_of_eq_false _ _ (eq_false (fun e => hz ((respOpDec_depth0 depth d hdepth).1 e)))] at Hok2
           simp only [atDepth, hz, ite_false, Option.getD_none]
           cases hd : hdrDecodeInto hdrEmpty body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             simp only [Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists (.mk (some c2) ts trs tu)
             iunfold txnRespDecSt
             iexists _
             iframe Hl
             simp only [optHdrDec]
             iframe
             try (ipureintro; first | exact Hs | simp_all)
           | some c3 =>
             rw [hd] at Hok2
             obtain ⟨rfl, rfl⟩ := Hok2
             simp only [Option.map_some]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             simp only [TxnRespC.setHeader, TxnRespC.succeeded_mk, TxnRespC.responses_mk, TxnRespC.uf_mk]
             iunfold txnRespDecSt
             iexists _
             iframe Hl
             simp only [optHdrDec]
             iframe
             try (ipureintro; first | exact Hs | simp_all)
         | some c0 =>
           simp only [optHdrDec]
           ihave ⟨%Hpn, Hh⟩ := hdrDecSt_nn' _ _ $$ Hh
           wp_auto
           simp only [decide_eq_false Hpn]
           wp_auto
           wp_apply (wp_HdrDecode _ c0 s dq body (depth - W64 1)) $$ [$Hh $Hbody]
             as %ok2 ⟨Hbody, %c2, Hh, %Hok2⟩
           ihave Hb := Hw $$ Hbody
           by_cases hz : d = 0
           · rw [ite_eq_left_of_eq_true _ _ (eq_true ((respOpDec_depth0 depth d hdepth).2 hz))] at Hok2
             subst Hok2
             simp only [atDepth, hz, ite_true, Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists (.mk (some c2) ts trs tu)
             iunfold txnRespDecSt
             iexists sv
             iframe Hl
             simp only [optHdrDec]
             iframe
             try (ipureintro; first | exact Hs | simp_all)
           rw [ite_eq_right_of_eq_false _ _ (eq_false (fun e => hz ((respOpDec_depth0 depth d hdepth).1 e)))] at Hok2
           simp only [atDepth, hz, ite_false, Option.getD_some]
           cases hd : hdrDecodeInto c0 body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             simp only [Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists (.mk (some c2) ts trs tu)
             iunfold txnRespDecSt
             iexists sv
             iframe Hl
             simp only [optHdrDec]
             iframe
             try (ipureintro; first | exact Hs | simp_all)
           | some c3 =>
             rw [hd] at Hok2
             obtain ⟨rfl, rfl⟩ := Hok2
             simp only [Option.map_some]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             simp only [TxnRespC.setHeader, TxnRespC.succeeded_mk, TxnRespC.responses_mk, TxnRespC.uf_mk]
             iunfold txnRespDecSt
             iexists sv
             iframe Hl
             simp only [optHdrDec]
             iframe
             try (ipureintro; first | exact Hs | simp_all))
    | -- `Succeeded`: the varint
      (have hN' : N = 2 := by simp only [hw0, hw1, hw2, hw3] at hN; omega
       have hT' : T = 0 := by simp only [hw0, hw1, hw2, hw3] at hT; omega
       subst hN' hT'
       try simp only [hw2, hw0]
       rw [txnRespStep_var d (.mk th ts trs tu) bs]
       wp_apply wp_ConsumeVarint $$ [$Hb] as %x %n %ok ⟨Hb, %Hr⟩
       cases hrv : EtcdGrove.Wire.readVarint bs with
       | none =>
         rw [hrv] at Hr; subst Hr
         wp_auto
         iapply HΦ
         simp only [Option.bind_none]
         iframe Hb
         isplitr
         · ipureintro; first | rfl | trivial
         iexists (.mk th ts trs tu)
         iunfold txnRespDecSt
         iexists sv
         iframe
         try (ipureintro; exact Hs)
       | some p =>
         obtain ⟨xv, r⟩ := p
         rw [hrv] at Hr
         obtain ⟨rfl, hx, hn⟩ := Hr
         have hxz : (x = W64 0) ↔ (xv = 0) := by
           rw [← hx]; constructor
           · intro h; subst h; rfl
           · intro h; word
         try wp_auto
         iapply HΦ
         simp only [Option.bind_some, txnRespApplyK, Option.map_some, TxnRespC.setSucceeded, TxnRespC.header_mk,
           TxnRespC.responses_mk, TxnRespC.uf_mk]
         iframe Hb
         isplitr
         · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
         iunfold txnRespDecSt
         iexists _
         iframe Hl
         iframe
         try (ipureintro
              first
                | (simp only [hxz]; done)
                | simp_all
                | (by_cases hx0 : xv = 0 <;> simp_all)))
    | -- `Responses`: a new element, decoded from the bytes alone, appended
      (have hN' : N = 3 := by simp only [hw0, hw1, hw2, hw3] at hN; omega
       have hT' : T = 2 := by simp only [hw0, hw1, hw2, hw3] at hT; omega
       subst hN' hT'
       try simp only [hw3, hw2]
       rw [txnRespStep_len d (.mk th ts trs tu) 3 (Or.inr rfl)]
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
         iexists (.mk th ts trs tu)
         iunfold txnRespDecSt
         iexists sv
         iframe
         try (ipureintro; exact Hs)
       | some p =>
         obtain ⟨body, r⟩ := p
         simp only [hrl]
         icases Hr with ⟨%Hok, Hbody, Hw⟩
         obtain ⟨rfl, hn⟩ := Hok
         wp_auto
         irename : («$r0_ptr» ↦ (zero_val etcdserverpb.ResponseOp) : IProp GF) => HZ
         ihave HE := respOpDecSt_zero _ $$ HZ
         wp_apply (IH _ respOpEmpty s dq body (depth - W64 1) (respOpDec_depth1 depth d hdepth)) $$ [$HE $Hbody] as %ok2 ⟨Hbody, %c2, HE, %Hok2⟩
         ihave Hb := Hw $$ Hbody
         simp only [txnRespApplyK]
         cases hd : respOpDecodeD d respOpEmpty body with
         | none =>
           rw [hd] at Hok2; subst Hok2
           simp only [Option.map_none]
           wp_auto
           iapply HΦ
           iframe Hb
           isplitr
           · ipureintro; first | rfl | trivial
           iexists (.mk th ts trs tu)
           iunfold txnRespDecSt
           iexists sv
           iframe
           try (ipureintro; exact Hs)
         | some c3 =>
           rw [hd] at Hok2
           obtain ⟨rfl, rfl⟩ := Hok2
           simp only [Option.map_some]
           wp_auto
           icases Hrs with ⟨%ps, Hps, Hpscap, Hbig⟩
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
           simp only [TxnRespC.addResponse, TxnRespC.header_mk, TxnRespC.succeeded_mk, TxnRespC.responses_mk,
             TxnRespC.uf_mk]
           iunfold txnRespDecSt
           iexists _
           iframe Hl Hu Hucap Hh
           isplitr
           · ipureintro; first | exact Hs | simp_all
           iexists (ps ++ [«$r0_ptr»])
           iframe Hps Hpscap
           iapply respOpsDecSt_of
           ihave Hbig := respOpsDecSt_to _ _ $$ Hbig
           iapply BigSepL2.bigSepL2_snoc.2
           iframe
)
    | -- any other record: skipped, kept in the unknown fields
      (have hnk : ¬ (((N = 1 ∨ N = 3) ∧ T = 2) ∨ (N = 2 ∧ T = 0)) := by
         intro hh
         rcases hh with ⟨h1 | h1, h2⟩ | ⟨h1, h2⟩ <;> word
       wp_apply wp_SkipField $$ [$Hb] as %k %ok ⟨Hb, %Hr⟩
       have hU := txnRespStep_unknown d (.mk th ts trs tu) N T bs hnk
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
         iexists (.mk th ts trs tu)
         iunfold txnRespDecSt
         iexists sv
         iframe
         try (ipureintro; exact Hs)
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
         simp only [TxnRespC.setUf, TxnRespC.header_mk, TxnRespC.succeeded_mk, TxnRespC.responses_mk,
           TxnRespC.uf_mk]
         iunfold txnRespDecSt
         subst N T
         try simp only [hw0, hw1, hw2, hw3]
         iexists _
         iframe Hl Hh Hrs
         rw [hks]
         try simp only
         iframe
         try (ipureintro; exact Hs))

/-! ## `ResponseOp.PbModelDecode` at depth 0, and at `d + 1` over its `PbModelDecodeField` -/

theorem respOpDecode_zero : respOpDecT (GF := GF) (hG := hG) 0 := by
  intro l c b dq bs depth hdepth
  wp_start as ⟨Hst, Hb⟩
  wp_auto
  wp_if_destruct
  all_goals first
    | (iapply HΦ
       iframe Hb
       iexists c
       iframe
       ipureintro; simp [respOpDecodeD])
    | (exfalso; word)

set_option maxHeartbeats 400000000 in
theorem respOpDecode_step
    (wp_ConsumeFieldTag : models_lab.pbcodec.ConsumeFieldTag.spec (GF := GF) (hG := hG))
    (d : Nat) (wp_F : respOpFieldT (GF := GF) (hG := hG) d) : respOpDecT (GF := GF) (hG := hG) (d + 1) := by
  intro l c b dq bs depth hdepth
  wp_start as ⟨Hst, Hb⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  wp_auto
  wp_if_destruct
  · exfalso; word
  · have Hdepth := Hif
    ihave HI : (∃ (c' : RespOpC) (iw : w64), "Hst" ∷ respOpDecSt l c' ∗ "i" ∷ i_ptr ↦ iw ∗
        "%Hinv" ∷ ⌜uint.nat iw ≤ bs.length ∧
          respOpDecodeD (d + 1) c bs = respOpDecodeD (d + 1) c' (bs.drop (uint.nat iw))⌝ : IProp GF) $$ [Hst i]
    · iexists c, (W64 0)
      iframe
      ipureintro
      exact ⟨by word, by simp⟩
    wp_for HI
    obtain ⟨Hiw, Heq⟩ := Hinv
    wp_if_destruct
    · -- an iteration
      try replace Hif := respOpDec_decide_true Hif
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
      have hstep := respOpDecodeD_step d c' _ hne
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
          cases hrs : respOpStep d c' n2 w2 r1 with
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
            obtain ⟨hr2, hr2l⟩ := respOpStep_drop hrs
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
      try replace Hif := respOpDec_decide_false Hif
      have hend : bs.drop (uint.nat iw) = [] := by
        apply List.drop_eq_nil_of_le; word
      iapply HΦ
      iframe
      ipureintro
      rw [Heq, hend, respOpDecodeD_nil]
      exact ⟨rfl, rfl⟩

/-! ## `TxnResponse.PbModelDecode` at depth 0, and at `d + 1` over its `PbModelDecodeField` -/

theorem txnRespDecode_zero : txnRespDecT (GF := GF) (hG := hG) 0 := by
  intro l t b dq bs depth hdepth
  wp_start as ⟨Hst, Hb⟩
  wp_auto
  wp_if_destruct
  all_goals first
    | (iapply HΦ
       iframe Hb
       iexists t
       iframe
       ipureintro; simp [txnRespDecodeD])
    | (exfalso; word)

set_option maxHeartbeats 400000000 in
theorem txnRespDecode_step
    (wp_ConsumeFieldTag : models_lab.pbcodec.ConsumeFieldTag.spec (GF := GF) (hG := hG))
    (d : Nat) (wp_F : txnRespFieldT (GF := GF) (hG := hG) d) : txnRespDecT (GF := GF) (hG := hG) (d + 1) := by
  intro l t b dq bs depth hdepth
  wp_start as ⟨Hst, Hb⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  wp_auto
  wp_if_destruct
  · exfalso; word
  · have Hdepth := Hif
    ihave HI : (∃ (c' : TxnRespC) (iw : w64), "Hst" ∷ txnRespDecSt l c' ∗ "i" ∷ i_ptr ↦ iw ∗
        "%Hinv" ∷ ⌜uint.nat iw ≤ bs.length ∧
          txnRespDecodeD (d + 1) t bs = txnRespDecodeD (d + 1) c' (bs.drop (uint.nat iw))⌝ : IProp GF) $$ [Hst i]
    · iexists t, (W64 0)
      iframe
      ipureintro
      exact ⟨by word, by simp⟩
    wp_for HI
    obtain ⟨Hiw, Heq⟩ := Hinv
    wp_if_destruct
    · -- an iteration
      try replace Hif := respOpDec_decide_true Hif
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
      have hstep := txnRespDecodeD_step d c' _ hne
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
          cases hrs : txnRespStep d c' n2 w2 r1 with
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
            obtain ⟨hr2, hr2l⟩ := txnRespStep_drop hrs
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
      try replace Hif := respOpDec_decide_false Hif
      have hend : bs.drop (uint.nat iw) = [] := by
        apply List.drop_eq_nil_of_le; word
      iapply HΦ
      iframe
      ipureintro
      rw [Heq, hend, txnRespDecodeD_nil]
      exact ⟨rfl, rfl⟩

/-! ## The group, by induction on the depth -/

section joint
variable
    (wp_ConsumeFieldTag : models_lab.pbcodec.ConsumeFieldTag.spec (GF := GF) (hG := hG))
    (wp_ConsumeBytes : models_lab.pbcodec.ConsumeBytes.spec (GF := GF) (hG := hG))
    (wp_SkipField : models_lab.pbcodec.SkipField.spec (GF := GF) (hG := hG))
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_RangeDecode : RangeResponse.PbModelDecode.spec (GF := GF) (hG := hG))
    (wp_PutDecode : PutResponse.PbModelDecode.spec (GF := GF) (hG := hG))
    (wp_DelRangeDecode : DeleteRangeResponse.PbModelDecode.spec (GF := GF) (hG := hG))
    (wp_ConsumeVarint : models_lab.pbcodec.ConsumeVarint.spec (GF := GF) (hG := hG))
    (wp_HdrDecode : ResponseHeader.PbModelDecode.spec (GF := GF) (hG := hG))

include wp_ConsumeFieldTag wp_ConsumeBytes wp_SkipField wp_AppendTag wp_RangeDecode wp_PutDecode
  wp_DelRangeDecode wp_ConsumeVarint wp_HdrDecode in
/-- **Both `PbModelDecode`s at every depth** (by induction on the depth). -/
private theorem decode_joint : ∀ d : Nat,
    respOpDecT (GF := GF) (hG := hG) d ∧ txnRespDecT (GF := GF) (hG := hG) d
  | 0 => ⟨respOpDecode_zero, txnRespDecode_zero⟩
  | d + 1 =>
    ⟨respOpDecode_step wp_ConsumeFieldTag d
        (respOpField_step wp_ConsumeBytes wp_SkipField wp_AppendTag wp_RangeDecode wp_PutDecode wp_DelRangeDecode d
          (decode_joint d).2),
     txnRespDecode_step wp_ConsumeFieldTag d
        (txnRespField_step wp_ConsumeBytes wp_SkipField wp_AppendTag wp_ConsumeVarint wp_HdrDecode d (decode_joint d).1)⟩

include wp_ConsumeFieldTag wp_ConsumeBytes wp_SkipField wp_AppendTag wp_RangeDecode wp_PutDecode
  wp_DelRangeDecode wp_ConsumeVarint wp_HdrDecode in
theorem ResponseOp.PbModelDecode.wp_proof : ResponseOp.PbModelDecode.spec (GF := GF) (hG := hG) :=
  fun l c b dq bs depth =>
    (decode_joint wp_ConsumeFieldTag wp_ConsumeBytes wp_SkipField wp_AppendTag wp_RangeDecode wp_PutDecode
      wp_DelRangeDecode wp_ConsumeVarint wp_HdrDecode (uint.nat depth)).1 l c b dq bs depth rfl

include wp_ConsumeFieldTag wp_ConsumeBytes wp_SkipField wp_AppendTag wp_RangeDecode wp_PutDecode
  wp_DelRangeDecode wp_ConsumeVarint wp_HdrDecode in
theorem TxnResponse.PbModelDecode.wp_proof : TxnResponse.PbModelDecode.spec (GF := GF) (hG := hG) :=
  fun l t b dq bs depth =>
    (decode_joint wp_ConsumeFieldTag wp_ConsumeBytes wp_SkipField wp_AppendTag wp_RangeDecode wp_PutDecode
      wp_DelRangeDecode wp_ConsumeVarint wp_HdrDecode (uint.nat depth)).2 l t b dq bs depth rfl

include wp_ConsumeFieldTag wp_ConsumeBytes wp_SkipField wp_AppendTag wp_RangeDecode wp_PutDecode
  wp_DelRangeDecode wp_ConsumeVarint wp_HdrDecode in
theorem ResponseOp.PbModelDecodeField.wp_proof : ResponseOp.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  fun l c b dq bs num typ depth hnum htyp hdepth =>
    respOpField_step wp_ConsumeBytes wp_SkipField wp_AppendTag wp_RangeDecode wp_PutDecode wp_DelRangeDecode
      (uint.nat depth - 1)
      (decode_joint wp_ConsumeFieldTag wp_ConsumeBytes wp_SkipField wp_AppendTag wp_RangeDecode wp_PutDecode
        wp_DelRangeDecode wp_ConsumeVarint wp_HdrDecode (uint.nat depth - 1)).2
      l c b dq bs num typ depth hnum htyp (by omega)

include wp_ConsumeFieldTag wp_ConsumeBytes wp_SkipField wp_AppendTag wp_RangeDecode wp_PutDecode
  wp_DelRangeDecode wp_ConsumeVarint wp_HdrDecode in
theorem TxnResponse.PbModelDecodeField.wp_proof : TxnResponse.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  fun l t b dq bs num typ depth hnum htyp hdepth =>
    txnRespField_step wp_ConsumeBytes wp_SkipField wp_AppendTag wp_ConsumeVarint wp_HdrDecode (uint.nat depth - 1)
      (decode_joint wp_ConsumeFieldTag wp_ConsumeBytes wp_SkipField wp_AppendTag wp_RangeDecode wp_PutDecode
        wp_DelRangeDecode wp_ConsumeVarint wp_HdrDecode (uint.nat depth - 1)).1
      l t b dq bs num typ depth hnum htyp (by omega)

end joint

end proof

end EtcdGrove
end Perennial
