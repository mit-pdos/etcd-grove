/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/WatchRequest__PbModelDecodeField.lean` (#37 S4.3 batch G):
`RequestOp`'s (`RequestOp__PbModelDecode.lean`, batch E) without the recursion: a member's record decoded at
`depth - 1` by the member's `PbModelDecode`, in place when the message holds the same member, else into a new
wrapper and an empty message, set only once decoded (as the generated code); the create member's decode within
its filters' bound (`watchReqDec_flen`); any other record skipped and kept.
-/
module

public import Proof.AbstractBullets
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.WatchRequest__PbModelDecodeField
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.WatchCreateRequest__PbModelDecode
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.WatchCancelRequest__PbModelDecode
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.WatchProgressRequest__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbWatchRequest
public import Net.Spec.models_lab.pbcodec.ConsumeBytes
public import Net.Spec.models_lab.pbcodec.SkipField
public import Net.Spec.models_lab.pbcodec.AppendTag
public import Net.Proof.models_lab.pbcodec.WireDefs
public import Proof.go_etcd_io.raft.v3.PbEncLoop

@[expose] public section

-- Build speed: `·` blocks of 20 lines or more proved as auxiliary theorems (`Proof/AbstractBullets.lean`),
-- -7% of this module's CPU (2026-12-23; notes/STATUS.md, "Build performance (2026-12-23)").
set_option abstractBullets 20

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

/-! ## The triple at one depth -/

abbrev watchReqFieldT (d : Nat) : Prop :=
  ∀ (l : Loc) (c : WatchReqC) (b : GoSlice) (dq : DFrac) (bs : List w8) (num typ depth : w64),
  uint.nat num < 2 ^ 29 → uint.nat typ < 8 → uint.nat depth = d + 1 → watchReqFLen c + bs.length < 2 ^ 63 →
  {{ watchReqDecSt (GF := GF) l c ∗ b ↦*{dq} bs }}
    (App (App (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.WatchRequest.ty
      @!! go!"PbModelDecodeField")) (Val #b)) (Val #num)) (Val #typ)) (Val #depth))
  {{ (k : w64) (ok : Bool), RET (PairV #k #ok); b ↦*{dq} bs ∗
      match watchReqStep d c (uint.nat num) (uint.nat typ) bs with
      | none => ⌜ok = false⌝ ∗ ∃ c', watchReqDecSt l c'
      | some (c', r) => ⌜ok = true ∧ uint.nat k = bs.length - r.length⌝ ∗ watchReqDecSt l c' }}

theorem watchReqDec_depth0 (depth : w64) (d : Nat) (h : uint.nat depth = d + 1) :
    (depth - W64 1 = W64 0) ↔ d = 0 := by
  constructor
  · intro e; have := congrArg uint.nat e; word
  · intro e; subst e; word

theorem watchReqDec_depth1 (depth : w64) (d : Nat) (h : uint.nat depth = d + 1) : uint.nat (depth - W64 1) = d := by
  word

theorem watchReqUDec_peek (iv : GoInterface) (o : Option WatchReqU) :
    watchReqUDec (GF := GF) iv o ⊢
      ⌜match o with
        | none => iv = interface.nil
        | some (.create _) => ∃ w : Loc, iv = interface.mkOk watchReqTyC #w
        | some (.cancel _) => ∃ w : Loc, iv = interface.mkOk watchReqTyX #w
        | some (.progress _) => ∃ w : Loc, iv = interface.mkOk watchReqTyP #w⌝ ∗ watchReqUDec iv o := by
  rcases o with _ | (r | r | r) <;> simp only [watchReqUDec]
  · iintro %h; isplitr <;> ipureintro <;> exact h
  all_goals
    iintro ⟨%w, %q, %h, HW, HQ⟩
    isplitr
    · ipureintro; exact ⟨w, h.1⟩
    iexists w, q
    iframe
    ipureintro; exact h

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem watchReqField_one
    (wp_ConsumeBytes : models_lab.pbcodec.ConsumeBytes.spec (GF := GF) (hG := hG))
    (wp_SkipField : models_lab.pbcodec.SkipField.spec (GF := GF) (hG := hG))
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_CreateDecode : WatchCreateRequest.PbModelDecode.spec (GF := GF) (hG := hG))
    (wp_CancelDecode : WatchCancelRequest.PbModelDecode.spec (GF := GF) (hG := hG))
    (wp_ProgressDecode : WatchProgressRequest.PbModelDecode.spec (GF := GF) (hG := hG))
    (d : Nat) : watchReqFieldT (GF := GF) (hG := hG) d := by
  intro l c b dq bs num typ depth hnum htyp hdepth hflen
  rcases c with ⟨o, u⟩
  wp_start as ⟨Hst, Hb⟩
  iunfold watchReqDecSt at Hst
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
       rw [watchReqStep_len d ⟨o, u⟩ 2 (by decide)]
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
         iunfold watchReqDecSt
         iexists sv
         iframe
       | some p =>
         obtain ⟨body, r⟩ := p
         simp only [hrl]
         icases Hr with ⟨%Hok, Hbody, Hw⟩
         obtain ⟨rfl, hn⟩ := Hok
         ihave ⟨%hpk, HO⟩ := watchReqUDec_peek _ _ $$ HO
         rcases o with _ | (r0 | r0 | r0)
         · try wp_auto
           rw [hpk]
           wp_auto
           irename : («$r0_ptr» ↦ (zero_val etcdserverpb.WatchCancelRequest) : IProp GF) => HZ
           ihave HQ := watchCancelReqDecSt_zero _ $$ HZ
           wp_apply (wp_CancelDecode _ watchCancelReqEmpty s dq body (depth - W64 1)) $$ [$HQ $Hbody]
             as %ok2 ⟨Hbody, %c2, HQ, %Hok2⟩
           ihave Hb := Hw $$ Hbody
           simp only [watchReqApplyK, WatchReqC.createOr, WatchReqC.cancelOr, WatchReqC.progressOr]
           by_cases hz : d = 0
           · rw [ite_eq_left_of_eq_true _ _ (eq_true ((watchReqDec_depth0 depth d hdepth).2 hz))] at Hok2
             subst Hok2
             simp only [atDepth, hz, ite_true, Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨none, u⟩
             iunfold watchReqDecSt
             iexists sv
             iframe Hl Hu Hucap
             rw [hpk]
             iexact HO
           rw [ite_eq_right_of_eq_false _ _ (eq_false (fun e => hz ((watchReqDec_depth0 depth d hdepth).1 e)))] at Hok2
           simp only [atDepth, hz, ite_false]
           cases hd : watchCancelReqDecodeInto watchCancelReqEmpty body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             simp only [Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨none, u⟩
             iunfold watchReqDecSt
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
             ihave HO' := watchReqUDec_cancel_intro _ _ _ $$ [HQ «$r0»]
             · iframe
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             iunfold watchReqDecSt
             iexists _
             iframe Hl Hu Hucap
             try simp only
             iframe
         · obtain ⟨w, hiv⟩ := hpk
           try wp_auto
           rw [hiv]
           wp_auto
           irename : («$r0_ptr» ↦ (zero_val etcdserverpb.WatchCancelRequest) : IProp GF) => HZ
           ihave HQ := watchCancelReqDecSt_zero _ $$ HZ
           wp_apply (wp_CancelDecode _ watchCancelReqEmpty s dq body (depth - W64 1)) $$ [$HQ $Hbody]
             as %ok2 ⟨Hbody, %c2, HQ, %Hok2⟩
           ihave Hb := Hw $$ Hbody
           simp only [watchReqApplyK, WatchReqC.createOr, WatchReqC.cancelOr, WatchReqC.progressOr]
           by_cases hz : d = 0
           · rw [ite_eq_left_of_eq_true _ _ (eq_true ((watchReqDec_depth0 depth d hdepth).2 hz))] at Hok2
             subst Hok2
             simp only [atDepth, hz, ite_true, Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.create r0), u⟩
             iunfold watchReqDecSt
             iexists sv
             iframe Hl Hu Hucap
             rw [hiv]
             iexact HO
           rw [ite_eq_right_of_eq_false _ _ (eq_false (fun e => hz ((watchReqDec_depth0 depth d hdepth).1 e)))] at Hok2
           simp only [atDepth, hz, ite_false]
           cases hd : watchCancelReqDecodeInto watchCancelReqEmpty body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             simp only [Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.create r0), u⟩
             iunfold watchReqDecSt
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
             ihave HO' := watchReqUDec_cancel_intro _ _ _ $$ [HQ «$r0»]
             · iframe
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             iunfold watchReqDecSt
             iexists _
             iframe Hl Hu Hucap
             try simp only
             iframe
         · obtain ⟨w, hiv⟩ := hpk
           try wp_auto
           rw [hiv]
           ihave ⟨%w', %q, %hiv', HW, HQ⟩ := watchReqUDec_cancel_elim _ _ $$ HO
           obtain ⟨hiv', hw⟩ := hiv'
           have ew : w = w' := (mkOk_inj (sem := sem) hiv').2
           subst ew
           ihave ⟨%hq, HQ⟩ := watchCancelReqDecSt_nn _ _ $$ HQ
           wp_auto
           try simp only [decide_eq_false hw]
           try wp_auto
           try simp only [decide_eq_false hq]
           try wp_auto
           wp_apply (wp_CancelDecode q r0 s dq body (depth - W64 1)) $$ [$HQ $Hbody]
             as %ok2 ⟨Hbody, %c2, HQ, %Hok2⟩
           ihave Hb := Hw $$ Hbody
           simp only [watchReqApplyK, WatchReqC.createOr, WatchReqC.cancelOr, WatchReqC.progressOr]
           by_cases hz : d = 0
           · rw [ite_eq_left_of_eq_true _ _ (eq_true ((watchReqDec_depth0 depth d hdepth).2 hz))] at Hok2
             subst Hok2
             simp only [atDepth, hz, ite_true, Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.cancel c2), u⟩
             iunfold watchReqDecSt
             iexists sv
             iframe Hl Hu Hucap
             rw [hiv]
             iapply watchReqUDec_cancel_field w q c2 hw
             iframe
           rw [ite_eq_right_of_eq_false _ _ (eq_false (fun e => hz ((watchReqDec_depth0 depth d hdepth).1 e)))] at Hok2
           simp only [atDepth, hz, ite_false]
           cases hd : watchCancelReqDecodeInto r0 body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             simp only [Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.cancel c2), u⟩
             iunfold watchReqDecSt
             iexists sv
             iframe Hl Hu Hucap
             rw [hiv]
             iapply watchReqUDec_cancel_field w q c2 hw
             iframe
           | some c3 =>
             rw [hd] at Hok2
             obtain ⟨rfl, rfl⟩ := Hok2
             simp only [Option.map_some]
             wp_auto
             try simp only
             ihave HO' := watchReqUDec_cancel_field w q _ hw $$ [HW HQ]
             · iframe
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             iunfold watchReqDecSt
             iexists _
             iframe Hl Hu Hucap
             try simp only
             iframe
         · obtain ⟨w, hiv⟩ := hpk
           try wp_auto
           rw [hiv]
           wp_auto
           irename : («$r0_ptr» ↦ (zero_val etcdserverpb.WatchCancelRequest) : IProp GF) => HZ
           ihave HQ := watchCancelReqDecSt_zero _ $$ HZ
           wp_apply (wp_CancelDecode _ watchCancelReqEmpty s dq body (depth - W64 1)) $$ [$HQ $Hbody]
             as %ok2 ⟨Hbody, %c2, HQ, %Hok2⟩
           ihave Hb := Hw $$ Hbody
           simp only [watchReqApplyK, WatchReqC.createOr, WatchReqC.cancelOr, WatchReqC.progressOr]
           by_cases hz : d = 0
           · rw [ite_eq_left_of_eq_true _ _ (eq_true ((watchReqDec_depth0 depth d hdepth).2 hz))] at Hok2
             subst Hok2
             simp only [atDepth, hz, ite_true, Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.progress r0), u⟩
             iunfold watchReqDecSt
             iexists sv
             iframe Hl Hu Hucap
             rw [hiv]
             iexact HO
           rw [ite_eq_right_of_eq_false _ _ (eq_false (fun e => hz ((watchReqDec_depth0 depth d hdepth).1 e)))] at Hok2
           simp only [atDepth, hz, ite_false]
           cases hd : watchCancelReqDecodeInto watchCancelReqEmpty body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             simp only [Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.progress r0), u⟩
             iunfold watchReqDecSt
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
             ihave HO' := watchReqUDec_cancel_intro _ _ _ $$ [HQ «$r0»]
             · iframe
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             iunfold watchReqDecSt
             iexists _
             iframe Hl Hu Hucap
             try simp only
             iframe
      )
    | (have hN' : N = 3 := by simp only [hw0, hw1, hw2, hw3, hw4] at hN; omega
       have hT' : T = 2 := by simp only [hw0, hw1, hw2, hw3, hw4] at hT; omega
       subst hN' hT'
       try simp only [hw3, hw2]
       rw [watchReqStep_len d ⟨o, u⟩ 3 (by decide)]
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
         iunfold watchReqDecSt
         iexists sv
         iframe
       | some p =>
         obtain ⟨body, r⟩ := p
         simp only [hrl]
         icases Hr with ⟨%Hok, Hbody, Hw⟩
         obtain ⟨rfl, hn⟩ := Hok
         ihave ⟨%hpk, HO⟩ := watchReqUDec_peek _ _ $$ HO
         rcases o with _ | (r0 | r0 | r0)
         · try wp_auto
           rw [hpk]
           wp_auto
           irename : («$r0_ptr» ↦ (zero_val etcdserverpb.WatchProgressRequest) : IProp GF) => HZ
           ihave HQ := watchProgressReqDecSt_zero _ $$ HZ
           wp_apply (wp_ProgressDecode _ watchProgressReqEmpty s dq body (depth - W64 1)) $$ [$HQ $Hbody]
             as %ok2 ⟨Hbody, %c2, HQ, %Hok2⟩
           ihave Hb := Hw $$ Hbody
           simp only [watchReqApplyK, WatchReqC.createOr, WatchReqC.cancelOr, WatchReqC.progressOr]
           by_cases hz : d = 0
           · rw [ite_eq_left_of_eq_true _ _ (eq_true ((watchReqDec_depth0 depth d hdepth).2 hz))] at Hok2
             subst Hok2
             simp only [atDepth, hz, ite_true, Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨none, u⟩
             iunfold watchReqDecSt
             iexists sv
             iframe Hl Hu Hucap
             rw [hpk]
             iexact HO
           rw [ite_eq_right_of_eq_false _ _ (eq_false (fun e => hz ((watchReqDec_depth0 depth d hdepth).1 e)))] at Hok2
           simp only [atDepth, hz, ite_false]
           cases hd : watchProgressReqDecodeInto watchProgressReqEmpty body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             simp only [Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨none, u⟩
             iunfold watchReqDecSt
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
             ihave HO' := watchReqUDec_progress_intro _ _ _ $$ [HQ «$r0»]
             · iframe
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             iunfold watchReqDecSt
             iexists _
             iframe Hl Hu Hucap
             try simp only
             iframe
         · obtain ⟨w, hiv⟩ := hpk
           try wp_auto
           rw [hiv]
           wp_auto
           irename : («$r0_ptr» ↦ (zero_val etcdserverpb.WatchProgressRequest) : IProp GF) => HZ
           ihave HQ := watchProgressReqDecSt_zero _ $$ HZ
           wp_apply (wp_ProgressDecode _ watchProgressReqEmpty s dq body (depth - W64 1)) $$ [$HQ $Hbody]
             as %ok2 ⟨Hbody, %c2, HQ, %Hok2⟩
           ihave Hb := Hw $$ Hbody
           simp only [watchReqApplyK, WatchReqC.createOr, WatchReqC.cancelOr, WatchReqC.progressOr]
           by_cases hz : d = 0
           · rw [ite_eq_left_of_eq_true _ _ (eq_true ((watchReqDec_depth0 depth d hdepth).2 hz))] at Hok2
             subst Hok2
             simp only [atDepth, hz, ite_true, Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.create r0), u⟩
             iunfold watchReqDecSt
             iexists sv
             iframe Hl Hu Hucap
             rw [hiv]
             iexact HO
           rw [ite_eq_right_of_eq_false _ _ (eq_false (fun e => hz ((watchReqDec_depth0 depth d hdepth).1 e)))] at Hok2
           simp only [atDepth, hz, ite_false]
           cases hd : watchProgressReqDecodeInto watchProgressReqEmpty body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             simp only [Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.create r0), u⟩
             iunfold watchReqDecSt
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
             ihave HO' := watchReqUDec_progress_intro _ _ _ $$ [HQ «$r0»]
             · iframe
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             iunfold watchReqDecSt
             iexists _
             iframe Hl Hu Hucap
             try simp only
             iframe
         · obtain ⟨w, hiv⟩ := hpk
           try wp_auto
           rw [hiv]
           wp_auto
           irename : («$r0_ptr» ↦ (zero_val etcdserverpb.WatchProgressRequest) : IProp GF) => HZ
           ihave HQ := watchProgressReqDecSt_zero _ $$ HZ
           wp_apply (wp_ProgressDecode _ watchProgressReqEmpty s dq body (depth - W64 1)) $$ [$HQ $Hbody]
             as %ok2 ⟨Hbody, %c2, HQ, %Hok2⟩
           ihave Hb := Hw $$ Hbody
           simp only [watchReqApplyK, WatchReqC.createOr, WatchReqC.cancelOr, WatchReqC.progressOr]
           by_cases hz : d = 0
           · rw [ite_eq_left_of_eq_true _ _ (eq_true ((watchReqDec_depth0 depth d hdepth).2 hz))] at Hok2
             subst Hok2
             simp only [atDepth, hz, ite_true, Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.cancel r0), u⟩
             iunfold watchReqDecSt
             iexists sv
             iframe Hl Hu Hucap
             rw [hiv]
             iexact HO
           rw [ite_eq_right_of_eq_false _ _ (eq_false (fun e => hz ((watchReqDec_depth0 depth d hdepth).1 e)))] at Hok2
           simp only [atDepth, hz, ite_false]
           cases hd : watchProgressReqDecodeInto watchProgressReqEmpty body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             simp only [Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.cancel r0), u⟩
             iunfold watchReqDecSt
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
             ihave HO' := watchReqUDec_progress_intro _ _ _ $$ [HQ «$r0»]
             · iframe
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             iunfold watchReqDecSt
             iexists _
             iframe Hl Hu Hucap
             try simp only
             iframe
         · obtain ⟨w, hiv⟩ := hpk
           try wp_auto
           rw [hiv]
           ihave ⟨%w', %q, %hiv', HW, HQ⟩ := watchReqUDec_progress_elim _ _ $$ HO
           obtain ⟨hiv', hw⟩ := hiv'
           have ew : w = w' := (mkOk_inj (sem := sem) hiv').2
           subst ew
           ihave ⟨%hq, HQ⟩ := watchProgressReqDecSt_nn _ _ $$ HQ
           wp_auto
           try simp only [decide_eq_false hw]
           try wp_auto
           try simp only [decide_eq_false hq]
           try wp_auto
           wp_apply (wp_ProgressDecode q r0 s dq body (depth - W64 1)) $$ [$HQ $Hbody]
             as %ok2 ⟨Hbody, %c2, HQ, %Hok2⟩
           ihave Hb := Hw $$ Hbody
           simp only [watchReqApplyK, WatchReqC.createOr, WatchReqC.cancelOr, WatchReqC.progressOr]
           by_cases hz : d = 0
           · rw [ite_eq_left_of_eq_true _ _ (eq_true ((watchReqDec_depth0 depth d hdepth).2 hz))] at Hok2
             subst Hok2
             simp only [atDepth, hz, ite_true, Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.progress c2), u⟩
             iunfold watchReqDecSt
             iexists sv
             iframe Hl Hu Hucap
             rw [hiv]
             iapply watchReqUDec_progress_field w q c2 hw
             iframe
           rw [ite_eq_right_of_eq_false _ _ (eq_false (fun e => hz ((watchReqDec_depth0 depth d hdepth).1 e)))] at Hok2
           simp only [atDepth, hz, ite_false]
           cases hd : watchProgressReqDecodeInto r0 body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             simp only [Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.progress c2), u⟩
             iunfold watchReqDecSt
             iexists sv
             iframe Hl Hu Hucap
             rw [hiv]
             iapply watchReqUDec_progress_field w q c2 hw
             iframe
           | some c3 =>
             rw [hd] at Hok2
             obtain ⟨rfl, rfl⟩ := Hok2
             simp only [Option.map_some]
             wp_auto
             try simp only
             ihave HO' := watchReqUDec_progress_field w q _ hw $$ [HW HQ]
             · iframe
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             iunfold watchReqDecSt
             iexists _
             iframe Hl Hu Hucap
             try simp only
             iframe
      )
    | (have hN' : N = 1 := by simp only [hw0, hw1, hw2, hw3, hw4] at hN; omega
       have hT' : T = 2 := by simp only [hw0, hw1, hw2, hw3, hw4] at hT; omega
       subst hN' hT'
       try simp only [hw1, hw2]
       rw [watchReqStep_len d ⟨o, u⟩ 1 (by decide)]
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
         iunfold watchReqDecSt
         iexists sv
         iframe
       | some p =>
         obtain ⟨body, r⟩ := p
         simp only [hrl]
         icases Hr with ⟨%Hok, Hbody, Hw⟩
         obtain ⟨rfl, hn⟩ := Hok
         ihave ⟨%hpk, HO⟩ := watchReqUDec_peek _ _ $$ HO
         rcases o with _ | (r0 | r0 | r0)
         · try wp_auto
           rw [hpk]
           wp_auto
           irename : («$r0_ptr» ↦ (zero_val etcdserverpb.WatchCreateRequest) : IProp GF) => HZ
           ihave HQ := watchCreateReqDecSt_zero _ $$ HZ
           wp_apply (wp_CreateDecode _ watchCreateReqEmpty s dq body (depth - W64 1) (watchReqDec_flen hflen hrl _ rfl)) $$ [$HQ $Hbody]
             as %ok2 ⟨Hbody, %c2, HQ, %Hok2⟩
           ihave Hb := Hw $$ Hbody
           simp only [watchReqApplyK, WatchReqC.createOr, WatchReqC.cancelOr, WatchReqC.progressOr]
           by_cases hz : d = 0
           · rw [ite_eq_left_of_eq_true _ _ (eq_true ((watchReqDec_depth0 depth d hdepth).2 hz))] at Hok2
             subst Hok2
             simp only [atDepth, hz, ite_true, Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨none, u⟩
             iunfold watchReqDecSt
             iexists sv
             iframe Hl Hu Hucap
             rw [hpk]
             iexact HO
           rw [ite_eq_right_of_eq_false _ _ (eq_false (fun e => hz ((watchReqDec_depth0 depth d hdepth).1 e)))] at Hok2
           simp only [atDepth, hz, ite_false]
           cases hd : watchCreateReqDecodeInto watchCreateReqEmpty body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             simp only [Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨none, u⟩
             iunfold watchReqDecSt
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
             ihave HO' := watchReqUDec_create_intro _ _ _ $$ [HQ «$r0»]
             · iframe
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             iunfold watchReqDecSt
             iexists _
             iframe Hl Hu Hucap
             try simp only
             iframe
         · obtain ⟨w, hiv⟩ := hpk
           try wp_auto
           rw [hiv]
           ihave ⟨%w', %q, %hiv', HW, HQ⟩ := watchReqUDec_create_elim _ _ $$ HO
           obtain ⟨hiv', hw⟩ := hiv'
           have ew : w = w' := (mkOk_inj (sem := sem) hiv').2
           subst ew
           ihave ⟨%hq, HQ⟩ := watchCreateReqDecSt_nn _ _ $$ HQ
           wp_auto
           try simp only [decide_eq_false hw]
           try wp_auto
           try simp only [decide_eq_false hq]
           try wp_auto
           wp_apply (wp_CreateDecode q r0 s dq body (depth - W64 1) (watchReqDec_flen hflen hrl _ rfl)) $$ [$HQ $Hbody]
             as %ok2 ⟨Hbody, %c2, HQ, %Hok2⟩
           ihave Hb := Hw $$ Hbody
           simp only [watchReqApplyK, WatchReqC.createOr, WatchReqC.cancelOr, WatchReqC.progressOr]
           by_cases hz : d = 0
           · rw [ite_eq_left_of_eq_true _ _ (eq_true ((watchReqDec_depth0 depth d hdepth).2 hz))] at Hok2
             subst Hok2
             simp only [atDepth, hz, ite_true, Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.create c2), u⟩
             iunfold watchReqDecSt
             iexists sv
             iframe Hl Hu Hucap
             rw [hiv]
             iapply watchReqUDec_create_field w q c2 hw
             iframe
           rw [ite_eq_right_of_eq_false _ _ (eq_false (fun e => hz ((watchReqDec_depth0 depth d hdepth).1 e)))] at Hok2
           simp only [atDepth, hz, ite_false]
           cases hd : watchCreateReqDecodeInto r0 body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             simp only [Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.create c2), u⟩
             iunfold watchReqDecSt
             iexists sv
             iframe Hl Hu Hucap
             rw [hiv]
             iapply watchReqUDec_create_field w q c2 hw
             iframe
           | some c3 =>
             rw [hd] at Hok2
             obtain ⟨rfl, rfl⟩ := Hok2
             simp only [Option.map_some]
             wp_auto
             try simp only
             ihave HO' := watchReqUDec_create_field w q _ hw $$ [HW HQ]
             · iframe
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             iunfold watchReqDecSt
             iexists _
             iframe Hl Hu Hucap
             try simp only
             iframe
         · obtain ⟨w, hiv⟩ := hpk
           try wp_auto
           rw [hiv]
           wp_auto
           irename : («$r0_ptr» ↦ (zero_val etcdserverpb.WatchCreateRequest) : IProp GF) => HZ
           ihave HQ := watchCreateReqDecSt_zero _ $$ HZ
           wp_apply (wp_CreateDecode _ watchCreateReqEmpty s dq body (depth - W64 1) (watchReqDec_flen hflen hrl _ rfl)) $$ [$HQ $Hbody]
             as %ok2 ⟨Hbody, %c2, HQ, %Hok2⟩
           ihave Hb := Hw $$ Hbody
           simp only [watchReqApplyK, WatchReqC.createOr, WatchReqC.cancelOr, WatchReqC.progressOr]
           by_cases hz : d = 0
           · rw [ite_eq_left_of_eq_true _ _ (eq_true ((watchReqDec_depth0 depth d hdepth).2 hz))] at Hok2
             subst Hok2
             simp only [atDepth, hz, ite_true, Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.cancel r0), u⟩
             iunfold watchReqDecSt
             iexists sv
             iframe Hl Hu Hucap
             rw [hiv]
             iexact HO
           rw [ite_eq_right_of_eq_false _ _ (eq_false (fun e => hz ((watchReqDec_depth0 depth d hdepth).1 e)))] at Hok2
           simp only [atDepth, hz, ite_false]
           cases hd : watchCreateReqDecodeInto watchCreateReqEmpty body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             simp only [Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.cancel r0), u⟩
             iunfold watchReqDecSt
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
             ihave HO' := watchReqUDec_create_intro _ _ _ $$ [HQ «$r0»]
             · iframe
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             iunfold watchReqDecSt
             iexists _
             iframe Hl Hu Hucap
             try simp only
             iframe
         · obtain ⟨w, hiv⟩ := hpk
           try wp_auto
           rw [hiv]
           wp_auto
           irename : («$r0_ptr» ↦ (zero_val etcdserverpb.WatchCreateRequest) : IProp GF) => HZ
           ihave HQ := watchCreateReqDecSt_zero _ $$ HZ
           wp_apply (wp_CreateDecode _ watchCreateReqEmpty s dq body (depth - W64 1) (watchReqDec_flen hflen hrl _ rfl)) $$ [$HQ $Hbody]
             as %ok2 ⟨Hbody, %c2, HQ, %Hok2⟩
           ihave Hb := Hw $$ Hbody
           simp only [watchReqApplyK, WatchReqC.createOr, WatchReqC.cancelOr, WatchReqC.progressOr]
           by_cases hz : d = 0
           · rw [ite_eq_left_of_eq_true _ _ (eq_true ((watchReqDec_depth0 depth d hdepth).2 hz))] at Hok2
             subst Hok2
             simp only [atDepth, hz, ite_true, Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.progress r0), u⟩
             iunfold watchReqDecSt
             iexists sv
             iframe Hl Hu Hucap
             rw [hiv]
             iexact HO
           rw [ite_eq_right_of_eq_false _ _ (eq_false (fun e => hz ((watchReqDec_depth0 depth d hdepth).1 e)))] at Hok2
           simp only [atDepth, hz, ite_false]
           cases hd : watchCreateReqDecodeInto watchCreateReqEmpty body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             simp only [Option.map_none]
             wp_auto
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | rfl | trivial
             iexists ⟨some (.progress r0), u⟩
             iunfold watchReqDecSt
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
             ihave HO' := watchReqUDec_create_intro _ _ _ $$ [HQ «$r0»]
             · iframe
             iapply HΦ
             iframe Hb
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             iunfold watchReqDecSt
             iexists _
             iframe Hl Hu Hucap
             try simp only
             iframe
      )
    | -- any other record: skipped, kept in the unknown fields
      (have hnk : ¬ ((N = 1 ∨ N = 2 ∨ N = 3) ∧ T = 2) := by
         intro h
         rcases h with ⟨h1 | h1 | h1, h2⟩ <;> word
       wp_apply wp_SkipField $$ [$Hb] as %k %ok ⟨Hb, %Hr⟩
       have hU := watchReqStep_unknown d ⟨o, u⟩ N T bs hnk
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
         iunfold watchReqDecSt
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
         iunfold watchReqDecSt
         subst N T
         try simp only [hw0, hw1, hw2, hw3, hw4]
         iexists _
         iframe Hl HO
         rw [hks]
         try simp only
         iframe)

theorem WatchRequest.PbModelDecodeField.wp_proof
    (wp_ConsumeBytes : models_lab.pbcodec.ConsumeBytes.spec (GF := GF) (hG := hG))
    (wp_SkipField : models_lab.pbcodec.SkipField.spec (GF := GF) (hG := hG))
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_CreateDecode : WatchCreateRequest.PbModelDecode.spec (GF := GF) (hG := hG))
    (wp_CancelDecode : WatchCancelRequest.PbModelDecode.spec (GF := GF) (hG := hG))
    (wp_ProgressDecode : WatchProgressRequest.PbModelDecode.spec (GF := GF) (hG := hG)) :
    WatchRequest.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  fun l c b dq bs num typ depth hnum htyp hdepth hflen =>
    watchReqField_one wp_ConsumeBytes wp_SkipField wp_AppendTag wp_CreateDecode wp_CancelDecode wp_ProgressDecode
      (uint.nat depth - 1) l c b dq bs num typ depth hnum htyp (by omega) hflen

end proof

end EtcdGrove
end Perennial
