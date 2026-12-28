/-
The proofs of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/RequestOp__PbModelAppend.lean` and
`TxnRequest__PbModelAppend.lean`, together (a recursive group, `etc/recursive-groups.txt`): `RequestOp`'s
member's record (as `Compare`'s `switch`, joined) appends a transaction by `TxnRequest.PbModelAppend`, whose
loops (as `RangeResponse`'s) append each operation by `RequestOp.PbModelAppend`. Both triples for contents of
size below `N`, by induction on `N` (`append_joint`); each sub-message is frozen, appended through its frozen
object (`*AppendRo`: its fields `↦□`), its size by its own `PbModelSize(cached)` (the `PbModelSize` group's
specs, callees outside this group), under its witness when cached.
-/
module

public import Proof.AbstractBullets
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RequestOp__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.TxnRequest__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RequestOp__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.TxnRequest__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.Compare__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.Compare__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnRequestFresh
public import Net.Spec.models_lab.pbcodec.AppendTag
public import Net.Spec.models_lab.pbcodec.AppendVarint
public import Net.Proof.models_lab.pbcodec.WireDefs
public import Proof.go_etcd_io.raft.v3.PbEncLoop
public import Proof.github_com.mit_pdos.etcd_grove.OmegaOnly
public import Proof.github_com.mit_pdos.etcd_grove.ClearPropsLenient

@[expose] public section

-- Build speed: `·` blocks of 20 lines or more proved as auxiliary theorems (`Proof/AbstractBullets.lean`),
-- -5% of this module's CPU (2026-12-23; notes/STATUS.md, "Build performance (2026-12-23)").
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

set_option goose.wp.extras true

/-! ## A frozen leaf appended -/

theorem rangeReqAppendRo (wp_Append : RangeRequest.PbModelAppend.spec (GF := GF) (hG := hG)) (q : Loc) (r : RangeReqC)
    (b : GoSlice) (bs : List w8) (cached : Bool) :
    {{ rangeReqRoC (GF := GF) q r ∗ b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
      (App (App (Val (q @!! go.GoType.PointerType etcdserverpb.RangeRequest.ty @!! go!"PbModelAppend"))
        (Val #b)) (Val #cached))
    {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
        b' ↦* (bs ++ rangeReqEnc r) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }} := by
  wp_start_folded as ⟨#Hro, Hb, Hcap⟩
  iunfold rangeReqRoC at Hro
  icases Hro with ⟨%Hq, #Hc, #Hpb, -⟩
  iunfold rangeReqCells at Hc
  icases Hc with ⟨%s1, %s2, #Hf, #H1, #H2⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  wp_apply (wp_Append q DFrac.discard DFrac.discard DFrac.discard DFrac.discard s1 s2 us r b bs cached Hq) $$ [$Hf $H1 $H2 $HU $HUs $Hb $Hcap]
    as %b' ⟨-, -, -, -, -, Hb, Hcap, Hk⟩
  iapply HΦ
  iframe

theorem putReqAppendRo (wp_Append : PutRequest.PbModelAppend.spec (GF := GF) (hG := hG)) (q : Loc) (r : PutReqC)
    (b : GoSlice) (bs : List w8) (cached : Bool) :
    {{ putReqRoC (GF := GF) q r ∗ b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
      (App (App (Val (q @!! go.GoType.PointerType etcdserverpb.PutRequest.ty @!! go!"PbModelAppend"))
        (Val #b)) (Val #cached))
    {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
        b' ↦* (bs ++ putReqEnc r) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }} := by
  wp_start_folded as ⟨#Hro, Hb, Hcap⟩
  iunfold putReqRoC at Hro
  icases Hro with ⟨%Hq, #Hc, #Hpb, -⟩
  iunfold putReqCells at Hc
  icases Hc with ⟨%s1, %s2, #Hf, #H1, #H2⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  wp_apply (wp_Append q DFrac.discard DFrac.discard DFrac.discard DFrac.discard s1 s2 us r b bs cached Hq) $$ [$Hf $H1 $H2 $HU $HUs $Hb $Hcap]
    as %b' ⟨-, -, -, -, -, Hb, Hcap, Hk⟩
  iapply HΦ
  iframe

theorem delRangeReqAppendRo (wp_Append : DeleteRangeRequest.PbModelAppend.spec (GF := GF) (hG := hG)) (q : Loc) (r : DelRangeReqC)
    (b : GoSlice) (bs : List w8) (cached : Bool) :
    {{ delRangeReqRoC (GF := GF) q r ∗ b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
      (App (App (Val (q @!! go.GoType.PointerType etcdserverpb.DeleteRangeRequest.ty @!! go!"PbModelAppend"))
        (Val #b)) (Val #cached))
    {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
        b' ↦* (bs ++ delRangeReqEnc r) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }} := by
  wp_start_folded as ⟨#Hro, Hb, Hcap⟩
  iunfold delRangeReqRoC at Hro
  icases Hro with ⟨%Hq, #Hc, #Hpb, -⟩
  iunfold delRangeReqCells at Hc
  icases Hc with ⟨%s1, %s2, #Hf, #H1, #H2⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  wp_apply (wp_Append q DFrac.discard DFrac.discard DFrac.discard DFrac.discard s1 s2 us r b bs cached Hq) $$ [$Hf $H1 $H2 $HU $HUs $Hb $Hcap]
    as %b' ⟨-, -, -, -, -, Hb, Hcap, Hk⟩
  iapply HΦ
  iframe

theorem cmpAppendRo (wp_Append : Compare.PbModelAppend.spec (GF := GF) (hG := hG)) (q : Loc) (r : CmpC)
    (b : GoSlice) (bs : List w8) (cached : Bool) :
    {{ cmpRoC (GF := GF) q r ∗ b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
      (App (App (Val (q @!! go.GoType.PointerType etcdserverpb.Compare.ty @!! go!"PbModelAppend"))
        (Val #b)) (Val #cached))
    {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
        b' ↦* (bs ++ cmpEnc r) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }} := by
  wp_start_folded as ⟨#Hro, Hb, Hcap⟩
  iunfold cmpRoC at Hro
  icases Hro with ⟨%Hq, #Hc, #Hpb, -⟩
  iunfold cmpCells at Hc
  icases Hc with ⟨%s3, %s4, %iv, #Hf, #H1, #H2, #HT⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  wp_apply (wp_Append q DFrac.discard DFrac.discard DFrac.discard DFrac.discard DFrac.discard DFrac.discard s3 s4 us iv r b bs cached Hq) $$ [$Hf $H1 $H2 $HT $HU $HUs $Hb $Hcap]
    as %b' ⟨-, -, -, -, -, -, Hb, Hcap, Hk⟩
  iapply HΦ
  iframe

/-! ## The triples, one content at a time -/

/-- `RequestOp.PbModelAppend.spec` at one content. -/
abbrev reqOpAppendT (c : ReqOpC) : Prop :=
  ∀ (l : Loc) (dq du : DFrac) (iv : GoInterface) (us : GoSlice) (b : GoSlice) (bs : List w8) (cached : Bool),
  l ≠ null → bs.length + reqOpSize c < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[etcdserverpb.RequestOp, go!"Request"] ↦{dq} iv ∗ reqOpURo iv c.req ∗
      (if cached then reqOpUFresh iv c.req else True) ∗
      l.[etcdserverpb.RequestOp, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.RequestOp.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      l.[etcdserverpb.RequestOp, go!"Request"] ↦{dq} iv ∗
      l.[etcdserverpb.RequestOp, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b' ↦* (bs ++ reqOpEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

/-- `TxnRequest.PbModelAppend.spec` at one content. -/
abbrev txnReqAppendT (t : TxnReqC) : Prop :=
  ∀ (l : Loc) (dq d1 d2 d3 du : DFrac) (s1 s2 s3 : GoSlice) (ps1 ps2 ps3 : List Loc) (us : GoSlice)
    (b : GoSlice) (bs : List w8) (cached : Bool),
  l ≠ null → bs.length + txnReqSize t < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[etcdserverpb.TxnRequest, go!"Compare"] ↦{dq} s1 ∗ s1 ↦*{d1} ps1 ∗
      l.[etcdserverpb.TxnRequest, go!"Success"] ↦{dq} s2 ∗ s2 ↦*{d2} ps2 ∗
      l.[etcdserverpb.TxnRequest, go!"Failure"] ↦{dq} s3 ∗ s3 ↦*{d3} ps3 ∗
      ([∗list] q;e ∈ ps1;t.compare, cmpRoC q e) ∗ reqOpsRoC ps2 t.success ∗ reqOpsRoC ps3 t.failure ∗
      (if cached then txnReqSubFresh ps1 ps2 ps3 t else True) ∗
      l.[etcdserverpb.TxnRequest, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} t.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.TxnRequest.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      l.[etcdserverpb.TxnRequest, go!"Compare"] ↦{dq} s1 ∗ s1 ↦*{d1} ps1 ∗
      l.[etcdserverpb.TxnRequest, go!"Success"] ↦{dq} s2 ∗ s2 ↦*{d2} ps2 ∗
      l.[etcdserverpb.TxnRequest, go!"Failure"] ↦{dq} s3 ∗ s3 ↦*{d3} ps3 ∗
      l.[etcdserverpb.TxnRequest, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} t.uf ∗
      b' ↦* (bs ++ txnReqEnc t) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

/-- A frozen `RequestOp` appended (under its witness when cached). -/
abbrev reqOpAppendRo (c : ReqOpC) : Prop :=
  ∀ (l : Loc) (b : GoSlice) (bs : List w8) (cached : Bool), bs.length + reqOpSize c < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ reqOpRoC (GF := GF) l c ∗
      (if cached then reqOpFresh l c else True) ∗ b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.RequestOp.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      b' ↦* (bs ++ reqOpEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

/-- A frozen `TxnRequest` appended (under its witness when cached). -/
abbrev txnReqAppendRo (t : TxnReqC) : Prop :=
  ∀ (l : Loc) (b : GoSlice) (bs : List w8) (cached : Bool), bs.length + txnReqSize t < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ txnReqRoC (GF := GF) l t ∗
      (if cached then txnReqFresh l t else True) ∗ b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.TxnRequest.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      b' ↦* (bs ++ txnReqEnc t) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

theorem reqOpAppendRo_of (c : ReqOpC) (h : reqOpAppendT (GF := GF) (hG := hG) c) :
    reqOpAppendRo (GF := GF) (hG := hG) c := by
  intro l b bs cached hb
  wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
  rw [reqOpRoC_eq]
  iunfold reqOpSubs at Hro
  icases Hro with ⟨%Hl, ⟨%iv, #HR, #HO⟩, #Hpb, -⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  ihave ⟨-, #Hmf⟩ := reqOpSz_fresh_split l c iv cached $$ HR Hfr
  wp_apply (h l DFrac.discard DFrac.discard iv us b bs cached Hl hb) $$ [$Hpkg $HR $HO $Hmf $HU $HUs $Hb $Hcap]
    as %b' ⟨-, -, -, Hb, Hcap, Hk⟩
  iapply HΦ
  iframe

theorem txnReqAppendRo_of (t : TxnReqC) (h : txnReqAppendT (GF := GF) (hG := hG) t) :
    txnReqAppendRo (GF := GF) (hG := hG) t := by
  intro l b bs cached hb
  wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
  rw [txnReqRoC_eq]
  iunfold txnReqSubs at Hro
  icases Hro with ⟨%Hl, ⟨⟨%s1, %ps1, #F1, #HS1, #H1s⟩, ⟨%s2, %ps2, #F2, #HS2, #H2s⟩, ⟨%s3, %ps3, #F3, #HS3, #H3s⟩⟩,
    #Hpb, -⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  ihave ⟨-, #Hsf⟩ := txnSz_fresh_split l t s1 s2 s3 ps1 ps2 ps3 cached $$ F1 HS1 F2 HS2 F3 HS3 Hfr
  wp_apply (h l DFrac.discard DFrac.discard DFrac.discard DFrac.discard DFrac.discard s1 s2 s3 ps1 ps2 ps3 us b bs
      cached Hl hb) $$ [$Hpkg $F1 $HS1 $F2 $HS2 $F3 $HS3 $H1s $H2s $H3s $Hsf $HU $HUs $Hb $Hcap]
    as %b' ⟨-, -, -, -, -, -, -, -, Hb, Hcap, Hk⟩
  iapply HΦ
  iframe

theorem reqOpAp_uint_nat_of_sint (X : w64) (n : Nat) (h : sint.Z X = n) : uint.nat X = n := by word

/-- A sub-message's bound after its tag and size. -/
theorem reqOpAp_bound (bs : List w8) (num : Nat) (hn : num * 8 + 2 < 128) (S U : Nat) (k : w64)
    (hk : sint.Z k = S) (hb : bs.length + (msgLen S + U) < 2 ^ 48) :
    (bs ++ Wire.tag num 2 ++ varintEnc (uint.nat k)).length + S < 2 ^ 48 := by
  rw [reqOpAp_uint_nat_of_sint _ _ hk]
  have := Wire.tag_length_small num 2 hn
  simp only [List.length_append, this]
  unfold msgLen varintSize at hb
  omega

theorem reqOpAp_flatMap_take_succ {α : Type} (f : α → List w8) (xs : List α) (j : Nat) (x : α)
    (hx : xs[j]? = some x) : (xs.take (j + 1)).flatMap f = (xs.take j).flatMap f ++ f x := by
  rw [List.take_add_one, hx]
  simp

theorem reqOpAp_flatMap_len_cmp (xs : List CmpC) (j : Nat) :
    ((xs.take j).flatMap (cmpRec 1)).length = ((xs.take j).map fun c => msgLen (cmpSize c)).sum := by
  rw [List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro c _
  exact cmpRec_length 1 (by decide) c

theorem reqOpAp_flatMap_len_ops (num : Nat) (h : num * 8 + 2 < 128) (xs : List ReqOpC) (j : Nat) :
    ((xs.take j).flatMap (reqOpRec num)).length = ((xs.take j).map fun c => msgLen (reqOpSize c)).sum := by
  rw [List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro c _
  exact reqOpRec_length num h c

/-! ## `RequestOp` below `N + 1`, over `TxnRequest`'s below `N` -/

set_option maxHeartbeats 400000000 in
theorem reqOpAppend_step
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_RangeSize : RangeRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_PutSize : PutRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_DelRangeSize : DeleteRangeRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_TxnSize : TxnRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_RangeAppend : RangeRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_PutAppend : PutRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_DelRangeAppend : DeleteRangeRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (N : Nat) (IH : ∀ t : TxnReqC, txnReqSize t < N → txnReqAppendT (GF := GF) (hG := hG) t) :
    ∀ c : ReqOpC, reqOpSize c < N + 1 → reqOpAppendT (GF := GF) (hG := hG) c := by
  intro c hN l dq du iv us b bs cached Hl hbnd
  rcases c with ⟨o, u⟩
  wp_start as ⟨HR, #HO, #Hmf, HU, HUs, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  -- the member: the type switch, joined
  wp_join iprop(∃ bc : GoSlice, "b" ∷ b_ptr ↦ bc ∗ "Hb" ∷ bc ↦* (bs ++ reqOpUEnc o) ∗
      "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hkp" ∷ sliceKeep w8 b bc ∗ "m" ∷ m_ptr ↦ l ∗
      "cached" ∷ (∃ cv : Bool, cached_ptr ↦ cv) ∗
      "HR" ∷ l.[etcdserverpb.RequestOp, go!"Request"] ↦{dq} iv) at next
    with [b m cached HR Hb Hcap Hkp] as ⟨%bc, b, Hb, Hcap, Hkp, m, cached, HR⟩
  rcases o with _ | (r | r | r | t)
  · simp only [reqOpURo]
    icases HO with %hiv
    subst hiv
    wp_auto
    first | wp_join_done | skip
    ihave cached : (∃ cv : Bool, cached_ptr ↦ cv) $$ [cached]
    · iexists _; iexact cached
    iexists _
    try simp only [reqOpUEnc, List.append_nil]
    iframe
    try iexact Hkp
  · simp only [reqOpURo]
    icases HO with ⟨%w, %q, %hiv, #HW, #HQ⟩
    rcases hiv with ⟨hiv, hw⟩
    ihave #Hqg := reqOpSz_get_range iv r w q hiv cached $$ HW Hmf
    ihave #Hqf := guardF_ite cached (rangeReqSize r) (rangeReqFresh q r) $$ Hqg
    subst hiv
    have hsz : rangeReqSize r < 2 ^ 48 := by
      have := msgLen_gt (rangeReqSize r); simp only [reqOpSize, msgLen] at hbnd ⊢; omega
    wp_auto
    simp only [decide_eq_false hw]
    wp_auto
    wp_apply (wp_RangeSize q r cached (cached && decide (rangeReqSize r < 2 ^ 63))) $$ [$Hpkg $HQ $Hqf] as %k ⟨%Hk, -⟩
    have hk : sint.Z k = rangeReqSize r := Hk (by cases cached <;> simp <;> omega) (by omega)
    try wp_auto
    wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hkp $Hk1']
    wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hkp $Hk1']
    ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
    try wp_auto
    wp_apply (rangeReqAppendRo wp_RangeAppend q r b2 _ cached) $$ [$HQ $Hb $Hcap] as %b3 ⟨Hb, Hcap, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hkp $Hk1']
    ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
    try wp_auto
    have hlen : (rangeReqEnc r).length = rangeReqSize r := rangeReqEnc_length _
    simp only [List.length_append, hlen] at Hb2l Hb3l
    wp_if_destruct
    rotate_left
    · (exfalso; (clear_props_except [Hwf, hsz, hk, hlen, Hb2l, Hb3l, Hif]; word))
    all_goals (try wp_auto)
    first | wp_join_done | skip
    ihave cached : (∃ cv : Bool, cached_ptr ↦ cv) $$ [cached]
    · iexists _; iexact cached
    iexists _
    rw [reqOpAp_uint_nat_of_sint _ _ hk]
    simp only [reqOpUEnc, msgRec, List.append_assoc]
    iframe
  · simp only [reqOpURo]
    icases HO with ⟨%w, %q, %hiv, #HW, #HQ⟩
    rcases hiv with ⟨hiv, hw⟩
    ihave #Hqg := reqOpSz_get_put iv r w q hiv cached $$ HW Hmf
    ihave #Hqf := guardF_ite cached (putReqSize r) (putReqFresh q r) $$ Hqg
    subst hiv
    have hsz : putReqSize r < 2 ^ 48 := by
      have := msgLen_gt (putReqSize r); simp only [reqOpSize, msgLen] at hbnd ⊢; omega
    wp_auto
    simp only [decide_eq_false hw]
    wp_auto
    wp_apply (wp_PutSize q r cached (cached && decide (putReqSize r < 2 ^ 63))) $$ [$Hpkg $HQ $Hqf] as %k ⟨%Hk, -⟩
    have hk : sint.Z k = putReqSize r := Hk (by cases cached <;> simp <;> omega) (by omega)
    try wp_auto
    wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hkp $Hk1']
    wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hkp $Hk1']
    ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
    try wp_auto
    wp_apply (putReqAppendRo wp_PutAppend q r b2 _ cached) $$ [$HQ $Hb $Hcap] as %b3 ⟨Hb, Hcap, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hkp $Hk1']
    ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
    try wp_auto
    have hlen : (putReqEnc r).length = putReqSize r := putReqEnc_length _
    simp only [List.length_append, hlen] at Hb2l Hb3l
    wp_if_destruct
    rotate_left
    · (exfalso; (clear_props_except [Hwf, hsz, hk, hlen, Hb2l, Hb3l, Hif]; word))
    all_goals (try wp_auto)
    first | wp_join_done | skip
    ihave cached : (∃ cv : Bool, cached_ptr ↦ cv) $$ [cached]
    · iexists _; iexact cached
    iexists _
    rw [reqOpAp_uint_nat_of_sint _ _ hk]
    simp only [reqOpUEnc, msgRec, List.append_assoc]
    iframe
  · simp only [reqOpURo]
    icases HO with ⟨%w, %q, %hiv, #HW, #HQ⟩
    rcases hiv with ⟨hiv, hw⟩
    ihave #Hqg := reqOpSz_get_delRange iv r w q hiv cached $$ HW Hmf
    ihave #Hqf := guardF_ite cached (delRangeReqSize r) (delRangeReqFresh q r) $$ Hqg
    subst hiv
    have hsz : delRangeReqSize r < 2 ^ 48 := by
      have := msgLen_gt (delRangeReqSize r); simp only [reqOpSize, msgLen] at hbnd ⊢; omega
    wp_auto
    simp only [decide_eq_false hw]
    wp_auto
    wp_apply (wp_DelRangeSize q r cached (cached && decide (delRangeReqSize r < 2 ^ 63))) $$ [$Hpkg $HQ $Hqf] as %k ⟨%Hk, -⟩
    have hk : sint.Z k = delRangeReqSize r := Hk (by cases cached <;> simp <;> omega) (by omega)
    try wp_auto
    wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hkp $Hk1']
    wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hkp $Hk1']
    ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
    try wp_auto
    wp_apply (delRangeReqAppendRo wp_DelRangeAppend q r b2 _ cached) $$ [$HQ $Hb $Hcap] as %b3 ⟨Hb, Hcap, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hkp $Hk1']
    ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
    try wp_auto
    have hlen : (delRangeReqEnc r).length = delRangeReqSize r := delRangeReqEnc_length _
    simp only [List.length_append, hlen] at Hb2l Hb3l
    wp_if_destruct
    rotate_left
    · (exfalso; (clear_props_except [Hwf, hsz, hk, hlen, Hb2l, Hb3l, Hif]; word))
    all_goals (try wp_auto)
    first | wp_join_done | skip
    ihave cached : (∃ cv : Bool, cached_ptr ↦ cv) $$ [cached]
    · iexists _; iexact cached
    iexists _
    rw [reqOpAp_uint_nat_of_sint _ _ hk]
    simp only [reqOpUEnc, msgRec, List.append_assoc]
    iframe
  · simp only [reqOpURo]
    icases HO with ⟨%w, %q, %hiv, #HW, #HQ⟩
    rcases hiv with ⟨hiv, hw⟩
    ihave #Hqf := reqOpSz_get_txn iv t w q hiv cached $$ HW Hmf
    subst hiv
    have hsz : txnReqSize t < 2 ^ 48 := by
      have := msgLen_gt (txnReqSize t); simp only [reqOpSize, msgLen] at hbnd ⊢; omega
    have hlt : txnReqSize t < N := by
      have := msgLen_gt (txnReqSize t); simp only [reqOpSize] at hN; omega
    wp_auto
    simp only [decide_eq_false hw]
    wp_auto
    wp_apply (wp_TxnSize q t cached cached (fun h => h)) $$ [$Hpkg $HQ $Hqf] as %k ⟨%Hk, -⟩
    have hk : sint.Z k = txnReqSize t := Hk (by omega)
    try wp_auto
    wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hkp $Hk1']
    wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hkp $Hk1']
    ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
    try wp_auto
    wp_apply (txnReqAppendRo_of t (IH t hlt) q b2 _ cached (reqOpAp_bound bs 4 (by decide) _ u.length k hk (by simpa only [reqOpSize] using hbnd))) $$ [$Hpkg $HQ $Hqf $Hb $Hcap] as %b3 ⟨Hb, Hcap, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hkp $Hk1']
    ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
    try wp_auto
    have hlen : (txnReqEnc t).length = txnReqSize t := txnReqEnc_length _
    simp only [List.length_append, hlen] at Hb2l Hb3l
    wp_if_destruct
    rotate_left
    · (exfalso; (clear_props_except [Hwf, hsz, Hk, hk, hlen, Hb2l, Hb3l, Hif]; word))
    all_goals (try wp_auto)
    first | wp_join_done | skip
    ihave cached : (∃ cv : Bool, cached_ptr ↦ cv) $$ [cached]
    · iexists _; iexact cached
    iexists _
    rw [reqOpAp_uint_nat_of_sint _ _ hk]
    simp only [reqOpUEnc, msgRec, List.append_assoc]
    iframe
  -- the unknown fields, then the result
  try wp_auto
  wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs, Hk1'⟩
  ihave Hkp := sliceKeep_trans b _ b7 Hwf.1 $$ [$Hkp $Hk1']
  try wp_auto
  iapply HΦ
  rw [reqOpEnc_unfold]
  simp only [List.append_assoc]
  iframe

/-- An element's bound in a loop: the bytes so far and its record within the whole encoding. -/
theorem txnAp_bnd {α : Type} (bs A : List w8) (xs : List α) (R : α → List w8) (g : α → Nat)
    (hR : ∀ x, (R x).length = g x) (j : Nat) (x : α) (hx : xs[j]? = some x) (T : Nat)
    (hA : A.length + (xs.map g).sum ≤ T) (hb : bs.length + T < 2 ^ 48) :
    (bs ++ A ++ (xs.take j).flatMap R).length + (g x + 0) < 2 ^ 48 := by
  have e1 : ((xs.take j).flatMap R).length = ((xs.take j).map g).sum := by
    rw [List.length_flatMap]; congr 1; exact List.map_congr_left (fun y _ => hR y)
  have e2 := txnSz_sum_take_succ g xs j x hx
  have e3 := txnSz_sum_take_le g xs (j + 1)
  simp only [List.length_append, e1]
  omega

theorem txnAp_hA1 (t : TxnReqC) :
    ([] : List w8).length + (t.compare.map fun c => msgLen (cmpSize c)).sum ≤ txnReqSize t := by
  rw [txnReqSize_eq]; simp only [List.length_nil]; omega

theorem txnAp_hA2 (t : TxnReqC) :
    (t.compare.flatMap (cmpRec 1)).length + (t.success.map fun c => msgLen (reqOpSize c)).sum ≤
      txnReqSize t := by
  have := reqOpAp_flatMap_len_cmp t.compare t.compare.length
  rw [List.take_length] at this
  rw [this, txnReqSize_eq, reqOpsSize_eq]; omega

theorem txnAp_hA3 (t : TxnReqC) :
    (t.compare.flatMap (cmpRec 1) ++ t.success.flatMap (reqOpRec 2)).length +
      (t.failure.map fun c => msgLen (reqOpSize c)).sum ≤ txnReqSize t := by
  have h1 := reqOpAp_flatMap_len_cmp t.compare t.compare.length
  have h2 := reqOpAp_flatMap_len_ops 2 (by decide) t.success t.success.length
  rw [List.take_length] at h1 h2
  rw [List.length_append, h1, h2, txnReqSize_eq, reqOpsSize_eq, reqOpsSize_eq]; omega

/-! ## `TxnRequest` below `N + 1`, over `RequestOp`'s below `N` -/

set_option maxHeartbeats 400000000 in
theorem txnReqAppend_step
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_CmpSize : Compare.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_ReqOpSize : RequestOp.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_CmpAppend : Compare.PbModelAppend.spec (GF := GF) (hG := hG))
    (N : Nat) (IH : ∀ c : ReqOpC, reqOpSize c < N → reqOpAppendT (GF := GF) (hG := hG) c) :
    ∀ t : TxnReqC, txnReqSize t < N + 1 → txnReqAppendT (GF := GF) (hG := hG) t := by
  intro t hN l dq d1 d2 d3 du s1 s2 s3 ps1 ps2 ps3 us b bs cached Hl hbnd
  wp_start as ⟨F1, HS1, F2, HS2, F3, HS3, #H1s, #H2s0, #H3s0, #Hsf, HU, HUs, Hb, Hcap⟩
  ihave #H2s := reqOpsRoC_to ps2 t.success $$ H2s0
  ihave #H3s := reqOpsRoC_to ps3 t.failure $$ H3s0
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
  ihave %Hsl1 := ownSlice_len _ _ _ $$ HS1
  ihave %Hsl2 := ownSlice_len _ _ _ $$ HS2
  ihave %Hsl3 := ownSlice_len _ _ _ $$ HS3
  ihave %Hll1 := BigSepL2.bigSepL2_length $$ H1s
  ihave %Hll2 := BigSepL2.bigSepL2_length $$ H2s
  ihave %Hll3 := BigSepL2.bigSepL2_length $$ H3s
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  -- `Compare`
  all_goals
    ihave HI : (∃ (j : Nat) (bc : GoSlice) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "b" ∷ b_ptr ↦ bc ∗
        "e" ∷ e_ptr ↦ ev ∗ "HS1" ∷ s1 ↦*{d1} ps1 ∗ "%Hj" ∷ ⌜j ≤ t.compare.length⌝ ∗
        "Hb" ∷ bc ↦* (bs ++ ([] : List w8) ++ (t.compare.take j).flatMap (cmpRec 1)) ∗
        "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hkp" ∷ sliceKeep w8 b bc : IProp GF)
        $$ [i b e HS1 Hb Hcap Hkp]
    · iexists 0, _, _
      simp only [List.take_zero, List.flatMap_nil, List.append_nil, List.nil_append, List.append_assoc]
      iframe
      first
        | (ipureintro; omega)
        | (isplitr
           · ipureintro; omega
           iexact Hkp)
    wp_for HI
    by_cases hj : j < t.compare.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j s1.len Hsl1.2 (by omega)
      try simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨p, hp⟩ : ∃ p, ps1[j]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨en, hen⟩ : ∃ en, t.compare[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => cmpRoC (GF := GF) a b) hp hen $$ H1s
      ihave #Hxg := txnSz_sub_cmp ps1 ps2 ps3 t j p en hp hen cached $$ Hsf
      ihave #Hxf := guardF_ite cached (cmpSize en) (cmpFresh p en) $$ Hxg
      have hX := txnAp_bnd bs ([] : List w8) t.compare (cmpRec 1) (fun c => msgLen (cmpSize c)) (fun x => cmpRec_length 1 (by decide) x) j en hen (txnReqSize t) (txnAp_hA1 t) hbnd
      have hsz : cmpSize en < 2 ^ 48 := by have := msgLen_gt (cmpSize en); (try simp only at hX); omega

      wp_apply (wp_load_slice_index (V := Loc) s1 (sint.Z (W64 (j : Int))) ps1 d1 p h0) $$ [HS1] as HS1
      · iframe; ipureintro; rw [hsj]; exact hp
      try wp_auto
      wp_apply (wp_CmpSize p en cached (cached && decide (cmpSize en < 2 ^ 63))) $$ [$Hpkg $Hx $Hxf] as %kw ⟨%Hkw, -⟩
      have hkw : sint.Z kw = cmpSize en := Hkw (by cases cached <;> simp <;> omega) (by omega)
      try wp_auto
      wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
      ihave Hkp := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hkp $Hk1]
      wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
      ihave Hkp := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hkp $Hk1]
      ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      wp_apply (cmpAppendRo wp_CmpAppend p en b2 _ cached) $$ [$Hx $Hb $Hcap] as %b3 ⟨Hb, Hcap, Hk1⟩
      ihave Hkp := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hkp $Hk1]
      ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      have hlen : (cmpEnc en).length = cmpSize en := cmpEnc_length _
      simp only [List.length_append, hlen] at Hb2l Hb3l
      wp_if_destruct
      rotate_left
      · (exfalso; (clear_props_except [Hwf, Hsl2, Hsl3, Hll2, Hll3, hc, h0, hsz, hkw, hlen, Hb2l, Hb3l, Hif]; word))
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, p
      rw [hw]
      rw [reqOpAp_flatMap_take_succ _ _ j en hen, reqOpAp_uint_nat_of_sint _ _ hkw]
      simp only [cmpRec, msgRec, List.append_assoc]
      iframe
      ipureintro; exact hj
    have hc := rangeIdx_end j s1.len Hsl1.2 (by omega) (by omega)
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
    try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
    have hjl : j = t.compare.length := by omega
    subst hjl
    rw [List.take_length]
    iclear i e
    try wp_auto
  -- `Success`
  all_goals
    ihave HI : (∃ (j : Nat) (bc : GoSlice) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "b" ∷ b_ptr ↦ bc ∗
        "e" ∷ e_ptr ↦ ev ∗ "HS2" ∷ s2 ↦*{d2} ps2 ∗ "%Hj" ∷ ⌜j ≤ t.success.length⌝ ∗
        "Hb" ∷ bc ↦* (bs ++ (t.compare.flatMap (cmpRec 1)) ++ (t.success.take j).flatMap (reqOpRec 2)) ∗
        "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hkp" ∷ sliceKeep w8 b bc : IProp GF)
        $$ [i b e HS2 Hb Hcap Hkp]
    · iexists 0, _, _
      simp only [List.take_zero, List.flatMap_nil, List.append_nil, List.nil_append, List.append_assoc]
      iframe
      first
        | (ipureintro; omega)
        | (isplitr
           · ipureintro; omega
           iexact Hkp)
    wp_for HI
    by_cases hj : j < t.success.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j s2.len Hsl2.2 (by omega)
      try simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨p, hp⟩ : ∃ p, ps2[j]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨en, hen⟩ : ∃ en, t.success[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => reqOpRoC (GF := GF) a b) hp hen $$ H2s
      ihave #Hxf := txnSz_sub_succ ps1 ps2 ps3 t j p en hp hen cached $$ Hsf
      have hX := txnAp_bnd bs (t.compare.flatMap (cmpRec 1)) t.success (reqOpRec 2) (fun c => msgLen (reqOpSize c)) (fun x => reqOpRec_length 2 (by decide) x) j en hen (txnReqSize t) (txnAp_hA2 t) hbnd
      have hsz : reqOpSize en < 2 ^ 48 := by have := msgLen_gt (reqOpSize en); (try simp only at hX); omega
      have hlt : reqOpSize en < N := txnSz_elem_lt t.success j en hen (txnReqSize t) N (by rw [txnReqSize_eq]; omega) hN
      wp_apply (wp_load_slice_index (V := Loc) s2 (sint.Z (W64 (j : Int))) ps2 d2 p h0) $$ [HS2] as HS2
      · iframe; ipureintro; rw [hsj]; exact hp
      try wp_auto
      wp_apply (wp_ReqOpSize p en cached cached (fun h => h)) $$ [$Hpkg $Hx $Hxf] as %kw ⟨%Hkw, -⟩
      have hkw : sint.Z kw = reqOpSize en := Hkw (by omega)
      try wp_auto
      wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
      ihave Hkp := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hkp $Hk1]
      wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
      ihave Hkp := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hkp $Hk1]
      ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      wp_apply (reqOpAppendRo_of en (IH en hlt) p b2 _ cached (reqOpAp_bound _ 2 (by decide) _ 0 kw hkw hX)) $$ [$Hpkg $Hx $Hxf $Hb $Hcap] as %b3 ⟨Hb, Hcap, Hk1⟩
      ihave Hkp := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hkp $Hk1]
      ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      have hlen : (reqOpEnc en).length = reqOpSize en := reqOpEnc_length _
      simp only [List.length_append, hlen] at Hb2l Hb3l
      wp_if_destruct
      rotate_left
      · (exfalso; (clear_props_except [Hwf, Hsl1, Hsl3, Hll1, Hll3, hc, h0, hsz, Hkw, hkw, hlen, Hb2l, Hb3l, Hif]; word))
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, p
      rw [hw]
      rw [reqOpAp_flatMap_take_succ _ _ j en hen, reqOpAp_uint_nat_of_sint _ _ hkw]
      simp only [reqOpRec, msgRec, List.append_assoc]
      iframe
      ipureintro; exact hj
    have hc := rangeIdx_end j s2.len Hsl2.2 (by omega) (by omega)
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
    try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
    have hjl : j = t.success.length := by omega
    subst hjl
    rw [List.take_length]
    iclear i e
    try wp_auto
  -- `Failure`
  all_goals
    ihave HI : (∃ (j : Nat) (bc : GoSlice) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "b" ∷ b_ptr ↦ bc ∗
        "e" ∷ e_ptr ↦ ev ∗ "HS3" ∷ s3 ↦*{d3} ps3 ∗ "%Hj" ∷ ⌜j ≤ t.failure.length⌝ ∗
        "Hb" ∷ bc ↦* (bs ++ (t.compare.flatMap (cmpRec 1) ++ t.success.flatMap (reqOpRec 2)) ++ (t.failure.take j).flatMap (reqOpRec 3)) ∗
        "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hkp" ∷ sliceKeep w8 b bc : IProp GF)
        $$ [i b e HS3 Hb Hcap Hkp]
    · iexists 0, _, _
      simp only [List.take_zero, List.flatMap_nil, List.append_nil, List.nil_append, List.append_assoc]
      iframe
      first
        | (ipureintro; omega)
        | (isplitr
           · ipureintro; omega
           iexact Hkp)
    wp_for HI
    by_cases hj : j < t.failure.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j s3.len Hsl3.2 (by omega)
      try simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨p, hp⟩ : ∃ p, ps3[j]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨en, hen⟩ : ∃ en, t.failure[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => reqOpRoC (GF := GF) a b) hp hen $$ H3s
      ihave #Hxf := txnSz_sub_fail ps1 ps2 ps3 t j p en hp hen cached $$ Hsf
      have hX := txnAp_bnd bs (t.compare.flatMap (cmpRec 1) ++ t.success.flatMap (reqOpRec 2)) t.failure (reqOpRec 3) (fun c => msgLen (reqOpSize c)) (fun x => reqOpRec_length 3 (by decide) x) j en hen (txnReqSize t) (txnAp_hA3 t) hbnd
      have hsz : reqOpSize en < 2 ^ 48 := by have := msgLen_gt (reqOpSize en); (try simp only at hX); omega
      have hlt : reqOpSize en < N := txnSz_elem_lt t.failure j en hen (txnReqSize t) N (by rw [txnReqSize_eq]; omega) hN
      wp_apply (wp_load_slice_index (V := Loc) s3 (sint.Z (W64 (j : Int))) ps3 d3 p h0) $$ [HS3] as HS3
      · iframe; ipureintro; rw [hsj]; exact hp
      try wp_auto
      wp_apply (wp_ReqOpSize p en cached cached (fun h => h)) $$ [$Hpkg $Hx $Hxf] as %kw ⟨%Hkw, -⟩
      have hkw : sint.Z kw = reqOpSize en := Hkw (by omega)
      try wp_auto
      wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
      ihave Hkp := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hkp $Hk1]
      wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
      ihave Hkp := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hkp $Hk1]
      ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      wp_apply (reqOpAppendRo_of en (IH en hlt) p b2 _ cached (reqOpAp_bound _ 3 (by decide) _ 0 kw hkw hX)) $$ [$Hpkg $Hx $Hxf $Hb $Hcap] as %b3 ⟨Hb, Hcap, Hk1⟩
      ihave Hkp := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hkp $Hk1]
      ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      have hlen : (reqOpEnc en).length = reqOpSize en := reqOpEnc_length _
      simp only [List.length_append, hlen] at Hb2l Hb3l
      wp_if_destruct
      rotate_left
      · (exfalso; (clear_props_except [Hwf, Hsl1, Hsl2, Hll1, Hll2, hc, h0, hsz, Hkw, hkw, hlen, Hb2l, Hb3l, Hif]; word))
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, p
      rw [hw]
      rw [reqOpAp_flatMap_take_succ _ _ j en hen, reqOpAp_uint_nat_of_sint _ _ hkw]
      simp only [reqOpRec, msgRec, List.append_assoc]
      iframe
      ipureintro; exact hj
    have hc := rangeIdx_end j s3.len Hsl3.2 (by omega) (by omega)
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
    try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
    have hjl : j = t.failure.length := by omega
    subst hjl
    rw [List.take_length]
    iclear i e
    try wp_auto
  -- the unknown fields, then the result
  all_goals
    wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b7 Hwf.1 $$ [$Hkp $Hk1']
    try wp_auto
    iapply HΦ
    rw [txnReqEnc_unfold]
    simp only [List.append_assoc]
    iframe

/-! ## At every size (`specExact`): the same paths, a sub-message's size known only once compared with what was appended -/

/-- `RequestOp.PbModelAppend.specExact` at one content. -/
abbrev reqOpAppendX (c : ReqOpC) : Prop :=
  ∀ (l : Loc) (dq du : DFrac) (iv : GoInterface) (us : GoSlice) (b : GoSlice) (bs : List w8) (cached : Bool),
  l ≠ null →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[etcdserverpb.RequestOp, go!"Request"] ↦{dq} iv ∗ reqOpURo iv c.req ∗
      (if cached then reqOpUFresh iv c.req else True) ∗
      l.[etcdserverpb.RequestOp, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.RequestOp.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
      l.[etcdserverpb.RequestOp, go!"Request"] ↦{dq} iv ∗
      l.[etcdserverpb.RequestOp, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      (⌜err = GoInterface.nil⌝ -∗ b' ↦* (bs ++ reqOpEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1)) }}

/-- `TxnRequest.PbModelAppend.specExact` at one content. -/
abbrev txnReqAppendX (t : TxnReqC) : Prop :=
  ∀ (l : Loc) (dq d1 d2 d3 du : DFrac) (s1 s2 s3 : GoSlice) (ps1 ps2 ps3 : List Loc) (us : GoSlice)
    (b : GoSlice) (bs : List w8) (cached : Bool),
  l ≠ null →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[etcdserverpb.TxnRequest, go!"Compare"] ↦{dq} s1 ∗ s1 ↦*{d1} ps1 ∗
      l.[etcdserverpb.TxnRequest, go!"Success"] ↦{dq} s2 ∗ s2 ↦*{d2} ps2 ∗
      l.[etcdserverpb.TxnRequest, go!"Failure"] ↦{dq} s3 ∗ s3 ↦*{d3} ps3 ∗
      ([∗list] q;e ∈ ps1;t.compare, cmpRoC q e) ∗ reqOpsRoC ps2 t.success ∗ reqOpsRoC ps3 t.failure ∗
      (if cached then txnReqSubFresh ps1 ps2 ps3 t else True) ∗
      l.[etcdserverpb.TxnRequest, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} t.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.TxnRequest.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
      l.[etcdserverpb.TxnRequest, go!"Compare"] ↦{dq} s1 ∗ s1 ↦*{d1} ps1 ∗
      l.[etcdserverpb.TxnRequest, go!"Success"] ↦{dq} s2 ∗ s2 ↦*{d2} ps2 ∗
      l.[etcdserverpb.TxnRequest, go!"Failure"] ↦{dq} s3 ∗ s3 ↦*{d3} ps3 ∗
      l.[etcdserverpb.TxnRequest, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} t.uf ∗
      (⌜err = GoInterface.nil⌝ -∗ b' ↦* (bs ++ txnReqEnc t) ∗ ownSliceCap w8 b' (DFrac.own 1)) }}

/-- A frozen `RequestOp` appended (under its witness when cached), at every size. -/
abbrev reqOpAppendRoX (c : ReqOpC) : Prop :=
  ∀ (l : Loc) (b : GoSlice) (bs : List w8) (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ reqOpRoC (GF := GF) l c ∗
      (if cached then reqOpFresh l c else True) ∗ b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.RequestOp.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
      (⌜err = GoInterface.nil⌝ -∗ b' ↦* (bs ++ reqOpEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1)) }}

/-- A frozen `TxnRequest` appended (under its witness when cached), at every size. -/
abbrev txnReqAppendRoX (t : TxnReqC) : Prop :=
  ∀ (l : Loc) (b : GoSlice) (bs : List w8) (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ txnReqRoC (GF := GF) l t ∗
      (if cached then txnReqFresh l t else True) ∗ b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.TxnRequest.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
      (⌜err = GoInterface.nil⌝ -∗ b' ↦* (bs ++ txnReqEnc t) ∗ ownSliceCap w8 b' (DFrac.own 1)) }}

theorem reqOpAppendRoX_of (c : ReqOpC) (h : reqOpAppendX (GF := GF) (hG := hG) c) :
    reqOpAppendRoX (GF := GF) (hG := hG) c := by
  intro l b bs cached
  wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
  rw [reqOpRoC_eq]
  iunfold reqOpSubs at Hro
  icases Hro with ⟨%Hl, ⟨%iv, #HR, #HO⟩, #Hpb, -⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  ihave ⟨-, #Hmf⟩ := reqOpSz_fresh_split l c iv cached $$ HR Hfr
  wp_apply (h l DFrac.discard DFrac.discard iv us b bs cached Hl) $$ [$Hpkg $HR $HO $Hmf $HU $HUs $Hb $Hcap]
    as %b' %err ⟨-, -, -, Hr⟩
  iapply HΦ
  iexact Hr

theorem txnReqAppendRoX_of (t : TxnReqC) (h : txnReqAppendX (GF := GF) (hG := hG) t) :
    txnReqAppendRoX (GF := GF) (hG := hG) t := by
  intro l b bs cached
  wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
  rw [txnReqRoC_eq]
  iunfold txnReqSubs at Hro
  icases Hro with ⟨%Hl, ⟨⟨%s1, %ps1, #F1, #HS1, #H1s⟩, ⟨%s2, %ps2, #F2, #HS2, #H2s⟩, ⟨%s3, %ps3, #F3, #HS3, #H3s⟩⟩,
    #Hpb, -⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  ihave ⟨-, #Hsf⟩ := txnSz_fresh_split l t s1 s2 s3 ps1 ps2 ps3 cached $$ F1 HS1 F2 HS2 F3 HS3 Hfr
  wp_apply (h l DFrac.discard DFrac.discard DFrac.discard DFrac.discard DFrac.discard s1 s2 s3 ps1 ps2 ps3 us b bs
      cached Hl) $$ [$Hpkg $F1 $HS1 $F2 $HS2 $F3 $HS3 $H1s $H2s $H3s $Hsf $HU $HUs $Hb $Hcap]
    as %b' %err ⟨-, -, -, -, -, -, -, -, Hr⟩
  iapply HΦ
  iexact Hr


set_option maxHeartbeats 400000000 in
theorem reqOpAppendX_step
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_RangeSize : RangeRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_PutSize : PutRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_DelRangeSize : DeleteRangeRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_TxnSize : TxnRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_RangeAppend : RangeRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_PutAppend : PutRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_DelRangeAppend : DeleteRangeRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (N : Nat) (IH : ∀ t : TxnReqC, txnReqSize t < N → txnReqAppendX (GF := GF) (hG := hG) t) :
    ∀ c : ReqOpC, reqOpSize c < N + 1 → reqOpAppendX (GF := GF) (hG := hG) c := by
  intro c hN l dq du iv us b bs cached Hl
  rcases c with ⟨o, u⟩
  wp_start as ⟨HR, #HO, #Hmf, HU, HUs, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  -- the member: the type switch
  rcases o with _ | (r | r | r | t)
  · simp only [reqOpURo]
    icases HO with %hiv
    subst hiv
    wp_auto
    try wp_auto
    wp_apply wp_slice_append $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs⟩
    try wp_auto
    iapply HΦ
    iframe HR HU HUs
    iintro -
    rw [reqOpEnc_unfold]
    simp only [reqOpUEnc, msgRec, List.append_assoc, List.append_nil, List.nil_append]
    iframe
  · simp only [reqOpURo]
    icases HO with ⟨%w, %q, %hiv, #HW, #HQ⟩
    rcases hiv with ⟨hiv, hw⟩
    ihave #Hqg := reqOpSz_get_range iv r w q hiv cached $$ HW Hmf
    ihave #Hqf := guardF_ite cached (rangeReqSize r) (rangeReqFresh q r) $$ Hqg
    subst hiv
    wp_auto
    simp only [decide_eq_false hw]
    wp_auto
    wp_apply (wp_RangeSize q r cached (cached && decide (rangeReqSize r < 2 ^ 63))) $$ [$Hpkg $HQ $Hqf] as %k ⟨-, -⟩
    obtain ⟨kv, hkv⟩ : ∃ x, x = k := ⟨_, rfl⟩
    try wp_auto
    wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
    wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
    ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
    try wp_auto
    wp_apply (rangeReqAppendRo wp_RangeAppend q r b2 _ cached) $$ [$HQ $Hb $Hcap] as %b3 ⟨Hb, Hcap, Hk1'⟩
    ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
    try wp_auto
    have hlen : (rangeReqEnc r).length = rangeReqSize r := rangeReqEnc_length _
    simp only [List.length_append, hlen] at Hb2l Hb3l
    wp_if_destruct
    rotate_left
    · wp_alloc pe as Hpe
      try wp_auto
      iapply HΦ
      iframe
      iintro %He
      simp [interface.mkOk] at He
    have hk : sint.Z kv = rangeReqSize r := by
      clear_props_except? [hkv, Hwf, hlen, Hb2l, Hb3l, Hif]; word
    all_goals (try wp_auto)
    try wp_auto
    wp_apply wp_slice_append $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs⟩
    try wp_auto
    iapply HΦ
    iframe HR HU HUs
    iintro -
    rw [reqOpEnc_unfold]
    rw [← hkv, reqOpAp_uint_nat_of_sint _ _ hk]
    simp only [reqOpUEnc, msgRec, List.append_assoc, List.append_nil, List.nil_append]
    iframe
  · simp only [reqOpURo]
    icases HO with ⟨%w, %q, %hiv, #HW, #HQ⟩
    rcases hiv with ⟨hiv, hw⟩
    ihave #Hqg := reqOpSz_get_put iv r w q hiv cached $$ HW Hmf
    ihave #Hqf := guardF_ite cached (putReqSize r) (putReqFresh q r) $$ Hqg
    subst hiv
    wp_auto
    simp only [decide_eq_false hw]
    wp_auto
    wp_apply (wp_PutSize q r cached (cached && decide (putReqSize r < 2 ^ 63))) $$ [$Hpkg $HQ $Hqf] as %k ⟨-, -⟩
    obtain ⟨kv, hkv⟩ : ∃ x, x = k := ⟨_, rfl⟩
    try wp_auto
    wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
    wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
    ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
    try wp_auto
    wp_apply (putReqAppendRo wp_PutAppend q r b2 _ cached) $$ [$HQ $Hb $Hcap] as %b3 ⟨Hb, Hcap, Hk1'⟩
    ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
    try wp_auto
    have hlen : (putReqEnc r).length = putReqSize r := putReqEnc_length _
    simp only [List.length_append, hlen] at Hb2l Hb3l
    wp_if_destruct
    rotate_left
    · wp_alloc pe as Hpe
      try wp_auto
      iapply HΦ
      iframe
      iintro %He
      simp [interface.mkOk] at He
    have hk : sint.Z kv = putReqSize r := by
      clear_props_except? [hkv, Hwf, hlen, Hb2l, Hb3l, Hif]; word
    all_goals (try wp_auto)
    try wp_auto
    wp_apply wp_slice_append $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs⟩
    try wp_auto
    iapply HΦ
    iframe HR HU HUs
    iintro -
    rw [reqOpEnc_unfold]
    rw [← hkv, reqOpAp_uint_nat_of_sint _ _ hk]
    simp only [reqOpUEnc, msgRec, List.append_assoc, List.append_nil, List.nil_append]
    iframe
  · simp only [reqOpURo]
    icases HO with ⟨%w, %q, %hiv, #HW, #HQ⟩
    rcases hiv with ⟨hiv, hw⟩
    ihave #Hqg := reqOpSz_get_delRange iv r w q hiv cached $$ HW Hmf
    ihave #Hqf := guardF_ite cached (delRangeReqSize r) (delRangeReqFresh q r) $$ Hqg
    subst hiv
    wp_auto
    simp only [decide_eq_false hw]
    wp_auto
    wp_apply (wp_DelRangeSize q r cached (cached && decide (delRangeReqSize r < 2 ^ 63))) $$ [$Hpkg $HQ $Hqf] as %k ⟨-, -⟩
    obtain ⟨kv, hkv⟩ : ∃ x, x = k := ⟨_, rfl⟩
    try wp_auto
    wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
    wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
    ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
    try wp_auto
    wp_apply (delRangeReqAppendRo wp_DelRangeAppend q r b2 _ cached) $$ [$HQ $Hb $Hcap] as %b3 ⟨Hb, Hcap, Hk1'⟩
    ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
    try wp_auto
    have hlen : (delRangeReqEnc r).length = delRangeReqSize r := delRangeReqEnc_length _
    simp only [List.length_append, hlen] at Hb2l Hb3l
    wp_if_destruct
    rotate_left
    · wp_alloc pe as Hpe
      try wp_auto
      iapply HΦ
      iframe
      iintro %He
      simp [interface.mkOk] at He
    have hk : sint.Z kv = delRangeReqSize r := by
      clear_props_except? [hkv, Hwf, hlen, Hb2l, Hb3l, Hif]; word
    all_goals (try wp_auto)
    try wp_auto
    wp_apply wp_slice_append $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs⟩
    try wp_auto
    iapply HΦ
    iframe HR HU HUs
    iintro -
    rw [reqOpEnc_unfold]
    rw [← hkv, reqOpAp_uint_nat_of_sint _ _ hk]
    simp only [reqOpUEnc, msgRec, List.append_assoc, List.append_nil, List.nil_append]
    iframe
  · simp only [reqOpURo]
    icases HO with ⟨%w, %q, %hiv, #HW, #HQ⟩
    rcases hiv with ⟨hiv, hw⟩
    ihave #Hqf := reqOpSz_get_txn iv t w q hiv cached $$ HW Hmf
    subst hiv
    have hlt : txnReqSize t < N := by
      have := msgLen_gt (txnReqSize t); simp only [reqOpSize] at hN; omega
    wp_auto
    simp only [decide_eq_false hw]
    wp_auto
    wp_apply (wp_TxnSize q t cached cached (fun h => h)) $$ [$Hpkg $HQ $Hqf] as %k ⟨-, -⟩
    obtain ⟨kv, hkv⟩ : ∃ x, x = k := ⟨_, rfl⟩
    try wp_auto
    wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
    wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
    ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
    try wp_auto
    wp_apply (txnReqAppendRoX_of t (IH t hlt) q b2 _ cached) $$ [$Hpkg $HQ $Hqf $Hb $Hcap] as %b3 %err Hr
    rcases err with i | _
    · try wp_auto
      iapply HΦ
      iframe
      iintro %He
      cases He
    ihave ⟨Hb, Hcap⟩ := Hr $$ []
    · ipureintro; rfl
    try wp_auto
    ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
    try wp_auto
    have hlen : (txnReqEnc t).length = txnReqSize t := txnReqEnc_length _
    simp only [List.length_append, hlen] at Hb2l Hb3l
    wp_if_destruct
    rotate_left
    · wp_alloc pe as Hpe
      try wp_auto
      iapply HΦ
      iframe
      iintro %He
      simp [interface.mkOk] at He
    have hk : sint.Z kv = txnReqSize t := by
      clear_props_except? [hkv, Hwf, hlen, Hb2l, Hb3l, Hif]; word
    all_goals (try wp_auto)
    try wp_auto
    wp_apply wp_slice_append $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs⟩
    try wp_auto
    iapply HΦ
    iframe HR HU HUs
    iintro -
    rw [reqOpEnc_unfold]
    rw [← hkv, reqOpAp_uint_nat_of_sint _ _ hk]
    simp only [reqOpUEnc, msgRec, List.append_assoc, List.append_nil, List.nil_append]
    iframe

set_option maxHeartbeats 400000000 in
theorem txnReqAppendX_step
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_CmpSize : Compare.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_ReqOpSize : RequestOp.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_CmpAppend : Compare.PbModelAppend.spec (GF := GF) (hG := hG))
    (N : Nat) (IH : ∀ c : ReqOpC, reqOpSize c < N → reqOpAppendX (GF := GF) (hG := hG) c) :
    ∀ t : TxnReqC, txnReqSize t < N + 1 → txnReqAppendX (GF := GF) (hG := hG) t := by
  intro t hN l dq d1 d2 d3 du s1 s2 s3 ps1 ps2 ps3 us b bs cached Hl
  wp_start as ⟨F1, HS1, F2, HS2, F3, HS3, #H1s, #H2s0, #H3s0, #Hsf, HU, HUs, Hb, Hcap⟩
  ihave #H2s := reqOpsRoC_to ps2 t.success $$ H2s0
  ihave #H3s := reqOpsRoC_to ps3 t.failure $$ H3s0
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave %Hsl1 := ownSlice_len _ _ _ $$ HS1
  ihave %Hsl2 := ownSlice_len _ _ _ $$ HS2
  ihave %Hsl3 := ownSlice_len _ _ _ $$ HS3
  ihave %Hll1 := BigSepL2.bigSepL2_length $$ H1s
  ihave %Hll2 := BigSepL2.bigSepL2_length $$ H2s
  ihave %Hll3 := BigSepL2.bigSepL2_length $$ H3s
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  -- `Compare`
  all_goals
    ihave HI : (∃ (j : Nat) (bc : GoSlice) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "b" ∷ b_ptr ↦ bc ∗
        "e" ∷ e_ptr ↦ ev ∗ "HS1" ∷ s1 ↦*{d1} ps1 ∗ "%Hj" ∷ ⌜j ≤ t.compare.length⌝ ∗
        "Hb" ∷ bc ↦* (bs ++ ([] : List w8) ++ (t.compare.take j).flatMap (cmpRec 1)) ∗
        "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) : IProp GF)
        $$ [i b e HS1 Hb Hcap]
    · iexists 0, _, _
      simp only [List.take_zero, List.flatMap_nil, List.append_nil, List.nil_append, List.append_assoc]
      iframe
      ipureintro; omega
    wp_for HI
    by_cases hj : j < t.compare.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j s1.len Hsl1.2 (by omega)
      try simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨p, hp⟩ : ∃ p, ps1[j]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨en, hen⟩ : ∃ en, t.compare[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => cmpRoC (GF := GF) a b) hp hen $$ H1s
      ihave #Hxg := txnSz_sub_cmp ps1 ps2 ps3 t j p en hp hen cached $$ Hsf
      ihave #Hxf := guardF_ite cached (cmpSize en) (cmpFresh p en) $$ Hxg

      wp_apply (wp_load_slice_index (V := Loc) s1 (sint.Z (W64 (j : Int))) ps1 d1 p h0) $$ [HS1] as HS1
      · iframe; ipureintro; rw [hsj]; exact hp
      try wp_auto
      wp_apply (wp_CmpSize p en cached (cached && decide (cmpSize en < 2 ^ 63))) $$ [$Hpkg $Hx $Hxf] as %kw ⟨-, -⟩
      obtain ⟨kv, hkv⟩ : ∃ x, x = kw := ⟨_, rfl⟩
      try wp_auto
      wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
      wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
      ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      wp_apply (cmpAppendRo wp_CmpAppend p en b2 _ cached) $$ [$Hx $Hb $Hcap] as %b3 ⟨Hb, Hcap, Hk1⟩
      ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      have hlen : (cmpEnc en).length = cmpSize en := cmpEnc_length _
      simp only [List.length_append, hlen] at Hb2l Hb3l
      wp_if_destruct
      rotate_left
      · wp_alloc pe as Hpe
        try wp_auto
        wp_for_post
        iapply HΦ
        iframe
        iintro %He
        simp [interface.mkOk] at He
      have hkw : sint.Z kv = cmpSize en := by
        clear_props_except? [hkv, Hwf, hlen, Hb2l, Hb3l, Hif]; word
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, p
      rw [hw]
      rw [reqOpAp_flatMap_take_succ _ _ j en hen, ← hkv, reqOpAp_uint_nat_of_sint _ _ hkw]
      simp only [cmpRec, msgRec, List.append_assoc]
      iframe
      ipureintro; exact hj
    have hc := rangeIdx_end j s1.len Hsl1.2 (by omega) (by omega)
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
    try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
    have hjl : j = t.compare.length := by omega
    subst hjl
    rw [List.take_length]
    iclear i e
    try wp_auto
  -- `Success`
  all_goals
    ihave HI : (∃ (j : Nat) (bc : GoSlice) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "b" ∷ b_ptr ↦ bc ∗
        "e" ∷ e_ptr ↦ ev ∗ "HS2" ∷ s2 ↦*{d2} ps2 ∗ "%Hj" ∷ ⌜j ≤ t.success.length⌝ ∗
        "Hb" ∷ bc ↦* (bs ++ (t.compare.flatMap (cmpRec 1)) ++ (t.success.take j).flatMap (reqOpRec 2)) ∗
        "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) : IProp GF)
        $$ [i b e HS2 Hb Hcap]
    · iexists 0, _, _
      simp only [List.take_zero, List.flatMap_nil, List.append_nil, List.nil_append, List.append_assoc]
      iframe
      ipureintro; omega
    wp_for HI
    by_cases hj : j < t.success.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j s2.len Hsl2.2 (by omega)
      try simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨p, hp⟩ : ∃ p, ps2[j]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨en, hen⟩ : ∃ en, t.success[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => reqOpRoC (GF := GF) a b) hp hen $$ H2s
      ihave #Hxf := txnSz_sub_succ ps1 ps2 ps3 t j p en hp hen cached $$ Hsf
      have hlt : reqOpSize en < N := txnSz_elem_lt t.success j en hen (txnReqSize t) N (by rw [txnReqSize_eq]; omega) hN
      wp_apply (wp_load_slice_index (V := Loc) s2 (sint.Z (W64 (j : Int))) ps2 d2 p h0) $$ [HS2] as HS2
      · iframe; ipureintro; rw [hsj]; exact hp
      try wp_auto
      wp_apply (wp_ReqOpSize p en cached cached (fun h => h)) $$ [$Hpkg $Hx $Hxf] as %kw ⟨-, -⟩
      obtain ⟨kv, hkv⟩ : ∃ x, x = kw := ⟨_, rfl⟩
      try wp_auto
      wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
      wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
      ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      wp_apply (reqOpAppendRoX_of en (IH en hlt) p b2 _ cached) $$ [$Hpkg $Hx $Hxf $Hb $Hcap] as %b3 %err Hr
      rcases err with i | _
      · try wp_auto
        wp_for_post
        iapply HΦ
        iframe
        iintro %He
        cases He
      ihave ⟨Hb, Hcap⟩ := Hr $$ []
      · ipureintro; rfl
      try wp_auto
      ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      have hlen : (reqOpEnc en).length = reqOpSize en := reqOpEnc_length _
      simp only [List.length_append, hlen] at Hb2l Hb3l
      wp_if_destruct
      rotate_left
      · wp_alloc pe as Hpe
        try wp_auto
        wp_for_post
        iapply HΦ
        iframe
        iintro %He
        simp [interface.mkOk] at He
      have hkw : sint.Z kv = reqOpSize en := by
        clear_props_except? [hkv, Hwf, hlen, Hb2l, Hb3l, Hif]; word
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, p
      rw [hw]
      rw [reqOpAp_flatMap_take_succ _ _ j en hen, ← hkv, reqOpAp_uint_nat_of_sint _ _ hkw]
      simp only [reqOpRec, msgRec, List.append_assoc]
      iframe
      ipureintro; exact hj
    have hc := rangeIdx_end j s2.len Hsl2.2 (by omega) (by omega)
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
    try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
    have hjl : j = t.success.length := by omega
    subst hjl
    rw [List.take_length]
    iclear i e
    try wp_auto
  -- `Failure`
  all_goals
    ihave HI : (∃ (j : Nat) (bc : GoSlice) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "b" ∷ b_ptr ↦ bc ∗
        "e" ∷ e_ptr ↦ ev ∗ "HS3" ∷ s3 ↦*{d3} ps3 ∗ "%Hj" ∷ ⌜j ≤ t.failure.length⌝ ∗
        "Hb" ∷ bc ↦* (bs ++ (t.compare.flatMap (cmpRec 1) ++ t.success.flatMap (reqOpRec 2)) ++ (t.failure.take j).flatMap (reqOpRec 3)) ∗
        "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) : IProp GF)
        $$ [i b e HS3 Hb Hcap]
    · iexists 0, _, _
      simp only [List.take_zero, List.flatMap_nil, List.append_nil, List.nil_append, List.append_assoc]
      iframe
      ipureintro; omega
    wp_for HI
    by_cases hj : j < t.failure.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j s3.len Hsl3.2 (by omega)
      try simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨p, hp⟩ : ∃ p, ps3[j]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨en, hen⟩ : ∃ en, t.failure[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => reqOpRoC (GF := GF) a b) hp hen $$ H3s
      ihave #Hxf := txnSz_sub_fail ps1 ps2 ps3 t j p en hp hen cached $$ Hsf
      have hlt : reqOpSize en < N := txnSz_elem_lt t.failure j en hen (txnReqSize t) N (by rw [txnReqSize_eq]; omega) hN
      wp_apply (wp_load_slice_index (V := Loc) s3 (sint.Z (W64 (j : Int))) ps3 d3 p h0) $$ [HS3] as HS3
      · iframe; ipureintro; rw [hsj]; exact hp
      try wp_auto
      wp_apply (wp_ReqOpSize p en cached cached (fun h => h)) $$ [$Hpkg $Hx $Hxf] as %kw ⟨-, -⟩
      obtain ⟨kv, hkv⟩ : ∃ x, x = kw := ⟨_, rfl⟩
      try wp_auto
      wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
      wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
      ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      wp_apply (reqOpAppendRoX_of en (IH en hlt) p b2 _ cached) $$ [$Hpkg $Hx $Hxf $Hb $Hcap] as %b3 %err Hr
      rcases err with i | _
      · try wp_auto
        wp_for_post
        iapply HΦ
        iframe
        iintro %He
        cases He
      ihave ⟨Hb, Hcap⟩ := Hr $$ []
      · ipureintro; rfl
      try wp_auto
      ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      have hlen : (reqOpEnc en).length = reqOpSize en := reqOpEnc_length _
      simp only [List.length_append, hlen] at Hb2l Hb3l
      wp_if_destruct
      rotate_left
      · wp_alloc pe as Hpe
        try wp_auto
        wp_for_post
        iapply HΦ
        iframe
        iintro %He
        simp [interface.mkOk] at He
      have hkw : sint.Z kv = reqOpSize en := by
        clear_props_except? [hkv, Hwf, hlen, Hb2l, Hb3l, Hif]; word
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, p
      rw [hw]
      rw [reqOpAp_flatMap_take_succ _ _ j en hen, ← hkv, reqOpAp_uint_nat_of_sint _ _ hkw]
      simp only [reqOpRec, msgRec, List.append_assoc]
      iframe
      ipureintro; exact hj
    have hc := rangeIdx_end j s3.len Hsl3.2 (by omega) (by omega)
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
    try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
    have hjl : j = t.failure.length := by omega
    subst hjl
    rw [List.take_length]
    iclear i e
    try wp_auto
  -- the unknown fields, then the result
  all_goals
    wp_apply wp_slice_append $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs⟩
    try wp_auto
    iapply HΦ
    iframe
    iintro -
    rw [txnReqEnc_unfold]
    simp only [List.append_assoc]
    iexact Hb

/-! ## The group, by induction on the size -/

section joint
variable
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_RangeSize : RangeRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_PutSize : PutRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_DelRangeSize : DeleteRangeRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_CmpSize : Compare.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_ReqOpSize : RequestOp.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_TxnSize : TxnRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_RangeAppend : RangeRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_PutAppend : PutRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_DelRangeAppend : DeleteRangeRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_CmpAppend : Compare.PbModelAppend.spec (GF := GF) (hG := hG))

include wp_AppendTag wp_AppendVarint wp_RangeSize wp_PutSize wp_DelRangeSize wp_CmpSize wp_ReqOpSize wp_TxnSize
  wp_RangeAppend wp_PutAppend wp_DelRangeAppend wp_CmpAppend in
/-- **Both triples, for contents of size below `N`** (by induction on `N`). -/
private theorem append_joint : ∀ N : Nat,
    (∀ c : ReqOpC, reqOpSize c < N → reqOpAppendT (GF := GF) (hG := hG) c) ∧
    (∀ t : TxnReqC, txnReqSize t < N → txnReqAppendT (GF := GF) (hG := hG) t)
  | 0 => ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | N + 1 =>
    ⟨reqOpAppend_step wp_AppendTag wp_AppendVarint wp_RangeSize wp_PutSize wp_DelRangeSize wp_TxnSize
        wp_RangeAppend wp_PutAppend wp_DelRangeAppend N (append_joint N).2,
     txnReqAppend_step wp_AppendTag wp_AppendVarint wp_CmpSize wp_ReqOpSize wp_CmpAppend N (append_joint N).1⟩

include wp_AppendTag wp_AppendVarint wp_RangeSize wp_PutSize wp_DelRangeSize wp_CmpSize wp_ReqOpSize wp_TxnSize
  wp_RangeAppend wp_PutAppend wp_DelRangeAppend wp_CmpAppend in
theorem RequestOp.PbModelAppend.wp_proof : RequestOp.PbModelAppend.spec (GF := GF) (hG := hG) :=
  fun l dq du iv us c b bs cached hl hb =>
    (append_joint wp_AppendTag wp_AppendVarint wp_RangeSize wp_PutSize wp_DelRangeSize wp_CmpSize wp_ReqOpSize
      wp_TxnSize wp_RangeAppend wp_PutAppend wp_DelRangeAppend wp_CmpAppend (reqOpSize c + 1)).1 c
      (Nat.lt_succ_self _) l dq du iv us b bs cached hl hb

include wp_AppendTag wp_AppendVarint wp_RangeSize wp_PutSize wp_DelRangeSize wp_CmpSize wp_ReqOpSize wp_TxnSize
  wp_RangeAppend wp_PutAppend wp_DelRangeAppend wp_CmpAppend in
theorem TxnRequest.PbModelAppend.wp_proof : TxnRequest.PbModelAppend.spec (GF := GF) (hG := hG) :=
  fun l dq d1 d2 d3 du s1 s2 s3 ps1 ps2 ps3 us t b bs cached hl hb =>
    (append_joint wp_AppendTag wp_AppendVarint wp_RangeSize wp_PutSize wp_DelRangeSize wp_CmpSize wp_ReqOpSize
      wp_TxnSize wp_RangeAppend wp_PutAppend wp_DelRangeAppend wp_CmpAppend (txnReqSize t + 1)).2 t
      (Nat.lt_succ_self _) l dq d1 d2 d3 du s1 s2 s3 ps1 ps2 ps3 us b bs cached hl hb

include wp_AppendTag wp_AppendVarint wp_RangeSize wp_PutSize wp_DelRangeSize wp_CmpSize wp_ReqOpSize wp_TxnSize
  wp_RangeAppend wp_PutAppend wp_DelRangeAppend wp_CmpAppend in
/-- **Both triples at every size, for contents of size below `N`** (by induction on `N`). -/
private theorem appendX_joint : ∀ N : Nat,
    (∀ c : ReqOpC, reqOpSize c < N → reqOpAppendX (GF := GF) (hG := hG) c) ∧
    (∀ t : TxnReqC, txnReqSize t < N → txnReqAppendX (GF := GF) (hG := hG) t)
  | 0 => ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | N + 1 =>
    ⟨reqOpAppendX_step wp_AppendTag wp_AppendVarint wp_RangeSize wp_PutSize wp_DelRangeSize wp_TxnSize
        wp_RangeAppend wp_PutAppend wp_DelRangeAppend N (appendX_joint N).2,
     txnReqAppendX_step wp_AppendTag wp_AppendVarint wp_CmpSize wp_ReqOpSize wp_CmpAppend N (appendX_joint N).1⟩

include wp_AppendTag wp_AppendVarint wp_RangeSize wp_PutSize wp_DelRangeSize wp_CmpSize wp_ReqOpSize wp_TxnSize
  wp_RangeAppend wp_PutAppend wp_DelRangeAppend wp_CmpAppend in
theorem RequestOp.PbModelAppend.wp_proofExact : RequestOp.PbModelAppend.specExact (GF := GF) (hG := hG) :=
  fun l dq du iv us c b bs cached hl =>
    (appendX_joint wp_AppendTag wp_AppendVarint wp_RangeSize wp_PutSize wp_DelRangeSize wp_CmpSize wp_ReqOpSize
      wp_TxnSize wp_RangeAppend wp_PutAppend wp_DelRangeAppend wp_CmpAppend (reqOpSize c + 1)).1 c
      (Nat.lt_succ_self _) l dq du iv us b bs cached hl

include wp_AppendTag wp_AppendVarint wp_RangeSize wp_PutSize wp_DelRangeSize wp_CmpSize wp_ReqOpSize wp_TxnSize
  wp_RangeAppend wp_PutAppend wp_DelRangeAppend wp_CmpAppend in
theorem TxnRequest.PbModelAppend.wp_proofExact : TxnRequest.PbModelAppend.specExact (GF := GF) (hG := hG) :=
  fun l dq d1 d2 d3 du s1 s2 s3 ps1 ps2 ps3 us t b bs cached hl =>
    (appendX_joint wp_AppendTag wp_AppendVarint wp_RangeSize wp_PutSize wp_DelRangeSize wp_CmpSize wp_ReqOpSize
      wp_TxnSize wp_RangeAppend wp_PutAppend wp_DelRangeAppend wp_CmpAppend (txnReqSize t + 1)).2 t
      (Nat.lt_succ_self _) l dq d1 d2 d3 du s1 s2 s3 ps1 ps2 ps3 us b bs cached hl

end joint

end proof

end EtcdGrove
end Perennial
