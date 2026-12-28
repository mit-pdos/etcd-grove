/-
The proofs of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/ResponseOp__PbModelAppend.lean` and
`TxnResponse__PbModelAppend.lean`, together (a recursive group, `etc/recursive-groups.txt`): `ResponseOp`'s
member's record (as `Compare`'s `switch`, joined) appends a transaction by `TxnResponse.PbModelAppend`, whose
header and flag (as `RangeResponse`'s, each joined) and loop append each operation by `ResponseOp.PbModelAppend`,
as the request side's (`RequestOp__PbModelAppend.lean`). Both triples for contents of
size below `N`, by induction on `N` (`append_joint`); each sub-message is frozen, appended through its frozen
object (`*AppendRo`: its fields `↦□`), its size by its own `PbModelSize(cached)` (the `PbModelSize` group's
specs, callees outside this group), under its witness when cached.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseOp__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseOp__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader__PbModelAppend
public import Net.Spec.models_lab.pbcodec.EncodeBool
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnResponseFresh
public import Net.Spec.models_lab.pbcodec.AppendTag
public import Net.Spec.models_lab.pbcodec.AppendVarint
public import Net.Proof.models_lab.pbcodec.WireDefs
public import Proof.go_etcd_io.raft.v3.PbEncLoop
public import Proof.github_com.mit_pdos.etcd_grove.OmegaOnly
public import Proof.github_com.mit_pdos.etcd_grove.ClearPropsLenient

@[expose] public section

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

theorem rangeRespAppendRo (wp_Append : RangeResponse.PbModelAppend.spec (GF := GF) (hG := hG)) (q : Loc)
    (r : RangeRespC) (b : GoSlice) (bs : List w8) (cached : Bool) (hb : bs.length + rangeRespSize r < 2 ^ 48) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ rangeRespRoC (GF := GF) q r ∗
        (if cached then rangeRespFresh q r else True) ∗ b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
      (App (App (Val (q @!! go.GoType.PointerType etcdserverpb.RangeResponse.ty @!! go!"PbModelAppend"))
        (Val #b)) (Val #cached))
    {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
        b' ↦* (bs ++ rangeRespEnc r) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }} := by
  wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
  iunfold rangeRespRoC at Hro
  icases Hro with ⟨%Hq, #Hc, #Hpb, -⟩
  iunfold rangeRespSubs at Hc
  icases Hc with ⟨%ph, %ss, %ps, #HH, #HK, #HS, #HM, #HC, #Hh, #Hks⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  ihave #Hsf : (if cached then rangeRespSubFresh ph ps r else True) $$ []
  · cases cached
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    · simp only [↓reduceIte]
      ihave #X := rangeRespFresh_subG q r ph ss ps $$ HH HK HS Hfr
      iexact X
  wp_apply (wp_Append q DFrac.discard DFrac.discard DFrac.discard ph ss ps us r b bs cached Hq hb)
    $$ [$Hpkg $HH $HK $HS $HM $HC $Hh $Hks $Hsf $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, -, -, -, -, Hb, Hcap, Hk⟩
  iapply HΦ
  iframe

theorem putRespAppendRo (wp_Append : PutResponse.PbModelAppend.spec (GF := GF) (hG := hG)) (q : Loc)
    (r : PutRespC) (b : GoSlice) (bs : List w8) (cached : Bool) (hb : bs.length + putRespSize r < 2 ^ 48) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ putRespRoC (GF := GF) q r ∗
        (if cached then putRespFresh q r else True) ∗ b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
      (App (App (Val (q @!! go.GoType.PointerType etcdserverpb.PutResponse.ty @!! go!"PbModelAppend"))
        (Val #b)) (Val #cached))
    {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
        b' ↦* (bs ++ putRespEnc r) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }} := by
  wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
  iunfold putRespRoC at Hro
  icases Hro with ⟨%Hq, #Hc, #Hpb, -⟩
  iunfold putRespSubs at Hc
  icases Hc with ⟨%ph, %pk, #HH, #HK, #Hh, #Hk⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  ihave #Hsf : (if cached then putRespSubFresh ph pk r else True) $$ []
  · cases cached
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    · simp only [↓reduceIte]
      ihave #X := putRespFresh_subG q r ph pk $$ HH HK Hfr
      iexact X
  wp_apply (wp_Append q DFrac.discard DFrac.discard ph pk us r b bs cached Hq hb)
    $$ [$Hpkg $HH $HK $Hh $Hk $Hsf $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, -, Hb, Hcap, Hk'⟩
  iapply HΦ
  iframe

theorem delRangeRespAppendRo (wp_Append : DeleteRangeResponse.PbModelAppend.spec (GF := GF) (hG := hG)) (q : Loc)
    (r : DelRangeRespC) (b : GoSlice) (bs : List w8) (cached : Bool)
    (hb : bs.length + delRangeRespSize r < 2 ^ 48) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ delRangeRespRoC (GF := GF) q r ∗
        (if cached then delRangeRespFresh q r else True) ∗ b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
      (App (App (Val (q @!! go.GoType.PointerType etcdserverpb.DeleteRangeResponse.ty @!! go!"PbModelAppend"))
        (Val #b)) (Val #cached))
    {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
        b' ↦* (bs ++ delRangeRespEnc r) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }} := by
  wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
  iunfold delRangeRespRoC at Hro
  icases Hro with ⟨%Hq, #Hc, #Hpb, -⟩
  iunfold delRangeRespSubs at Hc
  icases Hc with ⟨%ph, %ss, %ps, #HH, #HD, #HK, #HS, #Hh, #Hks⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  ihave #Hsf : (if cached then delRangeRespSubFresh ph ps r else True) $$ []
  · cases cached
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    · simp only [↓reduceIte]
      ihave #X := delRangeRespFresh_subG q r ph ss ps $$ HH HK HS Hfr
      iexact X
  wp_apply (wp_Append q DFrac.discard DFrac.discard DFrac.discard ph ss ps us r b bs cached Hq hb)
    $$ [$Hpkg $HH $HD $HK $HS $Hh $Hks $Hsf $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, -, -, -, Hb, Hcap, Hk⟩
  iapply HΦ
  iframe

/-! ## The triples, one content at a time -/

/-- `ResponseOp.PbModelAppend.spec` at one content. -/
abbrev respOpAppendT (c : RespOpC) : Prop :=
  ∀ (l : Loc) (dq du : DFrac) (iv : GoInterface) (us : GoSlice) (b : GoSlice) (bs : List w8) (cached : Bool),
  l ≠ null → bs.length + respOpSize c < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[etcdserverpb.ResponseOp, go!"Response"] ↦{dq} iv ∗ respOpURo iv c.resp ∗
      (if cached then respOpUFresh iv c.resp else True) ∗
      l.[etcdserverpb.ResponseOp, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.ResponseOp.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      l.[etcdserverpb.ResponseOp, go!"Response"] ↦{dq} iv ∗
      l.[etcdserverpb.ResponseOp, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b' ↦* (bs ++ respOpEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

/-- `TxnResponse.PbModelAppend.spec` at one content. -/
abbrev txnRespAppendT (t : TxnRespC) : Prop :=
  ∀ (l : Loc) (dq d3 du : DFrac) (ph : Loc) (s3 : GoSlice) (ps3 : List Loc) (us : GoSlice)
    (b : GoSlice) (bs : List w8) (cached : Bool),
  l ≠ null → bs.length + txnRespSize t < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[etcdserverpb.TxnResponse, go!"Header"] ↦{dq} ph ∗
      l.[etcdserverpb.TxnResponse, go!"Succeeded"] ↦{dq} t.succeeded ∗
      l.[etcdserverpb.TxnResponse, go!"Responses"] ↦{dq} s3 ∗ s3 ↦*{d3} ps3 ∗
      optHdr ph t.header ∗ respOpsRoC ps3 t.responses ∗
      (if cached then txnRespSubFresh ph ps3 t else True) ∗
      l.[etcdserverpb.TxnResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} t.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.TxnResponse.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      l.[etcdserverpb.TxnResponse, go!"Header"] ↦{dq} ph ∗
      l.[etcdserverpb.TxnResponse, go!"Succeeded"] ↦{dq} t.succeeded ∗
      l.[etcdserverpb.TxnResponse, go!"Responses"] ↦{dq} s3 ∗ s3 ↦*{d3} ps3 ∗
      l.[etcdserverpb.TxnResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} t.uf ∗
      b' ↦* (bs ++ txnRespEnc t) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

/-- A frozen `ResponseOp` appended (under its witness when cached). -/
abbrev respOpAppendRo (c : RespOpC) : Prop :=
  ∀ (l : Loc) (b : GoSlice) (bs : List w8) (cached : Bool), bs.length + respOpSize c < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ respOpRoC (GF := GF) l c ∗
      (if cached then respOpFresh l c else True) ∗ b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.ResponseOp.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      b' ↦* (bs ++ respOpEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

/-- A frozen `TxnResponse` appended (under its witness when cached). -/
abbrev txnRespAppendRo (t : TxnRespC) : Prop :=
  ∀ (l : Loc) (b : GoSlice) (bs : List w8) (cached : Bool), bs.length + txnRespSize t < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ txnRespRoC (GF := GF) l t ∗
      (if cached then txnRespFresh l t else True) ∗ b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.TxnResponse.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      b' ↦* (bs ++ txnRespEnc t) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

theorem respOpAppendRo_of (c : RespOpC) (h : respOpAppendT (GF := GF) (hG := hG) c) :
    respOpAppendRo (GF := GF) (hG := hG) c := by
  intro l b bs cached hb
  wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
  rw [respOpRoC_eq]
  iunfold respOpSubs at Hro
  icases Hro with ⟨%Hl, ⟨%iv, #HR, #HO⟩, #Hpb, -⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  ihave ⟨-, #Hmf⟩ := respOpSz_fresh_split l c iv cached $$ HR Hfr
  wp_apply (h l DFrac.discard DFrac.discard iv us b bs cached Hl hb) $$ [$Hpkg $HR $HO $Hmf $HU $HUs $Hb $Hcap]
    as %b' ⟨-, -, -, Hb, Hcap, Hk⟩
  iapply HΦ
  iframe

theorem txnRespAppendRo_of (t : TxnRespC) (h : txnRespAppendT (GF := GF) (hG := hG) t) :
    txnRespAppendRo (GF := GF) (hG := hG) t := by
  intro l b bs cached hb
  wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
  rw [txnRespRoC_eq]
  iunfold txnRespSubs at Hro
  icases Hro with ⟨%Hl, ⟨%ph, %s3, %ps3, #F1, #Hh, #F2, #F3, #HS3, #H3s⟩, #Hpb, -⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  ihave ⟨-, #Hsf⟩ := txnRespSz_fresh_split l t ph s3 ps3 cached $$ F1 F3 HS3 Hfr
  wp_apply (h l DFrac.discard DFrac.discard DFrac.discard ph s3 ps3 us b bs cached Hl hb)
      $$ [$Hpkg $F1 $F2 $F3 $HS3 $Hh $H3s $Hsf $HU $HUs $Hb $Hcap]
    as %b' ⟨-, -, -, -, -, -, Hb, Hcap, Hk⟩
  iapply HΦ
  iframe

/-- A witness guarded by a size that fits. -/
theorem respOpAp_guard (cached : Bool) (n : Nat) (P : IProp GF) (h : n < 2 ^ 63) :
    (if cached then guardF n P else True) ⊢ (if cached then P else True) := by
  cases cached
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact .rfl
  · simp only [↓reduceIte]; exact guardF_elim n P h

theorem respOpAp_uint_nat_of_sint (X : w64) (n : Nat) (h : sint.Z X = n) : uint.nat X = n := by word

/-- A sub-message's bound after its tag and size. -/
theorem respOpAp_bound (bs : List w8) (num : Nat) (hn : num * 8 + 2 < 128) (S U : Nat) (k : w64)
    (hk : sint.Z k = S) (hb : bs.length + (msgLen S + U) < 2 ^ 48) :
    (bs ++ Wire.tag num 2 ++ varintEnc (uint.nat k)).length + S < 2 ^ 48 := by
  rw [respOpAp_uint_nat_of_sint _ _ hk]
  have := Wire.tag_length_small num 2 hn
  simp only [List.length_append, this]
  unfold msgLen varintSize at hb
  omega

theorem respOpAp_flatMap_take_succ {α : Type} (f : α → List w8) (xs : List α) (j : Nat) (x : α)
    (hx : xs[j]? = some x) : (xs.take (j + 1)).flatMap f = (xs.take j).flatMap f ++ f x := by
  rw [List.take_add_one, hx]
  simp

theorem respOpAp_flatMap_len_ops (num : Nat) (h : num * 8 + 2 < 128) (xs : List RespOpC) (j : Nat) :
    ((xs.take j).flatMap (respOpRec num)).length = ((xs.take j).map fun c => msgLen (respOpSize c)).sum := by
  rw [List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro c _
  exact respOpRec_length num h c

/-! ## `ResponseOp` below `N + 1`, over `TxnResponse`'s below `N` -/

set_option maxHeartbeats 400000000 in
theorem respOpAppend_step
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_RangeSize : RangeResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_PutSize : PutResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_DelRangeSize : DeleteRangeResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_TxnSize : TxnResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_RangeAppend : RangeResponse.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_PutAppend : PutResponse.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_DelRangeAppend : DeleteRangeResponse.PbModelAppend.spec (GF := GF) (hG := hG))
    (N : Nat) (IH : ∀ t : TxnRespC, txnRespSize t < N → txnRespAppendT (GF := GF) (hG := hG) t) :
    ∀ c : RespOpC, respOpSize c < N + 1 → respOpAppendT (GF := GF) (hG := hG) c := by
  intro c hN l dq du iv us b bs cached Hl hbnd
  rcases c with ⟨o, u⟩
  wp_start as ⟨HR, #HO, #Hmf, HU, HUs, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  -- the member: the type switch, joined
  wp_join iprop(∃ bc : GoSlice, "b" ∷ b_ptr ↦ bc ∗ "Hb" ∷ bc ↦* (bs ++ respOpUEnc o) ∗
      "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hkp" ∷ sliceKeep w8 b bc ∗ "m" ∷ m_ptr ↦ l ∗
      "cached" ∷ (∃ cv : Bool, cached_ptr ↦ cv) ∗
      "HR" ∷ l.[etcdserverpb.ResponseOp, go!"Response"] ↦{dq} iv) at next
    with [b m cached HR Hb Hcap Hkp] as ⟨%bc, b, Hb, Hcap, Hkp, m, cached, HR⟩
  rcases o with _ | (r | r | r | t)
  · simp only [respOpURo]
    icases HO with %hiv
    subst hiv
    wp_auto
    first | wp_join_done | skip
    ihave cached : (∃ cv : Bool, cached_ptr ↦ cv) $$ [cached]
    · iexists _; iexact cached
    iexists _
    try simp only [respOpUEnc, List.append_nil]
    iframe
    try iexact Hkp
  · simp only [respOpURo]
    icases HO with ⟨%w, %q, %hiv, #HW, #HQ⟩
    rcases hiv with ⟨hiv, hw⟩
    ihave #Hqg := respOpSz_get_range iv r w q hiv cached $$ HW Hmf
    subst hiv
    have hsz : rangeRespSize r < 2 ^ 48 := by
      have := msgLen_gt (rangeRespSize r); simp only [respOpSize, msgLen] at hbnd ⊢; omega
    ihave #Hqf := respOpAp_guard cached (rangeRespSize r) (rangeRespFresh q r) (by omega) $$ Hqg
    wp_auto
    simp only [decide_eq_false hw]
    wp_auto
    wp_apply (wp_RangeSize q r cached cached (fun h _ => h)) $$ [$Hpkg $HQ $Hqf] as %k ⟨%Hk, -⟩
    have hk : sint.Z k = rangeRespSize r := Hk (by omega)
    try wp_auto
    wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hkp $Hk1']
    wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hkp $Hk1']
    ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
    try wp_auto
    wp_apply (rangeRespAppendRo wp_RangeAppend q r b2 _ cached
        (respOpAp_bound bs 1 (by decide) _ u.length k hk (by simpa only [respOpSize] using hbnd)))
      $$ [$Hpkg $HQ $Hqf $Hb $Hcap] as %b3 ⟨Hb, Hcap, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hkp $Hk1']
    ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
    try wp_auto
    have hlen : (rangeRespEnc r).length = rangeRespSize r := rangeRespEnc_length _
    simp only [List.length_append, hlen] at Hb2l Hb3l
    wp_if_destruct
    rotate_left
    · (exfalso; (clear_props_except [Hwf, hsz, Hk, hk, hlen, Hb2l, Hb3l, Hif]; word))
    all_goals (try wp_auto)
    first | wp_join_done | skip
    ihave cached : (∃ cv : Bool, cached_ptr ↦ cv) $$ [cached]
    · iexists _; iexact cached
    iexists _
    rw [respOpAp_uint_nat_of_sint _ _ hk]
    simp only [respOpUEnc, msgRec, List.append_assoc]
    iframe
  · simp only [respOpURo]
    icases HO with ⟨%w, %q, %hiv, #HW, #HQ⟩
    rcases hiv with ⟨hiv, hw⟩
    ihave #Hqg := respOpSz_get_put iv r w q hiv cached $$ HW Hmf
    subst hiv
    have hsz : putRespSize r < 2 ^ 48 := by
      have := msgLen_gt (putRespSize r); simp only [respOpSize, msgLen] at hbnd ⊢; omega
    ihave #Hqf := respOpAp_guard cached (putRespSize r) (putRespFresh q r) (by omega) $$ Hqg
    wp_auto
    simp only [decide_eq_false hw]
    wp_auto
    wp_apply (wp_PutSize q r cached cached (fun h _ => h)) $$ [$Hpkg $HQ $Hqf] as %k ⟨%Hk, -⟩
    have hk : sint.Z k = putRespSize r := Hk (by omega)
    try wp_auto
    wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hkp $Hk1']
    wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hkp $Hk1']
    ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
    try wp_auto
    wp_apply (putRespAppendRo wp_PutAppend q r b2 _ cached
        (respOpAp_bound bs 2 (by decide) _ u.length k hk (by simpa only [respOpSize] using hbnd)))
      $$ [$Hpkg $HQ $Hqf $Hb $Hcap] as %b3 ⟨Hb, Hcap, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hkp $Hk1']
    ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
    try wp_auto
    have hlen : (putRespEnc r).length = putRespSize r := putRespEnc_length _
    simp only [List.length_append, hlen] at Hb2l Hb3l
    wp_if_destruct
    rotate_left
    · (exfalso; (clear_props_except [Hwf, hsz, Hk, hk, hlen, Hb2l, Hb3l, Hif]; word))
    all_goals (try wp_auto)
    first | wp_join_done | skip
    ihave cached : (∃ cv : Bool, cached_ptr ↦ cv) $$ [cached]
    · iexists _; iexact cached
    iexists _
    rw [respOpAp_uint_nat_of_sint _ _ hk]
    simp only [respOpUEnc, msgRec, List.append_assoc]
    iframe
  · simp only [respOpURo]
    icases HO with ⟨%w, %q, %hiv, #HW, #HQ⟩
    rcases hiv with ⟨hiv, hw⟩
    ihave #Hqg := respOpSz_get_delRange iv r w q hiv cached $$ HW Hmf
    subst hiv
    have hsz : delRangeRespSize r < 2 ^ 48 := by
      have := msgLen_gt (delRangeRespSize r); simp only [respOpSize, msgLen] at hbnd ⊢; omega
    ihave #Hqf := respOpAp_guard cached (delRangeRespSize r) (delRangeRespFresh q r) (by omega) $$ Hqg
    wp_auto
    simp only [decide_eq_false hw]
    wp_auto
    wp_apply (wp_DelRangeSize q r cached cached (fun h _ => h)) $$ [$Hpkg $HQ $Hqf] as %k ⟨%Hk, -⟩
    have hk : sint.Z k = delRangeRespSize r := Hk (by omega)
    try wp_auto
    wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hkp $Hk1']
    wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hkp $Hk1']
    ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
    try wp_auto
    wp_apply (delRangeRespAppendRo wp_DelRangeAppend q r b2 _ cached
        (respOpAp_bound bs 3 (by decide) _ u.length k hk (by simpa only [respOpSize] using hbnd)))
      $$ [$Hpkg $HQ $Hqf $Hb $Hcap] as %b3 ⟨Hb, Hcap, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hkp $Hk1']
    ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
    try wp_auto
    have hlen : (delRangeRespEnc r).length = delRangeRespSize r := delRangeRespEnc_length _
    simp only [List.length_append, hlen] at Hb2l Hb3l
    wp_if_destruct
    rotate_left
    · (exfalso; (clear_props_except [Hwf, hsz, Hk, hk, hlen, Hb2l, Hb3l, Hif]; word))
    all_goals (try wp_auto)
    first | wp_join_done | skip
    ihave cached : (∃ cv : Bool, cached_ptr ↦ cv) $$ [cached]
    · iexists _; iexact cached
    iexists _
    rw [respOpAp_uint_nat_of_sint _ _ hk]
    simp only [respOpUEnc, msgRec, List.append_assoc]
    iframe
  · simp only [respOpURo]
    icases HO with ⟨%w, %q, %hiv, #HW, #HQ⟩
    rcases hiv with ⟨hiv, hw⟩
    ihave #Hqf := respOpSz_get_txn iv t w q hiv cached $$ HW Hmf
    subst hiv
    have hsz : txnRespSize t < 2 ^ 48 := by
      have := msgLen_gt (txnRespSize t); simp only [respOpSize, msgLen] at hbnd ⊢; omega
    have hlt : txnRespSize t < N := by
      have := msgLen_gt (txnRespSize t); simp only [respOpSize] at hN; omega
    wp_auto
    simp only [decide_eq_false hw]
    wp_auto
    wp_apply (wp_TxnSize q t cached cached (fun h => h)) $$ [$Hpkg $HQ $Hqf] as %k ⟨%Hk, -⟩
    have hk : sint.Z k = txnRespSize t := Hk (by omega)
    try wp_auto
    wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hkp $Hk1']
    wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hkp $Hk1']
    ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
    try wp_auto
    wp_apply (txnRespAppendRo_of t (IH t hlt) q b2 _ cached (respOpAp_bound bs 4 (by decide) _ u.length k hk (by simpa only [respOpSize] using hbnd))) $$ [$Hpkg $HQ $Hqf $Hb $Hcap] as %b3 ⟨Hb, Hcap, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hkp $Hk1']
    ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
    try wp_auto
    have hlen : (txnRespEnc t).length = txnRespSize t := txnRespEnc_length _
    simp only [List.length_append, hlen] at Hb2l Hb3l
    wp_if_destruct
    rotate_left
    · (exfalso; (clear_props_except [Hwf, hsz, Hk, hk, hlen, Hb2l, Hb3l, Hif]; word))
    all_goals (try wp_auto)
    first | wp_join_done | skip
    ihave cached : (∃ cv : Bool, cached_ptr ↦ cv) $$ [cached]
    · iexists _; iexact cached
    iexists _
    rw [respOpAp_uint_nat_of_sint _ _ hk]
    simp only [respOpUEnc, msgRec, List.append_assoc]
    iframe
  -- the unknown fields, then the result
  try wp_auto
  wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs, Hk1'⟩
  ihave Hkp := sliceKeep_trans b _ b7 Hwf.1 $$ [$Hkp $Hk1']
  try wp_auto
  iapply HΦ
  rw [respOpEnc_unfold]
  simp only [List.append_assoc]
  iframe

/-- An element's bound in a loop: the bytes so far and its record within the whole encoding. -/
theorem txnRespAp_bnd {α : Type} (bs A : List w8) (xs : List α) (R : α → List w8) (g : α → Nat)
    (hR : ∀ x, (R x).length = g x) (j : Nat) (x : α) (hx : xs[j]? = some x) (T : Nat)
    (hA : A.length + (xs.map g).sum ≤ T) (hb : bs.length + T < 2 ^ 48) :
    (bs ++ A ++ (xs.take j).flatMap R).length + (g x + 0) < 2 ^ 48 := by
  have e1 : ((xs.take j).flatMap R).length = ((xs.take j).map g).sum := by
    rw [List.length_flatMap]; congr 1; exact List.map_congr_left (fun y _ => hR y)
  have e2 := txnSz_sum_take_succ g xs j x hx
  have e3 := txnSz_sum_take_le g xs (j + 1)
  simp only [List.length_append, e1]
  omega

theorem txnRespAp_hA (t : TxnRespC) :
    (hdrOptRec t.header ++ (if t.succeeded then Wire.tag 2 0 ++ varintEnc 1 else [])).length +
      (t.responses.map fun c => msgLen (respOpSize c)).sum ≤ txnRespSize t := by
  rw [List.length_append, hdrOptRec_length, boolRec2_length, txnRespSize_eq, respOpsSize_eq]; omega

/-! ## `TxnResponse` below `N + 1`, over `ResponseOp`'s below `N` -/

set_option maxHeartbeats 400000000 in
theorem txnRespAppend_step
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_EncodeBool : models_lab.pbcodec.EncodeBool.spec (GF := GF) (hG := hG))
    (wp_HdrSize : ResponseHeader.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_RespOpSize : ResponseOp.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_HdrAppend : ResponseHeader.PbModelAppend.spec (GF := GF) (hG := hG))
    (N : Nat) (IH : ∀ c : RespOpC, respOpSize c < N → respOpAppendT (GF := GF) (hG := hG) c) :
    ∀ t : TxnRespC, txnRespSize t < N + 1 → txnRespAppendT (GF := GF) (hG := hG) t := by
  intro t hN l dq d3 du ph s3 ps3 us b bs cached Hl hbnd
  wp_start as ⟨F1, F2, F3, HS3, #Hh, #H3s0, #Hsf, HU, HUs, Hb, Hcap⟩
  ihave #H3s := respOpsRoC_to ps3 t.responses $$ H3s0
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
  ihave %Hsl3 := ownSlice_len _ _ _ $$ HS3
  ihave %Hll3 := BigSepL2.bigSepL2_length $$ H3s
  have hS := txnRespSize_eq t
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  -- `Header`, joined
  wp_join iprop(∃ bc : GoSlice, "b" ∷ b_ptr ↦ bc ∗ "Hb" ∷ bc ↦* (bs ++ hdrOptRec t.header) ∗
      "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hkp" ∷ sliceKeep w8 b bc ∗ "m" ∷ m_ptr ↦ l ∗
      "cached" ∷ cached_ptr ↦ cached ∗
      "F1" ∷ l.[etcdserverpb.TxnResponse, go!"Header"] ↦{dq} ph) at next
    with [b m cached F1 Hb Hcap Hkp] as ⟨%bc, b, Hb, Hcap, Hkp, m, cached, F1⟩
  · cases hh : t.header with
    | none =>
      simp only [optHdr]
      icases Hh with %Hph
      subst Hph
      try wp_auto
      first | wp_join_done | skip
      iexists _
      simp only [hdrOptRec, List.append_nil]
      iframe
      try iexact Hkp
    | some h =>
      simp only [optHdr]
      ihave %Hphn : ⌜ph ≠ null⌝ $$ [Hh]
      · iunfold hdrRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
      ihave #Hhg := txnRespSz_sub_hdr ph ps3 t h hh cached $$ Hsf
      have hS' := hS
      rw [hh] at hS'
      have hh1 : hdrOptSize (some h) = 1 + varintSize (hdrSize h) + hdrSize h := rfl
      have hsz : hdrSize h < 2 ^ 48 := by omega
      ihave #Hhf := respOpAp_guard cached (hdrSize h) (hdrFresh ph h) (by omega) $$ Hhg
      try wp_auto
      try simp only [decide_eq_false Hphn, Bool.not_false]
      try wp_auto
      wp_apply (wp_HdrSize ph h cached cached) $$ [$Hpkg $Hh $Hhf] as %k1 ⟨%Hk1, -⟩
      have hk1 : sint.Z k1 = hdrSize h := Hk1 (by cases cached <;> simp) (by omega)
      try wp_auto
      wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
      ihave Hkp := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hkp $Hk1']
      wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
      ihave Hkp := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hkp $Hk1']
      ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      ihave #Hh2 := Hh
      iunfold hdrRoC at Hh2
      icases Hh2 with ⟨-, #Hhc, #Hhpb, -⟩
      iunfold hdrCells at Hhc
      iunfold pbMsg at Hhpb
      icases Hhpb with ⟨-, ⟨%hus, #HhU, #HhUs⟩, -⟩
      wp_apply (wp_HdrAppend ph DFrac.discard DFrac.discard hus h b2 _ cached Hphn)
        $$ [$Hhc $HhU $HhUs $Hb $Hcap] as %b3 ⟨-, -, -, Hb, Hcap, Hk1'⟩
      ihave Hkp := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hkp $Hk1']
      ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      have hlen : (hdrEnc h).length = hdrSize h := hdrEnc_length _
      simp only [List.length_append, hlen] at Hb2l Hb3l
      wp_if_destruct
      rotate_left
      · (exfalso; (clear_props_except [hbnd, Hwf, Hsl3, Hll3, hS, hS', hh1, hsz, hk1, hlen, Hb2l, Hb3l, Hif]; word))
      all_goals (try wp_auto)
      first | wp_join_done | skip
      iexists _
      rw [respOpAp_uint_nat_of_sint _ _ hk1]
      simp only [hdrOptRec, msgRec, List.append_assoc]
      iframe
  -- `Succeeded`, joined
  wp_join iprop(∃ bc2 : GoSlice, "b" ∷ b_ptr ↦ bc2 ∗
      "Hb" ∷ bc2 ↦* (bs ++ hdrOptRec t.header ++ (if t.succeeded then Wire.tag 2 0 ++ varintEnc 1 else [])) ∗
      "Hcap" ∷ ownSliceCap w8 bc2 (DFrac.own 1) ∗ "Hkp" ∷ sliceKeep w8 b bc2 ∗ "m" ∷ m_ptr ↦ l ∗
      "F2" ∷ l.[etcdserverpb.TxnResponse, go!"Succeeded"] ↦{dq} t.succeeded) at next
    with [b m F2 Hb Hcap Hkp] as ⟨%bc2, b, Hb, Hcap, Hkp, m, F2⟩
  · cases hsb : t.succeeded
    · try wp_auto
      first | wp_join_done | skip
      iexists _
      simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
      iframe
      try iexact Hkp
    · try wp_auto
      wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
      ihave Hkp := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hkp $Hk4]
      wp_apply wp_EncodeBool
      wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
      ihave Hkp := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hkp $Hk5]
      try wp_auto
      first | wp_join_done | skip
      iexists _
      simp only [↓reduceIte, List.append_assoc]
      try simp only [show uint.nat (W64 1) = 1 from rfl]
      iframe
  -- `Responses`
  ihave HI : (∃ (j : Nat) (bc : GoSlice) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "b" ∷ b_ptr ↦ bc ∗
      "e" ∷ e_ptr ↦ ev ∗ "HS3" ∷ s3 ↦*{d3} ps3 ∗ "%Hj" ∷ ⌜j ≤ t.responses.length⌝ ∗
      "Hb" ∷ bc ↦* (bs ++ (hdrOptRec t.header ++ (if t.succeeded then Wire.tag 2 0 ++ varintEnc 1 else [])) ++
        (t.responses.take j).flatMap (respOpRec 3)) ∗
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
  by_cases hj : j < t.responses.length
  · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j s3.len Hsl3.2 (by omega)
    try simp only [decide_eq_true hc, ↓reduceIte]
    try simp only [_root_.decide_true, ↓reduceIte]
    wp_auto
    simp only [h0, hc, _root_.and_self, ↓reduceIte]
    obtain ⟨p, hp⟩ : ∃ p, ps3[j]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨en, hen⟩ : ∃ en, t.responses[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
    ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => respOpRoC (GF := GF) a b) hp hen $$ H3s
    ihave #Hxf := txnRespSz_sub_resp ph ps3 t j p en hp hen cached $$ Hsf
    have hX := txnRespAp_bnd bs (hdrOptRec t.header ++ (if t.succeeded then Wire.tag 2 0 ++ varintEnc 1 else []))
      t.responses (respOpRec 3) (fun c => msgLen (respOpSize c)) (fun x => respOpRec_length 3 (by decide) x) j en
      hen (txnRespSize t) (txnRespAp_hA t) hbnd
    have hsz : respOpSize en < 2 ^ 48 := by have := msgLen_gt (respOpSize en); (try simp only at hX); omega
    have hlt : respOpSize en < N :=
      txnRespSz_elem_lt t.responses j en hen (txnRespSize t) N (by rw [txnRespSize_eq]; omega) hN
    wp_apply (wp_load_slice_index (V := Loc) s3 (sint.Z (W64 (j : Int))) ps3 d3 p h0) $$ [HS3] as HS3
    · iframe; ipureintro; rw [hsj]; exact hp
    try wp_auto
    wp_apply (wp_RespOpSize p en cached cached (fun h => h)) $$ [$Hpkg $Hx $Hxf] as %kw ⟨%Hkw, -⟩
    have hkw : sint.Z kw = respOpSize en := Hkw (by omega)
    try wp_auto
    wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
    ihave Hkp := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hkp $Hk1]
    wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
    ihave Hkp := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hkp $Hk1]
    ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
    try wp_auto
    wp_apply (respOpAppendRo_of en (IH en hlt) p b2 _ cached (respOpAp_bound _ 3 (by decide) _ 0 kw hkw hX))
      $$ [$Hpkg $Hx $Hxf $Hb $Hcap] as %b3 ⟨Hb, Hcap, Hk1⟩
    ihave Hkp := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hkp $Hk1]
    ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
    try wp_auto
    have hlen : (respOpEnc en).length = respOpSize en := respOpEnc_length _
    simp only [List.length_append, hlen] at Hb2l Hb3l
    wp_if_destruct
    rotate_left
    · (exfalso; (clear_props_except [Hwf, hc, h0, hsz, Hkw, hkw, hlen, Hb2l, Hb3l, Hif]; word))
    try wp_auto
    wp_for_post
    iframe
    iexists (j + 1), _, p
    rw [hw]
    rw [respOpAp_flatMap_take_succ _ _ j en hen, respOpAp_uint_nat_of_sint _ _ hkw]
    simp only [respOpRec, msgRec, List.append_assoc]
    iframe
    ipureintro; exact hj
  have hc := rangeIdx_end j s3.len Hsl3.2 (by omega) (by omega)
  simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
  have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
  try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
  have hjl : j = t.responses.length := by omega
  subst hjl
  rw [List.take_length]
  iclear i e
  try wp_auto
  -- the unknown fields, then the result
  wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs, Hk1'⟩
  ihave Hkp := sliceKeep_trans b _ b7 Hwf.1 $$ [$Hkp $Hk1']
  try wp_auto
  iapply HΦ
  rw [txnRespEnc_unfold]
  simp only [List.append_assoc]
  iframe

/-! ## At every size (`specExact`): the same paths, a sub-message's size known only once compared with what was appended -/

theorem rangeRespAppendRoX (wp_Append : RangeResponse.PbModelAppend.specExact (GF := GF) (hG := hG)) (q : Loc)
    (r : RangeRespC) (b : GoSlice) (bs : List w8) (cached : Bool) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ rangeRespRoC (GF := GF) q r ∗ b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
      (App (App (Val (q @!! go.GoType.PointerType etcdserverpb.RangeResponse.ty @!! go!"PbModelAppend"))
        (Val #b)) (Val #cached))
    {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
        (⌜err = GoInterface.nil⌝ -∗ b' ↦* (bs ++ rangeRespEnc r) ∗ ownSliceCap w8 b' (DFrac.own 1)) }} := by
  wp_start_folded as ⟨#Hro, Hb, Hcap⟩
  iunfold rangeRespRoC at Hro
  icases Hro with ⟨%Hq, #Hc, #Hpb, -⟩
  iunfold rangeRespSubs at Hc
  icases Hc with ⟨%ph, %ss, %ps, #HH, #HK, #HS, #HM, #HC, #Hh, #Hks⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  wp_apply (wp_Append q DFrac.discard DFrac.discard DFrac.discard ph ss ps us r b bs cached Hq)
    $$ [$Hpkg $HH $HK $HS $HM $HC $Hh $Hks $HU $HUs $Hb $Hcap] as %b' %err ⟨-, -, -, -, -, -, -, Hr⟩
  iapply HΦ
  iexact Hr

theorem putRespAppendRoX (wp_Append : PutResponse.PbModelAppend.specExact (GF := GF) (hG := hG)) (q : Loc)
    (r : PutRespC) (b : GoSlice) (bs : List w8) (cached : Bool) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ putRespRoC (GF := GF) q r ∗ b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
      (App (App (Val (q @!! go.GoType.PointerType etcdserverpb.PutResponse.ty @!! go!"PbModelAppend"))
        (Val #b)) (Val #cached))
    {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
        (⌜err = GoInterface.nil⌝ -∗ b' ↦* (bs ++ putRespEnc r) ∗ ownSliceCap w8 b' (DFrac.own 1)) }} := by
  wp_start_folded as ⟨#Hro, Hb, Hcap⟩
  iunfold putRespRoC at Hro
  icases Hro with ⟨%Hq, #Hc, #Hpb, -⟩
  iunfold putRespSubs at Hc
  icases Hc with ⟨%ph, %pk, #HH, #HK, #Hh, #Hk⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  wp_apply (wp_Append q DFrac.discard DFrac.discard ph pk us r b bs cached Hq)
    $$ [$Hpkg $HH $HK $Hh $Hk $HU $HUs $Hb $Hcap] as %b' %err ⟨-, -, -, -, Hr⟩
  iapply HΦ
  iexact Hr

theorem delRangeRespAppendRoX (wp_Append : DeleteRangeResponse.PbModelAppend.specExact (GF := GF) (hG := hG)) (q : Loc)
    (r : DelRangeRespC) (b : GoSlice) (bs : List w8) (cached : Bool) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ delRangeRespRoC (GF := GF) q r ∗ b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
      (App (App (Val (q @!! go.GoType.PointerType etcdserverpb.DeleteRangeResponse.ty @!! go!"PbModelAppend"))
        (Val #b)) (Val #cached))
    {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
        (⌜err = GoInterface.nil⌝ -∗ b' ↦* (bs ++ delRangeRespEnc r) ∗ ownSliceCap w8 b' (DFrac.own 1)) }} := by
  wp_start_folded as ⟨#Hro, Hb, Hcap⟩
  iunfold delRangeRespRoC at Hro
  icases Hro with ⟨%Hq, #Hc, #Hpb, -⟩
  iunfold delRangeRespSubs at Hc
  icases Hc with ⟨%ph, %ss, %ps, #HH, #HD, #HK, #HS, #Hh, #Hks⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  wp_apply (wp_Append q DFrac.discard DFrac.discard DFrac.discard ph ss ps us r b bs cached Hq)
    $$ [$Hpkg $HH $HD $HK $HS $Hh $Hks $HU $HUs $Hb $Hcap] as %b' %err ⟨-, -, -, -, -, -, Hr⟩
  iapply HΦ
  iexact Hr

/-- `ResponseOp.PbModelAppend.specExact` at one content. -/
abbrev respOpAppendX (c : RespOpC) : Prop :=
  ∀ (l : Loc) (dq du : DFrac) (iv : GoInterface) (us : GoSlice) (b : GoSlice) (bs : List w8) (cached : Bool),
  l ≠ null →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[etcdserverpb.ResponseOp, go!"Response"] ↦{dq} iv ∗ respOpURo iv c.resp ∗
      (if cached then respOpUFresh iv c.resp else True) ∗
      l.[etcdserverpb.ResponseOp, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.ResponseOp.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
      l.[etcdserverpb.ResponseOp, go!"Response"] ↦{dq} iv ∗
      l.[etcdserverpb.ResponseOp, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      (⌜err = GoInterface.nil⌝ -∗ b' ↦* (bs ++ respOpEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1)) }}

/-- `TxnResponse.PbModelAppend.specExact` at one content. -/
abbrev txnRespAppendX (t : TxnRespC) : Prop :=
  ∀ (l : Loc) (dq d3 du : DFrac) (ph : Loc) (s3 : GoSlice) (ps3 : List Loc) (us : GoSlice)
    (b : GoSlice) (bs : List w8) (cached : Bool),
  l ≠ null →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[etcdserverpb.TxnResponse, go!"Header"] ↦{dq} ph ∗
      l.[etcdserverpb.TxnResponse, go!"Succeeded"] ↦{dq} t.succeeded ∗
      l.[etcdserverpb.TxnResponse, go!"Responses"] ↦{dq} s3 ∗ s3 ↦*{d3} ps3 ∗
      optHdr ph t.header ∗ respOpsRoC ps3 t.responses ∗
      (if cached then txnRespSubFresh ph ps3 t else True) ∗
      l.[etcdserverpb.TxnResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} t.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.TxnResponse.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
      l.[etcdserverpb.TxnResponse, go!"Header"] ↦{dq} ph ∗
      l.[etcdserverpb.TxnResponse, go!"Succeeded"] ↦{dq} t.succeeded ∗
      l.[etcdserverpb.TxnResponse, go!"Responses"] ↦{dq} s3 ∗ s3 ↦*{d3} ps3 ∗
      l.[etcdserverpb.TxnResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} t.uf ∗
      (⌜err = GoInterface.nil⌝ -∗ b' ↦* (bs ++ txnRespEnc t) ∗ ownSliceCap w8 b' (DFrac.own 1)) }}

/-- A frozen `ResponseOp` appended (under its witness when cached), at every size. -/
abbrev respOpAppendRoX (c : RespOpC) : Prop :=
  ∀ (l : Loc) (b : GoSlice) (bs : List w8) (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ respOpRoC (GF := GF) l c ∗
      (if cached then respOpFresh l c else True) ∗ b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.ResponseOp.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
      (⌜err = GoInterface.nil⌝ -∗ b' ↦* (bs ++ respOpEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1)) }}

/-- A frozen `TxnResponse` appended (under its witness when cached), at every size. -/
abbrev txnRespAppendRoX (t : TxnRespC) : Prop :=
  ∀ (l : Loc) (b : GoSlice) (bs : List w8) (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ txnRespRoC (GF := GF) l t ∗
      (if cached then txnRespFresh l t else True) ∗ b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.TxnResponse.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
      (⌜err = GoInterface.nil⌝ -∗ b' ↦* (bs ++ txnRespEnc t) ∗ ownSliceCap w8 b' (DFrac.own 1)) }}

theorem respOpAppendRoX_of (c : RespOpC) (h : respOpAppendX (GF := GF) (hG := hG) c) :
    respOpAppendRoX (GF := GF) (hG := hG) c := by
  intro l b bs cached
  wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
  rw [respOpRoC_eq]
  iunfold respOpSubs at Hro
  icases Hro with ⟨%Hl, ⟨%iv, #HR, #HO⟩, #Hpb, -⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  ihave ⟨-, #Hmf⟩ := respOpSz_fresh_split l c iv cached $$ HR Hfr
  wp_apply (h l DFrac.discard DFrac.discard iv us b bs cached Hl) $$ [$Hpkg $HR $HO $Hmf $HU $HUs $Hb $Hcap]
    as %b' %err ⟨-, -, -, Hr⟩
  iapply HΦ
  iexact Hr

theorem txnRespAppendRoX_of (t : TxnRespC) (h : txnRespAppendX (GF := GF) (hG := hG) t) :
    txnRespAppendRoX (GF := GF) (hG := hG) t := by
  intro l b bs cached
  wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
  rw [txnRespRoC_eq]
  iunfold txnRespSubs at Hro
  icases Hro with ⟨%Hl, ⟨%ph, %s3, %ps3, #F1, #Hh, #F2, #F3, #HS3, #H3s⟩, #Hpb, -⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  ihave ⟨-, #Hsf⟩ := txnRespSz_fresh_split l t ph s3 ps3 cached $$ F1 F3 HS3 Hfr
  wp_apply (h l DFrac.discard DFrac.discard DFrac.discard ph s3 ps3 us b bs cached Hl)
      $$ [$Hpkg $F1 $F2 $F3 $HS3 $Hh $H3s $Hsf $HU $HUs $Hb $Hcap]
    as %b' %err ⟨-, -, -, -, -, -, Hr⟩
  iapply HΦ
  iexact Hr

set_option maxHeartbeats 400000000 in
theorem respOpAppendX_step
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_RangeSize : RangeResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_PutSize : PutResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_DelRangeSize : DeleteRangeResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_TxnSize : TxnResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_RangeAppendX : RangeResponse.PbModelAppend.specExact (GF := GF) (hG := hG))
    (wp_PutAppendX : PutResponse.PbModelAppend.specExact (GF := GF) (hG := hG))
    (wp_DelRangeAppendX : DeleteRangeResponse.PbModelAppend.specExact (GF := GF) (hG := hG))
    (N : Nat) (IH : ∀ t : TxnRespC, txnRespSize t < N → txnRespAppendX (GF := GF) (hG := hG) t) :
    ∀ c : RespOpC, respOpSize c < N + 1 → respOpAppendX (GF := GF) (hG := hG) c := by
  intro c hN l dq du iv us b bs cached Hl
  rcases c with ⟨o, u⟩
  wp_start as ⟨HR, #HO, #Hmf, HU, HUs, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  -- the member: the type switch
  rcases o with _ | (r | r | r | t)
  · simp only [respOpURo]
    icases HO with %hiv
    subst hiv
    wp_auto
    try wp_auto
    wp_apply wp_slice_append $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs⟩
    try wp_auto
    iapply HΦ
    iframe HR HU HUs
    iintro -
    rw [respOpEnc_unfold]
    simp only [respOpUEnc, msgRec, List.append_assoc, List.append_nil, List.nil_append]
    iframe
  · simp only [respOpURo]
    icases HO with ⟨%w, %q, %hiv, #HW, #HQ⟩
    rcases hiv with ⟨hiv, hw⟩
    ihave #Hqg := respOpSz_get_range iv r w q hiv cached $$ HW Hmf
    ihave #Hqf := guardF_ite cached (rangeRespSize r) (rangeRespFresh q r) $$ Hqg
    subst hiv
    wp_auto
    simp only [decide_eq_false hw]
    wp_auto
    wp_apply (wp_RangeSize q r cached (cached && decide (rangeRespSize r < 2 ^ 63)) (fun h h' => guardFr h h')) $$ [$Hpkg $HQ $Hqf] as %k ⟨-, -⟩
    obtain ⟨kv, hkv⟩ : ∃ x, x = k := ⟨_, rfl⟩
    try wp_auto
    wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
    wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
    ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
    try wp_auto
    wp_apply (rangeRespAppendRoX wp_RangeAppendX q r b2 _ cached) $$ [$Hpkg $HQ $Hb $Hcap] as %b3 %err Hr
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
    have hlen : (rangeRespEnc r).length = rangeRespSize r := rangeRespEnc_length _
    simp only [List.length_append, hlen] at Hb2l Hb3l
    wp_if_destruct
    rotate_left
    · wp_alloc pe as Hpe
      try wp_auto
      iapply HΦ
      iframe
      iintro %He
      simp [interface.mkOk] at He
    have hk : sint.Z kv = rangeRespSize r := by
      clear_props_except? [hkv, Hwf, hlen, Hb2l, Hb3l, Hif]; word
    all_goals (try wp_auto)
    try wp_auto
    wp_apply wp_slice_append $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs⟩
    try wp_auto
    iapply HΦ
    iframe HR HU HUs
    iintro -
    rw [respOpEnc_unfold]
    rw [← hkv, respOpAp_uint_nat_of_sint _ _ hk]
    simp only [respOpUEnc, msgRec, List.append_assoc, List.append_nil, List.nil_append]
    iframe
  · simp only [respOpURo]
    icases HO with ⟨%w, %q, %hiv, #HW, #HQ⟩
    rcases hiv with ⟨hiv, hw⟩
    ihave #Hqg := respOpSz_get_put iv r w q hiv cached $$ HW Hmf
    ihave #Hqf := guardF_ite cached (putRespSize r) (putRespFresh q r) $$ Hqg
    subst hiv
    wp_auto
    simp only [decide_eq_false hw]
    wp_auto
    wp_apply (wp_PutSize q r cached (cached && decide (putRespSize r < 2 ^ 63)) (fun h h' => guardFr h h')) $$ [$Hpkg $HQ $Hqf] as %k ⟨-, -⟩
    obtain ⟨kv, hkv⟩ : ∃ x, x = k := ⟨_, rfl⟩
    try wp_auto
    wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
    wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
    ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
    try wp_auto
    wp_apply (putRespAppendRoX wp_PutAppendX q r b2 _ cached) $$ [$Hpkg $HQ $Hb $Hcap] as %b3 %err Hr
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
    have hlen : (putRespEnc r).length = putRespSize r := putRespEnc_length _
    simp only [List.length_append, hlen] at Hb2l Hb3l
    wp_if_destruct
    rotate_left
    · wp_alloc pe as Hpe
      try wp_auto
      iapply HΦ
      iframe
      iintro %He
      simp [interface.mkOk] at He
    have hk : sint.Z kv = putRespSize r := by
      clear_props_except? [hkv, Hwf, hlen, Hb2l, Hb3l, Hif]; word
    all_goals (try wp_auto)
    try wp_auto
    wp_apply wp_slice_append $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs⟩
    try wp_auto
    iapply HΦ
    iframe HR HU HUs
    iintro -
    rw [respOpEnc_unfold]
    rw [← hkv, respOpAp_uint_nat_of_sint _ _ hk]
    simp only [respOpUEnc, msgRec, List.append_assoc, List.append_nil, List.nil_append]
    iframe
  · simp only [respOpURo]
    icases HO with ⟨%w, %q, %hiv, #HW, #HQ⟩
    rcases hiv with ⟨hiv, hw⟩
    ihave #Hqg := respOpSz_get_delRange iv r w q hiv cached $$ HW Hmf
    ihave #Hqf := guardF_ite cached (delRangeRespSize r) (delRangeRespFresh q r) $$ Hqg
    subst hiv
    wp_auto
    simp only [decide_eq_false hw]
    wp_auto
    wp_apply (wp_DelRangeSize q r cached (cached && decide (delRangeRespSize r < 2 ^ 63)) (fun h h' => guardFr h h')) $$ [$Hpkg $HQ $Hqf] as %k ⟨-, -⟩
    obtain ⟨kv, hkv⟩ : ∃ x, x = k := ⟨_, rfl⟩
    try wp_auto
    wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
    wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
    ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
    try wp_auto
    wp_apply (delRangeRespAppendRoX wp_DelRangeAppendX q r b2 _ cached) $$ [$Hpkg $HQ $Hb $Hcap] as %b3 %err Hr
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
    have hlen : (delRangeRespEnc r).length = delRangeRespSize r := delRangeRespEnc_length _
    simp only [List.length_append, hlen] at Hb2l Hb3l
    wp_if_destruct
    rotate_left
    · wp_alloc pe as Hpe
      try wp_auto
      iapply HΦ
      iframe
      iintro %He
      simp [interface.mkOk] at He
    have hk : sint.Z kv = delRangeRespSize r := by
      clear_props_except? [hkv, Hwf, hlen, Hb2l, Hb3l, Hif]; word
    all_goals (try wp_auto)
    try wp_auto
    wp_apply wp_slice_append $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs⟩
    try wp_auto
    iapply HΦ
    iframe HR HU HUs
    iintro -
    rw [respOpEnc_unfold]
    rw [← hkv, respOpAp_uint_nat_of_sint _ _ hk]
    simp only [respOpUEnc, msgRec, List.append_assoc, List.append_nil, List.nil_append]
    iframe
  · simp only [respOpURo]
    icases HO with ⟨%w, %q, %hiv, #HW, #HQ⟩
    rcases hiv with ⟨hiv, hw⟩
    ihave #Hqf := respOpSz_get_txn iv t w q hiv cached $$ HW Hmf
    subst hiv
    have hlt : txnRespSize t < N := by
      have := msgLen_gt (txnRespSize t); simp only [respOpSize] at hN; omega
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
    wp_apply (txnRespAppendRoX_of t (IH t hlt) q b2 _ cached) $$ [$Hpkg $HQ $Hqf $Hb $Hcap] as %b3 %err Hr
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
    have hlen : (txnRespEnc t).length = txnRespSize t := txnRespEnc_length _
    simp only [List.length_append, hlen] at Hb2l Hb3l
    wp_if_destruct
    rotate_left
    · wp_alloc pe as Hpe
      try wp_auto
      iapply HΦ
      iframe
      iintro %He
      simp [interface.mkOk] at He
    have hk : sint.Z kv = txnRespSize t := by
      clear_props_except? [hkv, Hwf, hlen, Hb2l, Hb3l, Hif]; word
    all_goals (try wp_auto)
    try wp_auto
    wp_apply wp_slice_append $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs⟩
    try wp_auto
    iapply HΦ
    iframe HR HU HUs
    iintro -
    rw [respOpEnc_unfold]
    rw [← hkv, respOpAp_uint_nat_of_sint _ _ hk]
    simp only [respOpUEnc, msgRec, List.append_assoc, List.append_nil, List.nil_append]
    iframe

set_option maxHeartbeats 400000000 in
theorem txnRespAppendX_step
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_EncodeBool : models_lab.pbcodec.EncodeBool.spec (GF := GF) (hG := hG))
    (wp_HdrSize : ResponseHeader.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_RespOpSize : ResponseOp.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_HdrAppend : ResponseHeader.PbModelAppend.spec (GF := GF) (hG := hG))
    (N : Nat) (IH : ∀ c : RespOpC, respOpSize c < N → respOpAppendX (GF := GF) (hG := hG) c) :
    ∀ t : TxnRespC, txnRespSize t < N + 1 → txnRespAppendX (GF := GF) (hG := hG) t := by
  intro t hN l dq d3 du ph s3 ps3 us b bs cached Hl
  wp_start as ⟨F1, F2, F3, HS3, #Hh, #H3s0, #Hsf, HU, HUs, Hb, Hcap⟩
  ihave #H3s := respOpsRoC_to ps3 t.responses $$ H3s0
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave %Hsl3 := ownSlice_len _ _ _ $$ HS3
  ihave %Hll3 := BigSepL2.bigSepL2_length $$ H3s
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  -- `Header`
  rcases hh : t.header with _ | h
  -- no header
  simp only [optHdr]
  icases Hh with %Hph
  try simp only [decide_eq_true Hph, Bool.not_true]
  try wp_auto
  ihave HB : (∃ bc : GoSlice, b_ptr ↦ bc ∗ bc ↦* (bs ++ hdrOptRec t.header) ∗ ownSliceCap w8 bc (DFrac.own 1) : IProp GF)
      $$ [b Hb Hcap]
  · iexists _
    rw [hh]
    simp only [hdrOptRec, List.append_nil]
    iframe
  -- a header
  rotate_left
  simp only [optHdr]
  ihave %Hphn : ⌜ph ≠ null⌝ $$ [Hh]
  · iunfold hdrRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
  ihave #Hhg := txnRespSz_sub_hdr ph ps3 t h hh cached $$ Hsf
  ihave #Hhf := guardF_ite cached (hdrSize h) (hdrFresh ph h) $$ Hhg
  try wp_auto
  try simp only [decide_eq_false Hphn, Bool.not_false]
  try wp_auto
  wp_apply (wp_HdrSize ph h cached (cached && decide (hdrSize h < 2 ^ 63))) $$ [$Hpkg $Hh $Hhf] as %k1 ⟨-, -⟩
  obtain ⟨kv, hkv⟩ : ∃ x, x = k1 := ⟨_, rfl⟩
  try wp_auto
  wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
  wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
  ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
  try wp_auto
  ihave #Hh2 := Hh
  iunfold hdrRoC at Hh2
  icases Hh2 with ⟨-, #Hhc, #Hhpb, -⟩
  iunfold hdrCells at Hhc
  iunfold pbMsg at Hhpb
  icases Hhpb with ⟨-, ⟨%hus, #HhU, #HhUs⟩, -⟩
  wp_apply (wp_HdrAppend ph DFrac.discard DFrac.discard hus h b2 _ cached Hphn)
    $$ [$Hhc $HhU $HhUs $Hb $Hcap] as %b3 ⟨-, -, -, Hb, Hcap, Hk1'⟩
  ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
  try wp_auto
  have hlen : (hdrEnc h).length = hdrSize h := hdrEnc_length _
  simp only [List.length_append, hlen] at Hb2l Hb3l
  wp_if_destruct
  rotate_left
  · wp_alloc pe as Hpe
    try wp_auto
    iapply HΦ
    iframe
    iintro %He
    simp [interface.mkOk] at He
  rotate_left
  have hk1 : sint.Z kv = hdrSize h := by
    clear_props_except? [hkv, Hwf, hlen, Hb2l, Hb3l, Hif]; word
  try wp_auto
  ihave HB : (∃ bc : GoSlice, b_ptr ↦ bc ∗ bc ↦* (bs ++ hdrOptRec t.header) ∗ ownSliceCap w8 bc (DFrac.own 1) : IProp GF)
      $$ [b Hb Hcap]
  · iexists _
    rw [hh, ← hkv, respOpAp_uint_nat_of_sint _ _ hk1]
    simp only [hdrOptRec, msgRec, List.append_assoc]
    iframe
  all_goals
    icases HB with ⟨%bc, b, Hb, Hcap⟩
    -- `Succeeded`, joined
    wp_join iprop(∃ bc2 : GoSlice, "b" ∷ b_ptr ↦ bc2 ∗
        "Hb" ∷ bc2 ↦* (bs ++ hdrOptRec t.header ++ (if t.succeeded then Wire.tag 2 0 ++ varintEnc 1 else [])) ∗
        "Hcap" ∷ ownSliceCap w8 bc2 (DFrac.own 1) ∗ "m" ∷ m_ptr ↦ l ∗
        "F2" ∷ l.[etcdserverpb.TxnResponse, go!"Succeeded"] ↦{dq} t.succeeded) at next
      with [b m F2 Hb Hcap] as ⟨%bc2, b, Hb, Hcap, m, F2⟩
    · cases hsb : t.succeeded
      · try wp_auto
        first | wp_join_done | skip
        iexists _
        simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
        iframe
      · try wp_auto
        wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
        wp_apply wp_EncodeBool
        wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
        try wp_auto
        first | wp_join_done | skip
        iexists _
        simp only [↓reduceIte, List.append_assoc]
        try simp only [show uint.nat (W64 1) = 1 from rfl]
        iframe
    -- `Responses`
    ihave HI : (∃ (j : Nat) (bc : GoSlice) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "b" ∷ b_ptr ↦ bc ∗
        "e" ∷ e_ptr ↦ ev ∗ "HS3" ∷ s3 ↦*{d3} ps3 ∗ "%Hj" ∷ ⌜j ≤ t.responses.length⌝ ∗
        "Hb" ∷ bc ↦* (bs ++ (hdrOptRec t.header ++ (if t.succeeded then Wire.tag 2 0 ++ varintEnc 1 else [])) ++
          (t.responses.take j).flatMap (respOpRec 3)) ∗
        "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) : IProp GF)
        $$ [i b e HS3 Hb Hcap]
    · iexists 0, _, _
      simp only [List.take_zero, List.flatMap_nil, List.append_nil, List.nil_append, List.append_assoc]
      iframe
      ipureintro; omega
    wp_for HI
    by_cases hj : j < t.responses.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j s3.len Hsl3.2 (by omega)
      try simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨p, hp⟩ : ∃ p, ps3[j]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨en, hen⟩ : ∃ en, t.responses[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => respOpRoC (GF := GF) a b) hp hen $$ H3s
      ihave #Hxf := txnRespSz_sub_resp ph ps3 t j p en hp hen cached $$ Hsf
      have hlt : respOpSize en < N :=
        txnRespSz_elem_lt t.responses j en hen (txnRespSize t) N (by rw [txnRespSize_eq]; omega) hN
      wp_apply (wp_load_slice_index (V := Loc) s3 (sint.Z (W64 (j : Int))) ps3 d3 p h0) $$ [HS3] as HS3
      · iframe; ipureintro; rw [hsj]; exact hp
      try wp_auto
      wp_apply (wp_RespOpSize p en cached cached (fun h => h)) $$ [$Hpkg $Hx $Hxf] as %kw ⟨-, -⟩
      obtain ⟨kv, hkv⟩ : ∃ x, x = kw := ⟨_, rfl⟩
      try wp_auto
      wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
      wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
      ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      wp_apply (respOpAppendRoX_of en (IH en hlt) p b2 _ cached) $$ [$Hpkg $Hx $Hxf $Hb $Hcap] as %b3 %err Hr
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
      have hlen : (respOpEnc en).length = respOpSize en := respOpEnc_length _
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
      have hkw : sint.Z kv = respOpSize en := by
        clear_props_except? [hkv, Hwf, hlen, Hb2l, Hb3l, Hif]; word
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, p
      rw [hw]
      rw [respOpAp_flatMap_take_succ _ _ j en hen, ← hkv, respOpAp_uint_nat_of_sint _ _ hkw]
      simp only [respOpRec, msgRec, List.append_assoc]
      iframe
      ipureintro; exact hj
    have hc := rangeIdx_end j s3.len Hsl3.2 (by omega) (by omega)
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
    try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
    have hjl : j = t.responses.length := by omega
    subst hjl
    rw [List.take_length]
    iclear i e
    try wp_auto
    -- the unknown fields, then the result
    wp_apply wp_slice_append $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs⟩
    try wp_auto
    iapply HΦ
    iframe
    iintro -
    rw [txnRespEnc_unfold]
    simp only [List.append_assoc]
    iexact Hb

/-! ## The group, by induction on the size -/

section joint
variable
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_EncodeBool : models_lab.pbcodec.EncodeBool.spec (GF := GF) (hG := hG))
    (wp_RangeSize : RangeResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_PutSize : PutResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_DelRangeSize : DeleteRangeResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_HdrSize : ResponseHeader.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_RespOpSize : ResponseOp.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_TxnSize : TxnResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_RangeAppend : RangeResponse.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_PutAppend : PutResponse.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_DelRangeAppend : DeleteRangeResponse.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_HdrAppend : ResponseHeader.PbModelAppend.spec (GF := GF) (hG := hG))

include wp_AppendTag wp_AppendVarint wp_EncodeBool wp_RangeSize wp_PutSize wp_DelRangeSize wp_HdrSize wp_RespOpSize
  wp_TxnSize wp_RangeAppend wp_PutAppend wp_DelRangeAppend wp_HdrAppend in
/-- **Both triples, for contents of size below `N`** (by induction on `N`). -/
private theorem append_joint : ∀ N : Nat,
    (∀ c : RespOpC, respOpSize c < N → respOpAppendT (GF := GF) (hG := hG) c) ∧
    (∀ t : TxnRespC, txnRespSize t < N → txnRespAppendT (GF := GF) (hG := hG) t)
  | 0 => ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | N + 1 =>
    ⟨respOpAppend_step wp_AppendTag wp_AppendVarint wp_RangeSize wp_PutSize wp_DelRangeSize wp_TxnSize
        wp_RangeAppend wp_PutAppend wp_DelRangeAppend N (append_joint N).2,
     txnRespAppend_step wp_AppendTag wp_AppendVarint wp_EncodeBool wp_HdrSize wp_RespOpSize wp_HdrAppend N
       (append_joint N).1⟩

include wp_AppendTag wp_AppendVarint wp_EncodeBool wp_RangeSize wp_PutSize wp_DelRangeSize wp_HdrSize wp_RespOpSize
  wp_TxnSize wp_RangeAppend wp_PutAppend wp_DelRangeAppend wp_HdrAppend in
theorem ResponseOp.PbModelAppend.wp_proof : ResponseOp.PbModelAppend.spec (GF := GF) (hG := hG) :=
  fun l dq du iv us c b bs cached hl hb =>
    (append_joint wp_AppendTag wp_AppendVarint wp_EncodeBool wp_RangeSize wp_PutSize wp_DelRangeSize wp_HdrSize
      wp_RespOpSize wp_TxnSize wp_RangeAppend wp_PutAppend wp_DelRangeAppend wp_HdrAppend (respOpSize c + 1)).1 c
      (Nat.lt_succ_self _) l dq du iv us b bs cached hl hb

include wp_AppendTag wp_AppendVarint wp_EncodeBool wp_RangeSize wp_PutSize wp_DelRangeSize wp_HdrSize wp_RespOpSize
  wp_TxnSize wp_RangeAppend wp_PutAppend wp_DelRangeAppend wp_HdrAppend in
theorem TxnResponse.PbModelAppend.wp_proof : TxnResponse.PbModelAppend.spec (GF := GF) (hG := hG) :=
  fun l dq d3 du ph s3 ps3 us t b bs cached hl hb =>
    (append_joint wp_AppendTag wp_AppendVarint wp_EncodeBool wp_RangeSize wp_PutSize wp_DelRangeSize wp_HdrSize
      wp_RespOpSize wp_TxnSize wp_RangeAppend wp_PutAppend wp_DelRangeAppend wp_HdrAppend (txnRespSize t + 1)).2 t
      (Nat.lt_succ_self _) l dq d3 du ph s3 ps3 us b bs cached hl hb

variable
    (wp_RangeAppendX : RangeResponse.PbModelAppend.specExact (GF := GF) (hG := hG))
    (wp_PutAppendX : PutResponse.PbModelAppend.specExact (GF := GF) (hG := hG))
    (wp_DelRangeAppendX : DeleteRangeResponse.PbModelAppend.specExact (GF := GF) (hG := hG))

include wp_AppendTag wp_AppendVarint wp_EncodeBool wp_RangeSize wp_PutSize wp_DelRangeSize wp_HdrSize wp_RespOpSize
  wp_TxnSize wp_RangeAppendX wp_PutAppendX wp_DelRangeAppendX wp_HdrAppend in
/-- **Both triples at every size, for contents of size below `N`** (by induction on `N`). -/
private theorem appendX_joint : ∀ N : Nat,
    (∀ c : RespOpC, respOpSize c < N → respOpAppendX (GF := GF) (hG := hG) c) ∧
    (∀ t : TxnRespC, txnRespSize t < N → txnRespAppendX (GF := GF) (hG := hG) t)
  | 0 => ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | N + 1 =>
    ⟨respOpAppendX_step wp_AppendTag wp_AppendVarint wp_RangeSize wp_PutSize wp_DelRangeSize wp_TxnSize
        wp_RangeAppendX wp_PutAppendX wp_DelRangeAppendX N (appendX_joint N).2,
     txnRespAppendX_step wp_AppendTag wp_AppendVarint wp_EncodeBool wp_HdrSize wp_RespOpSize wp_HdrAppend N
       (appendX_joint N).1⟩

include wp_AppendTag wp_AppendVarint wp_EncodeBool wp_RangeSize wp_PutSize wp_DelRangeSize wp_HdrSize wp_RespOpSize
  wp_TxnSize wp_RangeAppendX wp_PutAppendX wp_DelRangeAppendX wp_HdrAppend in
theorem ResponseOp.PbModelAppend.wp_proofExact : ResponseOp.PbModelAppend.specExact (GF := GF) (hG := hG) :=
  fun l dq du iv us c b bs cached hl =>
    (appendX_joint wp_AppendTag wp_AppendVarint wp_EncodeBool wp_RangeSize wp_PutSize wp_DelRangeSize wp_HdrSize
      wp_RespOpSize wp_TxnSize wp_HdrAppend wp_RangeAppendX wp_PutAppendX wp_DelRangeAppendX (respOpSize c + 1)).1 c
      (Nat.lt_succ_self _) l dq du iv us b bs cached hl

include wp_AppendTag wp_AppendVarint wp_EncodeBool wp_RangeSize wp_PutSize wp_DelRangeSize wp_HdrSize wp_RespOpSize
  wp_TxnSize wp_RangeAppendX wp_PutAppendX wp_DelRangeAppendX wp_HdrAppend in
theorem TxnResponse.PbModelAppend.wp_proofExact : TxnResponse.PbModelAppend.specExact (GF := GF) (hG := hG) :=
  fun l dq d3 du ph s3 ps3 us t b bs cached hl =>
    (appendX_joint wp_AppendTag wp_AppendVarint wp_EncodeBool wp_RangeSize wp_PutSize wp_DelRangeSize wp_HdrSize
      wp_RespOpSize wp_TxnSize wp_HdrAppend wp_RangeAppendX wp_PutAppendX wp_DelRangeAppendX (txnRespSize t + 1)).2 t
      (Nat.lt_succ_self _) l dq d3 du ph s3 ps3 us b bs cached hl

end joint

end proof

end EtcdGrove
end Perennial
