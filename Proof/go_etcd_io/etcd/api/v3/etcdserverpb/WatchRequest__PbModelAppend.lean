/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/WatchRequest__PbModelAppend.lean` (#37 S4.3 batch G):
`RequestOp`'s (`RequestOp__PbModelAppend.lean`, batch E) without the recursion: the member's record (the oneof's
`switch`, joined), the member appended through its frozen object (`*AppendRo`: its fields `↦□`), its size by its
own `PbModelSize(cached)`, under its witness when cached; then the unknown fields.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.WatchRequest__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.WatchCreateRequest__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.WatchCancelRequest__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.WatchProgressRequest__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.WatchCreateRequest__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.WatchCancelRequest__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.WatchProgressRequest__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbWatchRequest
public import Net.Spec.models_lab.pbcodec.AppendTag
public import Net.Spec.models_lab.pbcodec.AppendVarint
public import Net.Proof.models_lab.pbcodec.WireDefs
public import Proof.go_etcd_io.raft.v3.PbEncLoop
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

/-! ## A frozen member appended -/

theorem watchCreateReqAppendRo (wp_Append : WatchCreateRequest.PbModelAppend.spec (GF := GF) (hG := hG)) (q : Loc)
    (r : WatchCreateReqC) (b : GoSlice) (bs : List w8) (cached : Bool) :
    {{ watchCreateReqRoC (GF := GF) q r ∗ b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
      (App (App (Val (q @!! go.GoType.PointerType etcdserverpb.WatchCreateRequest.ty @!! go!"PbModelAppend"))
        (Val #b)) (Val #cached))
    {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
        b' ↦* (bs ++ watchCreateReqEnc r) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }} := by
  wp_start_folded as ⟨#Hro, Hb, Hcap⟩
  iunfold watchCreateReqRoC at Hro
  icases Hro with ⟨%Hq, #Hc, #Hpb, -⟩
  iunfold watchCreateReqCells at Hc
  icases Hc with ⟨%s1, %s2, %s3, #Hf, #H1, #H2, #H3⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  wp_apply (wp_Append q DFrac.discard DFrac.discard DFrac.discard DFrac.discard DFrac.discard s1 s2 s3 us r b bs
      cached Hq) $$ [$Hf $H1 $H2 $H3 $HU $HUs $Hb $Hcap]
    as %b' ⟨-, -, -, -, -, -, Hb, Hcap, Hk⟩
  iapply HΦ
  iframe

theorem watchCancelReqAppendRo (wp_Append : WatchCancelRequest.PbModelAppend.spec (GF := GF) (hG := hG)) (q : Loc)
    (r : WatchCancelReqC) (b : GoSlice) (bs : List w8) (cached : Bool) :
    {{ watchCancelReqRoC (GF := GF) q r ∗ b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
      (App (App (Val (q @!! go.GoType.PointerType etcdserverpb.WatchCancelRequest.ty @!! go!"PbModelAppend"))
        (Val #b)) (Val #cached))
    {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
        b' ↦* (bs ++ watchCancelReqEnc r) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }} := by
  wp_start_folded as ⟨#Hro, Hb, Hcap⟩
  iunfold watchCancelReqRoC at Hro
  icases Hro with ⟨%Hq, #Hc, #Hpb, -⟩
  iunfold watchCancelReqCells at Hc
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  wp_apply (wp_Append q DFrac.discard DFrac.discard us r b bs cached Hq) $$ [$Hc $HU $HUs $Hb $Hcap]
    as %b' ⟨-, -, -, Hb, Hcap, Hk⟩
  iapply HΦ
  iframe

theorem watchProgressReqAppendRo (wp_Append : WatchProgressRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (q : Loc) (r : WatchProgressReqC) (b : GoSlice) (bs : List w8) (cached : Bool) :
    {{ watchProgressReqRoC (GF := GF) q r ∗ b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
      (App (App (Val (q @!! go.GoType.PointerType etcdserverpb.WatchProgressRequest.ty @!! go!"PbModelAppend"))
        (Val #b)) (Val #cached))
    {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
        b' ↦* (bs ++ watchProgressReqEnc r) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }} := by
  wp_start_folded as ⟨#Hro, Hb, Hcap⟩
  iunfold watchProgressReqRoC at Hro
  icases Hro with ⟨%Hq, #Hc, #Hpb, -⟩
  iunfold watchProgressReqCells at Hc
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  wp_apply (wp_Append q DFrac.discard DFrac.discard us r b bs cached Hq) $$ [$Hc $HU $HUs $Hb $Hcap]
    as %b' ⟨-, -, -, Hb, Hcap, Hk⟩
  iapply HΦ
  iframe

/-! ## The triples, one content at a time -/

/-- `WatchRequest.PbModelAppend.spec` at one content. -/
abbrev watchReqAppendT (c : WatchReqC) : Prop :=
  ∀ (l : Loc) (dq du : DFrac) (iv : GoInterface) (us : GoSlice) (b : GoSlice) (bs : List w8) (cached : Bool),
  l ≠ null → bs.length + watchReqSize c < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[etcdserverpb.WatchRequest, go!"RequestUnion"] ↦{dq} iv ∗ watchReqURo iv c.req ∗
      (if cached then watchReqUFresh iv c.req else True) ∗
      l.[etcdserverpb.WatchRequest, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.WatchRequest.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      l.[etcdserverpb.WatchRequest, go!"RequestUnion"] ↦{dq} iv ∗
      l.[etcdserverpb.WatchRequest, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b' ↦* (bs ++ watchReqEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

theorem watchReqAp_uint_nat_of_sint (X : w64) (n : Nat) (h : sint.Z X = n) : uint.nat X = n := by word

/-! ## The proof -/

set_option maxHeartbeats 400000000 in
theorem watchReqAppend_one
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_CreateSize : WatchCreateRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_CancelSize : WatchCancelRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_ProgressSize : WatchProgressRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_CreateAppend : WatchCreateRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_CancelAppend : WatchCancelRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_ProgressAppend : WatchProgressRequest.PbModelAppend.spec (GF := GF) (hG := hG))
 :
    ∀ c : WatchReqC, watchReqAppendT (GF := GF) (hG := hG) c := by
  intro c l dq du iv us b bs cached Hl hbnd
  rcases c with ⟨o, u⟩
  wp_start as ⟨HR, #HO, #Hmf, HU, HUs, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  -- the member: the type switch, joined
  wp_join iprop(∃ bc : GoSlice, "b" ∷ b_ptr ↦ bc ∗ "Hb" ∷ bc ↦* (bs ++ watchReqUEnc o) ∗
      "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hkp" ∷ sliceKeep w8 b bc ∗ "m" ∷ m_ptr ↦ l ∗
      "cached" ∷ (∃ cv : Bool, cached_ptr ↦ cv) ∗
      "HR" ∷ l.[etcdserverpb.WatchRequest, go!"RequestUnion"] ↦{dq} iv) at next
    with [b m cached HR Hb Hcap Hkp] as ⟨%bc, b, Hb, Hcap, Hkp, m, cached, HR⟩
  rcases o with _ | (r | r | r)
  · simp only [watchReqURo]
    icases HO with %hiv
    subst hiv
    wp_auto
    first | wp_join_done | skip
    ihave cached : (∃ cv : Bool, cached_ptr ↦ cv) $$ [cached]
    · iexists _; iexact cached
    iexists _
    try simp only [watchReqUEnc, List.append_nil]
    iframe
    try iexact Hkp
  · simp only [watchReqURo]
    icases HO with ⟨%w, %q, %hiv, #HW, #HQ⟩
    rcases hiv with ⟨hiv, hw⟩
    ihave #Hqf := watchReqSz_get_create iv r w q hiv cached $$ HW Hmf
    subst hiv
    have hsz : watchCreateReqSize r < 2 ^ 48 := by
      have := msgLen_gt (watchCreateReqSize r); simp only [watchReqSize, watchReqUSize, msgLen] at hbnd ⊢; omega
    wp_auto
    simp only [decide_eq_false hw]
    wp_auto
    wp_apply (wp_CreateSize q r cached cached) $$ [$Hpkg $HQ $Hqf] as %k ⟨%Hk, -⟩
    have hk : sint.Z k = watchCreateReqSize r := Hk (by cases cached <;> simp) (by omega)
    try wp_auto
    wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hkp $Hk1']
    wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hkp $Hk1']
    ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
    try wp_auto
    wp_apply (watchCreateReqAppendRo wp_CreateAppend q r b2 _ cached) $$ [$HQ $Hb $Hcap] as %b3 ⟨Hb, Hcap, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hkp $Hk1']
    ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
    try wp_auto
    have hlen : (watchCreateReqEnc r).length = watchCreateReqSize r := watchCreateReqEnc_length _
    simp only [List.length_append, hlen] at Hb2l Hb3l
    wp_if_destruct
    all_goals first
      | (exfalso; word)
      | (try wp_auto)
    first | wp_join_done | skip
    ihave cached : (∃ cv : Bool, cached_ptr ↦ cv) $$ [cached]
    · iexists _; iexact cached
    iexists _
    rw [watchReqAp_uint_nat_of_sint _ _ hk]
    simp only [watchReqUEnc, msgRec, List.append_assoc]
    iframe
  · simp only [watchReqURo]
    icases HO with ⟨%w, %q, %hiv, #HW, #HQ⟩
    rcases hiv with ⟨hiv, hw⟩
    ihave #Hqf := watchReqSz_get_cancel iv r w q hiv cached $$ HW Hmf
    subst hiv
    have hsz : watchCancelReqSize r < 2 ^ 48 := by
      have := msgLen_gt (watchCancelReqSize r); simp only [watchReqSize, watchReqUSize, msgLen] at hbnd ⊢; omega
    wp_auto
    simp only [decide_eq_false hw]
    wp_auto
    wp_apply (wp_CancelSize q r cached cached) $$ [$Hpkg $HQ $Hqf] as %k ⟨%Hk, -⟩
    have hk : sint.Z k = watchCancelReqSize r := Hk (by cases cached <;> simp) (by omega)
    try wp_auto
    wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hkp $Hk1']
    wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hkp $Hk1']
    ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
    try wp_auto
    wp_apply (watchCancelReqAppendRo wp_CancelAppend q r b2 _ cached) $$ [$HQ $Hb $Hcap] as %b3 ⟨Hb, Hcap, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hkp $Hk1']
    ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
    try wp_auto
    have hlen : (watchCancelReqEnc r).length = watchCancelReqSize r := watchCancelReqEnc_length _
    simp only [List.length_append, hlen] at Hb2l Hb3l
    wp_if_destruct
    all_goals first
      | (exfalso; word)
      | (try wp_auto)
    first | wp_join_done | skip
    ihave cached : (∃ cv : Bool, cached_ptr ↦ cv) $$ [cached]
    · iexists _; iexact cached
    iexists _
    rw [watchReqAp_uint_nat_of_sint _ _ hk]
    simp only [watchReqUEnc, msgRec, List.append_assoc]
    iframe
  · simp only [watchReqURo]
    icases HO with ⟨%w, %q, %hiv, #HW, #HQ⟩
    rcases hiv with ⟨hiv, hw⟩
    ihave #Hqf := watchReqSz_get_progress iv r w q hiv cached $$ HW Hmf
    subst hiv
    have hsz : watchProgressReqSize r < 2 ^ 48 := by
      have := msgLen_gt (watchProgressReqSize r); simp only [watchReqSize, watchReqUSize, msgLen] at hbnd ⊢; omega
    wp_auto
    simp only [decide_eq_false hw]
    wp_auto
    wp_apply (wp_ProgressSize q r cached cached) $$ [$Hpkg $HQ $Hqf] as %k ⟨%Hk, -⟩
    have hk : sint.Z k = watchProgressReqSize r := Hk (by cases cached <;> simp) (by omega)
    try wp_auto
    wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hkp $Hk1']
    wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hkp $Hk1']
    ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
    try wp_auto
    wp_apply (watchProgressReqAppendRo wp_ProgressAppend q r b2 _ cached) $$ [$HQ $Hb $Hcap] as %b3 ⟨Hb, Hcap, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hkp $Hk1']
    ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
    try wp_auto
    have hlen : (watchProgressReqEnc r).length = watchProgressReqSize r := watchProgressReqEnc_length _
    simp only [List.length_append, hlen] at Hb2l Hb3l
    wp_if_destruct
    all_goals first
      | (exfalso; word)
      | (try wp_auto)
    first | wp_join_done | skip
    ihave cached : (∃ cv : Bool, cached_ptr ↦ cv) $$ [cached]
    · iexists _; iexact cached
    iexists _
    rw [watchReqAp_uint_nat_of_sint _ _ hk]
    simp only [watchReqUEnc, msgRec, List.append_assoc]
    iframe
  -- the unknown fields, then the result
  try wp_auto
  wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs, Hk1'⟩
  ihave Hkp := sliceKeep_trans b _ b7 Hwf.1 $$ [$Hkp $Hk1']
  try wp_auto
  iapply HΦ
  rw [watchReqEnc_unfold]
  simp only [List.append_assoc]
  iframe

theorem WatchRequest.PbModelAppend.wp_proof
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_CreateSize : WatchCreateRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_CancelSize : WatchCancelRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_ProgressSize : WatchProgressRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_CreateAppend : WatchCreateRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_CancelAppend : WatchCancelRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_ProgressAppend : WatchProgressRequest.PbModelAppend.spec (GF := GF) (hG := hG)) :
    WatchRequest.PbModelAppend.spec (GF := GF) (hG := hG) :=
  fun l dq du iv us c b bs cached hl hb =>
    watchReqAppend_one wp_AppendTag wp_AppendVarint wp_CreateSize wp_CancelSize wp_ProgressSize
      wp_CreateAppend wp_CancelAppend wp_ProgressAppend c l dq du iv us b bs cached hl hb

/-! ## At every size (`specExact`): the same path, a member's size known only once compared with what was appended -/

/-- `WatchRequest.PbModelAppend.specExact` at one content. -/
abbrev watchReqAppendExT (c : WatchReqC) : Prop :=
  ∀ (l : Loc) (dq du : DFrac) (iv : GoInterface) (us : GoSlice) (b : GoSlice) (bs : List w8) (cached : Bool),
  l ≠ null →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[etcdserverpb.WatchRequest, go!"RequestUnion"] ↦{dq} iv ∗ watchReqURo iv c.req ∗
      l.[etcdserverpb.WatchRequest, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.WatchRequest.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
      l.[etcdserverpb.WatchRequest, go!"RequestUnion"] ↦{dq} iv ∗
      l.[etcdserverpb.WatchRequest, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      (⌜err = GoInterface.nil⌝ -∗ b' ↦* (bs ++ watchReqEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1)) }}

set_option maxHeartbeats 400000000 in
theorem watchReqAppendEx_one
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_CreateSize : WatchCreateRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_CancelSize : WatchCancelRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_ProgressSize : WatchProgressRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_CreateAppend : WatchCreateRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_CancelAppend : WatchCancelRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_ProgressAppend : WatchProgressRequest.PbModelAppend.spec (GF := GF) (hG := hG))
 :
    ∀ c : WatchReqC, watchReqAppendExT (GF := GF) (hG := hG) c := by
  intro c l dq du iv us b bs cached Hl
  rcases c with ⟨o, u⟩
  wp_start as ⟨HR, #HO, HU, HUs, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  rcases o with _ | (r | r | r)
  · simp only [watchReqURo]
    icases HO with %hiv
    subst hiv
    wp_auto
    try wp_auto
    wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs, Hk1'⟩
    try wp_auto
    iapply HΦ
    iframe HR HU HUs
    iintro -
    rw [watchReqEnc_unfold]
    simp only [watchReqUEnc, msgRec, List.append_assoc, List.nil_append]
    iframe
  · simp only [watchReqURo]
    icases HO with ⟨%w, %q, %hiv, #HW, #HQ⟩
    rcases hiv with ⟨hiv, hw⟩
    subst hiv
    wp_auto
    simp only [decide_eq_false hw]
    wp_auto
    wp_apply (wp_CreateSize q r cached false) $$ [$Hpkg $HQ] as %k ⟨-, -⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    obtain ⟨kv, hkv⟩ : ∃ x, x = k := ⟨_, rfl⟩
    try wp_auto
    wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hkp $Hk1']
    wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hkp $Hk1']
    ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
    try wp_auto
    wp_apply (watchCreateReqAppendRo wp_CreateAppend q r b2 _ cached) $$ [$HQ $Hb $Hcap] as %b3 ⟨Hb, Hcap, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hkp $Hk1']
    ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
    try wp_auto
    have hlen : (watchCreateReqEnc r).length = watchCreateReqSize r := watchCreateReqEnc_length _
    simp only [List.length_append, hlen] at Hb2l Hb3l
    wp_if_destruct
    rotate_left
    · wp_alloc pe as Hpe
      try wp_auto
      iapply HΦ
      iframe
      iintro %He
      simp [interface.mkOk] at He
    have hk : sint.Z kv = watchCreateReqSize r := by
      clear_props_except? [hkv, Hwf, hlen, Hb2l, Hb3l, Hif]; word
    try wp_auto
    try wp_auto
    wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs, Hk1'⟩
    try wp_auto
    iapply HΦ
    iframe HR HU HUs
    iintro -
    rw [watchReqEnc_unfold]
    rw [← hkv, watchReqAp_uint_nat_of_sint _ _ hk]
    simp only [watchReqUEnc, msgRec, List.append_assoc, List.nil_append]
    iframe
  · simp only [watchReqURo]
    icases HO with ⟨%w, %q, %hiv, #HW, #HQ⟩
    rcases hiv with ⟨hiv, hw⟩
    subst hiv
    wp_auto
    simp only [decide_eq_false hw]
    wp_auto
    wp_apply (wp_CancelSize q r cached false) $$ [$Hpkg $HQ] as %k ⟨-, -⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    obtain ⟨kv, hkv⟩ : ∃ x, x = k := ⟨_, rfl⟩
    try wp_auto
    wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hkp $Hk1']
    wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hkp $Hk1']
    ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
    try wp_auto
    wp_apply (watchCancelReqAppendRo wp_CancelAppend q r b2 _ cached) $$ [$HQ $Hb $Hcap] as %b3 ⟨Hb, Hcap, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hkp $Hk1']
    ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
    try wp_auto
    have hlen : (watchCancelReqEnc r).length = watchCancelReqSize r := watchCancelReqEnc_length _
    simp only [List.length_append, hlen] at Hb2l Hb3l
    wp_if_destruct
    rotate_left
    · wp_alloc pe as Hpe
      try wp_auto
      iapply HΦ
      iframe
      iintro %He
      simp [interface.mkOk] at He
    have hk : sint.Z kv = watchCancelReqSize r := by
      clear_props_except? [hkv, Hwf, hlen, Hb2l, Hb3l, Hif]; word
    try wp_auto
    try wp_auto
    wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs, Hk1'⟩
    try wp_auto
    iapply HΦ
    iframe HR HU HUs
    iintro -
    rw [watchReqEnc_unfold]
    rw [← hkv, watchReqAp_uint_nat_of_sint _ _ hk]
    simp only [watchReqUEnc, msgRec, List.append_assoc, List.nil_append]
    iframe
  · simp only [watchReqURo]
    icases HO with ⟨%w, %q, %hiv, #HW, #HQ⟩
    rcases hiv with ⟨hiv, hw⟩
    subst hiv
    wp_auto
    simp only [decide_eq_false hw]
    wp_auto
    wp_apply (wp_ProgressSize q r cached false) $$ [$Hpkg $HQ] as %k ⟨-, -⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    obtain ⟨kv, hkv⟩ : ∃ x, x = k := ⟨_, rfl⟩
    try wp_auto
    wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hkp $Hk1']
    wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hkp $Hk1']
    ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
    try wp_auto
    wp_apply (watchProgressReqAppendRo wp_ProgressAppend q r b2 _ cached) $$ [$HQ $Hb $Hcap] as %b3 ⟨Hb, Hcap, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hkp $Hk1']
    ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
    try wp_auto
    have hlen : (watchProgressReqEnc r).length = watchProgressReqSize r := watchProgressReqEnc_length _
    simp only [List.length_append, hlen] at Hb2l Hb3l
    wp_if_destruct
    rotate_left
    · wp_alloc pe as Hpe
      try wp_auto
      iapply HΦ
      iframe
      iintro %He
      simp [interface.mkOk] at He
    have hk : sint.Z kv = watchProgressReqSize r := by
      clear_props_except? [hkv, Hwf, hlen, Hb2l, Hb3l, Hif]; word
    try wp_auto
    try wp_auto
    wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs, Hk1'⟩
    try wp_auto
    iapply HΦ
    iframe HR HU HUs
    iintro -
    rw [watchReqEnc_unfold]
    rw [← hkv, watchReqAp_uint_nat_of_sint _ _ hk]
    simp only [watchReqUEnc, msgRec, List.append_assoc, List.nil_append]
    iframe

theorem WatchRequest.PbModelAppend.wp_proofExact
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_CreateSize : WatchCreateRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_CancelSize : WatchCancelRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_ProgressSize : WatchProgressRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_CreateAppend : WatchCreateRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_CancelAppend : WatchCancelRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_ProgressAppend : WatchProgressRequest.PbModelAppend.spec (GF := GF) (hG := hG)) :
    WatchRequest.PbModelAppend.specExact (GF := GF) (hG := hG) :=
  fun l dq du iv us c b bs cached hl =>
    watchReqAppendEx_one wp_AppendTag wp_AppendVarint wp_CreateSize wp_CancelSize wp_ProgressSize
      wp_CreateAppend wp_CancelAppend wp_ProgressAppend c l dq du iv us b bs cached hl

end proof

end EtcdGrove
end Perennial
