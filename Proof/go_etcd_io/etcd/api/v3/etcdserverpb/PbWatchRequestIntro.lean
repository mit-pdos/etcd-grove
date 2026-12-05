/-
**`WatchRequest` literals, owned and frozen, and the watch requests' freeze laws** (#37 for grpc's #81 K-a S6,
7424210101 and 7424970976; 2026-12-04, pb37-h-intro; as `PbTxnRequestIntro.lean` for `RequestOp`). A client builds a
watch request bottom up: the member from a literal (`watchCreateReqOwnC_intro` &c., in the members' own files), frozen
(`watchCreateReqOwnC_freeze`, `watchCancelReqOwnC_freeze`, `watchProgressReqOwnC_freeze`, here), its oneof wrapper
(`watchReqURo_<member>_intro`), the `WatchRequest` (`watchReqOwnC_intro`; frozen by `watchReqOwnC_freeze`:
`watchReqRoC_intro`). Over the instances' exported predicates (`ownC`, `roC`) and the vocabulary the owned form is
written in (`watchReqURo`). In a module of its own, so that the instances' importers are not rebuilt.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbMsgAllocFrac
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbWatchRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

namespace EtcdPb

section freeze
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

open Iris.ProofMode in
/-- **An owned `WatchCreateRequest` freezes** (`PbOwned`'s `ownC` to `PbModelC`'s `roC`, any mask). -/
theorem watchCreateReqOwnC_freeze (l : Loc) (c : WatchCreateReqC) (E : CoPset) :
    (pbWatchCreateReqO (GF := GF)).ownC l c ⊢ |={E}=> (pbWatchCreateReqC (GF := GF)).data.roC l c := by
  show watchCreateReqOwnC l c ⊢ |={E}=> watchCreateReqRoC l c
  unfold watchCreateReqOwnC watchCreateReqOwnAt watchCreateReqOwnV watchCreateReqRoC watchCreateReqCells watchCreateReqFields
  iintro ⟨%sc, %v, Hl, ⟨⟨%dHk, Hk⟩, ⟨%dHr, Hr⟩, ⟨%dHf, Hf⟩, ⟨%du, HUs⟩, %Hv⟩, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, s1, s2, sr, pn, s3, pk, wi, fr, us, sc'⟩
  simp only at Hv
  obtain ⟨h1, h2, h3, h4, h5, hu0⟩ := Hv
  subst h1 h2 h3 h4 h5
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Key with #F1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ RangeEnd with #F2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ StartRevision with #F3
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ ProgressNotify with #F4
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Filters with #F5
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ PrevKv with #F6
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ WatchId with #F7
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Fragment with #F8
  imod ownSlice_persist _ _ _ $$ Hk with #Hk
  imod ownSlice_persist _ _ _ $$ Hr with #Hr
  imod ownSlice_persist _ _ _ $$ Hf with #Hf
  imod pbMsg_alloc_frac etcdserverpb.WatchCreateRequest l st _ us c.uf du E
    (by show ufWire (pbSchemaOf etcdserverpb.WatchCreateRequest.ty) c.uf
        rw [pbSchemaOf_watchCreateReq]; exact ufWire_toNil hu0) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iexists s1, s2, s3
    iframe F1 F2 F3 F4 F5 F6 F7 F8 Hk Hr Hf
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **An owned `WatchCancelRequest` freezes** (`PbOwned`'s `ownC` to `PbModelC`'s `roC`, any mask). -/
theorem watchCancelReqOwnC_freeze (l : Loc) (c : WatchCancelReqC) (E : CoPset) :
    (pbWatchCancelReqO (GF := GF)).ownC l c ⊢ |={E}=> (pbWatchCancelReqC (GF := GF)).data.roC l c := by
  show watchCancelReqOwnC l c ⊢ |={E}=> watchCancelReqRoC l c
  unfold watchCancelReqOwnC watchCancelReqOwnAt watchCancelReqOwnV watchCancelReqRoC watchCancelReqCells watchCancelReqFields
  iintro ⟨%sc, %v, Hl, ⟨⟨%du, HUs⟩, %Hv⟩, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, wi, us, sc'⟩
  simp only at Hv
  obtain ⟨h1, hu0⟩ := Hv
  subst h1
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ WatchId with #F1
  imod pbMsg_alloc_frac etcdserverpb.WatchCancelRequest l st _ us c.uf du E
    (by show ufWire (pbSchemaOf etcdserverpb.WatchCancelRequest.ty) c.uf
        rw [pbSchemaOf_watchCancelReq]; exact ufWire_toNil hu0) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iexact F1
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **An owned `WatchProgressRequest` freezes** (`PbOwned`'s `ownC` to `PbModelC`'s `roC`, any mask). -/
theorem watchProgressReqOwnC_freeze (l : Loc) (c : WatchProgressReqC) (E : CoPset) :
    (pbWatchProgressReqO (GF := GF)).ownC l c ⊢ |={E}=> (pbWatchProgressReqC (GF := GF)).data.roC l c := by
  show watchProgressReqOwnC l c ⊢ |={E}=> watchProgressReqRoC l c
  unfold watchProgressReqOwnC watchProgressReqOwnAt watchProgressReqOwnV watchProgressReqRoC watchProgressReqCells watchProgressReqFields
  iintro ⟨%sc, %v, Hl, ⟨⟨%du, HUs⟩, %hu0⟩, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, us, sc'⟩
  iStructNamed Hl
  imod pbMsg_alloc_frac etcdserverpb.WatchProgressRequest l st _ us c.uf du E
    (by show ufWire (pbSchemaOf etcdserverpb.WatchProgressRequest.ty) c.uf
        rw [pbSchemaOf_watchProgressReq]; exact ufWire_toNil hu0) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · ipureintro; trivial
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **An owned `WatchRequest` freezes** (`PbOwned`'s `ownC` to `PbModelC`'s `roC`, any mask). -/
theorem watchReqOwnC_freeze (l : Loc) (c : WatchReqC) (E : CoPset) :
    (pbWatchReqO (GF := GF)).ownC l c ⊢ |={E}=> (pbWatchReqC (GF := GF)).data.roC l c := by
  show watchReqOwnC l c ⊢ |={E}=> watchReqRoC l c
  unfold watchReqOwnC watchReqOwnP watchReqRoC
  iintro ⟨%sc, %iv, %v, Hl, %Hv, Hr, %du, HUs⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, iv', us, sc'⟩
  simp only at Hv
  obtain ⟨h1, h2, hu0⟩ := Hv
  subst h1 h2
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ RequestUnion with #F1
  imod pbMsg_alloc_frac etcdserverpb.WatchRequest l st _ us c.uf du E
    (by show ufWire (pbSchemaOf etcdserverpb.WatchRequest.ty) c.uf
        rw [pbSchemaOf_watchReq]; exact ufWire_toNil hu0) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitl [Hr]
  · iexists iv'
    iframe F1 Hr
  iframe Hpb
  ipureintro; exact hu0

end freeze

section intro
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

open Iris.ProofMode in
/-- **A nil `RequestUnion` is the oneof holding no member** (`watchReqURo`). -/
theorem watchReqURo_none_intro : ⊢ watchReqURo (GF := GF) interface.nil none := by
  simp only [watchReqURo]
  ipureintro; trivial

open Iris.ProofMode in
/-- **A `WatchRequest_CreateRequest` wrapper literal, its member frozen, is the oneof frozen at `create`**
(`watchReqURo`). -/
theorem watchReqURo_create_intro (w : Loc) (wv : etcdserverpb.WatchRequest_CreateRequest) (r : WatchCreateReqC) :
    w ↦ wv ∗ watchCreateReqRoC (GF := GF) wv.CreateRequest' r ⊢
      |==> watchReqURo (interface.mkOk watchReqTyC #w) (some (.create r)) := by
  iintro ⟨Hw, Hr⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hw with ⟨Hw, %Hw0⟩
  iStructNamed Hw
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ CreateRequest with #F
  imodintro
  simp only [watchReqURo]
  iexists w, wv.CreateRequest'
  iframe F Hr
  ipureintro; exact ⟨rfl, Hw0⟩

open Iris.ProofMode in
/-- **A `WatchRequest_CancelRequest` wrapper literal, its member frozen, is the oneof frozen at `cancel`**
(`watchReqURo`). -/
theorem watchReqURo_cancel_intro (w : Loc) (wv : etcdserverpb.WatchRequest_CancelRequest) (r : WatchCancelReqC) :
    w ↦ wv ∗ watchCancelReqRoC (GF := GF) wv.CancelRequest' r ⊢
      |==> watchReqURo (interface.mkOk watchReqTyX #w) (some (.cancel r)) := by
  iintro ⟨Hw, Hr⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hw with ⟨Hw, %Hw0⟩
  iStructNamed Hw
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ CancelRequest with #F
  imodintro
  simp only [watchReqURo]
  iexists w, wv.CancelRequest'
  iframe F Hr
  ipureintro; exact ⟨rfl, Hw0⟩

open Iris.ProofMode in
/-- **A `WatchRequest_ProgressRequest` wrapper literal, its member frozen, is the oneof frozen at `progress`**
(`watchReqURo`). -/
theorem watchReqURo_progress_intro (w : Loc) (wv : etcdserverpb.WatchRequest_ProgressRequest)
    (r : WatchProgressReqC) :
    w ↦ wv ∗ watchProgressReqRoC (GF := GF) wv.ProgressRequest' r ⊢
      |==> watchReqURo (interface.mkOk watchReqTyP #w) (some (.progress r)) := by
  iintro ⟨Hw, Hr⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hw with ⟨Hw, %Hw0⟩
  iStructNamed Hw
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ ProgressRequest with #F
  imodintro
  simp only [watchReqURo]
  iexists w, wv.ProgressRequest'
  iframe F Hr
  ipureintro; exact ⟨rfl, Hw0⟩

open Iris.ProofMode in
/-- **A `WatchRequest` literal is owned** (`PbOwned`'s `ownC`): its member frozen (`watchReqURo`, e.g. by
`watchReqURo_<member>_intro`), its unknown fields at any fraction and valid. -/
theorem watchReqOwnC_intro (l : Loc) (v : etcdserverpb.WatchRequest) (c : WatchReqC) (du : DFrac)
    (hu : ufWire watchReqSchema c.uf) :
    l ↦ v ∗ watchReqURo (GF := GF) v.RequestUnion' c.req ∗ v.unknownFields' ↦*{du} c.uf ⊢
      (pbWatchReqO (GF := GF)).ownC l c := by
  show _ ⊢ watchReqOwnC l c
  unfold watchReqOwnC watchReqOwnP
  iintro ⟨Hl, Hr, HUs⟩
  iexists v.sizeCache', v.RequestUnion', v
  iframe Hl Hr
  isplitr
  · ipureintro; exact ⟨rfl, rfl, hu⟩
  iexists du; iexact HUs

open Iris.ProofMode in
/-- **A `WatchRequest` literal, frozen** (`watchReqOwnC_intro`, then `watchReqOwnC_freeze`). -/
theorem watchReqRoC_intro (l : Loc) (v : etcdserverpb.WatchRequest) (c : WatchReqC) (du : DFrac)
    (hu : ufWire watchReqSchema c.uf) (E : CoPset) :
    l ↦ v ∗ watchReqURo (GF := GF) v.RequestUnion' c.req ∗ v.unknownFields' ↦*{du} c.uf ⊢
      |={E}=> (pbWatchReqC (GF := GF)).data.roC l c :=
  (watchReqOwnC_intro l v c du hu).trans (watchReqOwnC_freeze l c E)

end intro

/-! ## Eliminations: what the server reads of a decoded request (#37 E5, E6, for grpc's Watch S-B, #81 7432493365) -/

section elim
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

open Iris.ProofMode in
/-- **A decoded request holding a create request** (#37 E5): not nil, its `RequestUnion` read-only at a non-nil
`*WatchRequest_CreateRequest` wrapper, whose field is read-only at the owned create request
(`watchCreateReqOwnC`, opened by `watchCreateReqOwnC_elim`). -/
theorem watchReqSrv_create_elim (l : Loc) (c : WatchReqC) (r : WatchCreateReqC) (h : c.req = some (.create r)) :
    watchReqSrv (GF := GF) l c ⊢ ⌜l ≠ null⌝ ∗ ∃ (iv : GoInterface) (w q : Loc),
      l.[etcdserverpb.WatchRequest, go!"RequestUnion"] ↦□ iv ∗ ⌜iv = interface.mkOk watchReqTyC #w ∧ w ≠ null⌝ ∗
      w.[etcdserverpb.WatchRequest_CreateRequest, go!"CreateRequest"] ↦□ q ∗ watchCreateReqOwnC q r := by
  have e1 : (pbWatchCreateReqO (GF := GF)).ownC = watchCreateReqOwnC := rfl
  unfold watchReqSrv
  rw [h]
  simp only [watchReqUSrv, e1]
  iintro ⟨%Hl, %iv, HR, %w, %q, %hw, HW, HQ⟩
  isplitr
  · ipureintro; exact Hl
  iexists iv, w, q
  iframe HR HW HQ
  ipureintro; exact hw

open Iris.ProofMode in
/-- **A decoded request holding a cancel request** (#37 E5): its member frozen (`watchCancelReqRoC`, read by
`watchCancelReqRoC_fields`). -/
theorem watchReqSrv_cancel_elim (l : Loc) (c : WatchReqC) (r : WatchCancelReqC) (h : c.req = some (.cancel r)) :
    watchReqSrv (GF := GF) l c ⊢ ⌜l ≠ null⌝ ∗ ∃ (iv : GoInterface) (w q : Loc),
      l.[etcdserverpb.WatchRequest, go!"RequestUnion"] ↦□ iv ∗ ⌜iv = interface.mkOk watchReqTyX #w ∧ w ≠ null⌝ ∗
      w.[etcdserverpb.WatchRequest_CancelRequest, go!"CancelRequest"] ↦□ q ∗ watchCancelReqRoC q r := by
  have e2 : (pbWatchCancelReqC (GF := GF)).data.roC = watchCancelReqRoC := rfl
  unfold watchReqSrv
  rw [h]
  simp only [watchReqUSrv, e2]
  iintro ⟨%Hl, %iv, HR, %w, %q, %hw, HW, HQ⟩
  isplitr
  · ipureintro; exact Hl
  iexists iv, w, q
  iframe HR HW HQ
  ipureintro; exact hw

open Iris.ProofMode in
/-- **A decoded request holding a progress request** (#37 E5): its member frozen (`watchProgressReqRoC`, read by
`watchProgressReqRoC_nn`). -/
theorem watchReqSrv_progress_elim (l : Loc) (c : WatchReqC) (r : WatchProgressReqC)
    (h : c.req = some (.progress r)) :
    watchReqSrv (GF := GF) l c ⊢ ⌜l ≠ null⌝ ∗ ∃ (iv : GoInterface) (w q : Loc),
      l.[etcdserverpb.WatchRequest, go!"RequestUnion"] ↦□ iv ∗ ⌜iv = interface.mkOk watchReqTyP #w ∧ w ≠ null⌝ ∗
      w.[etcdserverpb.WatchRequest_ProgressRequest, go!"ProgressRequest"] ↦□ q ∗ watchProgressReqRoC q r := by
  have e3 : (pbWatchProgressReqC (GF := GF)).data.roC = watchProgressReqRoC := rfl
  unfold watchReqSrv
  rw [h]
  simp only [watchReqUSrv, e3]
  iintro ⟨%Hl, %iv, HR, %w, %q, %hw, HW, HQ⟩
  isplitr
  · ipureintro; exact Hl
  iexists iv, w, q
  iframe HR HW HQ
  ipureintro; exact hw

open Iris.ProofMode in
/-- **A decoded request with no member** (#37 E5): its `RequestUnion` read-only at `nil`. -/
theorem watchReqSrv_none_elim (l : Loc) (c : WatchReqC) (h : c.req = none) :
    watchReqSrv (GF := GF) l c ⊢ ⌜l ≠ null⌝ ∗ ∃ iv : GoInterface,
      l.[etcdserverpb.WatchRequest, go!"RequestUnion"] ↦□ iv ∗ ⌜iv = interface.nil⌝ := by
  unfold watchReqSrv
  rw [h]
  simp only [watchReqUSrv]
  iintro ⟨%Hl, %iv, HR, %hv⟩
  isplitr
  · ipureintro; exact Hl
  iexists iv
  iframe HR
  ipureintro; exact hv

open Iris.ProofMode in
/-- **An owned `WatchCreateRequest`, opened** (#37 E6; the converse of `watchCreateReqOwnC_intro`): the struct
owned, its bytes fields' and unknown fields' bytes at some fractions, its scalars `r`'s, its unknown fields valid.
The server rewrites `Key`/`RangeEnd` (`watch.go`'s `creq.Key = []byte{0}`) through it. -/
theorem watchCreateReqOwnC_elim (q : Loc) (r : WatchCreateReqC) :
    watchCreateReqOwnC (GF := GF) q r ⊢ ∃ (v : etcdserverpb.WatchCreateRequest) (d1 d2 d3 du : DFrac),
      q ↦ v ∗ v.Key' ↦*{d1} r.key ∗ v.RangeEnd' ↦*{d2} r.rangeEnd ∗ v.Filters' ↦*{d3} r.filters ∗
      v.unknownFields' ↦*{du} r.uf ∗
      ⌜v.StartRevision' = r.startRevision ∧ v.ProgressNotify' = r.progressNotify ∧ v.PrevKv' = r.prevKv ∧
        v.WatchId' = r.watchId ∧ v.Fragment' = r.fragment ∧ ufWire watchCreateReqSchema r.uf⌝ := by
  unfold watchCreateReqOwnC watchCreateReqOwnAt watchCreateReqOwnV
  iintro ⟨%sc, %v, Hl, ⟨⟨%d1, H1⟩, ⟨%d2, H2⟩, ⟨%d3, H3⟩, ⟨%du, Hu⟩, %Hs⟩, -⟩
  iexists v, d1, d2, d3, du
  isplitl [Hl]
  · iexact Hl
  isplitl [H1]
  · iexact H1
  isplitl [H2]
  · iexact H2
  isplitl [H3]
  · iexact H3
  isplitl [Hu]
  · iexact Hu
  ipureintro; exact Hs

open Iris.ProofMode in
/-- **A frozen `WatchCancelRequest`'s field**: not nil, its `WatchId` read-only at `r`'s (what the server reads,
with `watchReqSrv_cancel_elim`). -/
theorem watchCancelReqRoC_fields (q : Loc) (r : WatchCancelReqC) :
    watchCancelReqRoC (GF := GF) q r ⊢ ⌜q ≠ null⌝ ∗ q.[etcdserverpb.WatchCancelRequest, go!"WatchId"] ↦□ r.watchId := by
  unfold watchCancelReqRoC watchCancelReqCells watchCancelReqFields
  iintro ⟨%Hq, H, -, -⟩
  isplitr
  · ipureintro; exact Hq
  iexact H

open Iris.ProofMode in
/-- **A frozen `WatchProgressRequest` is not nil** (it has no visible field). -/
theorem watchProgressReqRoC_nn (q : Loc) (r : WatchProgressReqC) :
    watchProgressReqRoC (GF := GF) q r ⊢ ⌜q ≠ null⌝ := by
  unfold watchProgressReqRoC
  iintro ⟨%Hq, -, -, -⟩
  ipureintro; exact Hq

end elim

end EtcdPb
end EtcdGrove
end Perennial
