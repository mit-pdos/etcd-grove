/-
**`etcdserverpb.RangeStreamResponse` as a protobuf message type at its wire content** (#101 item 7, 2026-12-21;
by the S4.1 recipe, `PbCompactionResponse.lean` with its `Header` replaced): a nested instance with one
sub-message, `RangeResponse` (`PbRangeResponse.lean`), always **frozen** (`rangeRespRoC`, or nil), in the frozen
message and in the owned one alike; the decoder and `Clone` freeze it before handing the message out
(`rangeRespDecSt_freezeRo`). The carrier holds the sub-message's frozen fields (`rangeRespFz`, timeless), the
frozen object its frozen object; both, with the freezing lemma, are `PbTxnResponse.lean`'s (`ResponseOp`'s range
member). The streamed range's reply (`KV/RangeStream`): invariant I-N.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRangeStreamResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbSizeGuard

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.RangeStreamResponse :=
  ⟨etcdserverpb.RangeStreamResponse.ty⟩

theorem pbSchemaOf_rangeStreamResp [GooseExts] [GoGlobalContext] :
    pbSchemaOf etcdserverpb.RangeStreamResponse.ty = [] := by
  unfold pbSchemaOf etcdserverpb.RangeStreamResponse.ty go_etcd_io.raft.v3.raftpb.Entry.ty
    go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty
    go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty
    go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty
    go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
  simp

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-! ## An optional `RangeResponse` field -/

/-- A frozen `RangeResponse` at `p`, or nil (I-N: a streamed range reply's chunk). -/
def optRangeResp (p : Loc) : Option RangeRespC → IProp GF
  | none => iprop(⌜p = null⌝)
  | some r => rangeRespRoC p r

/-- A frozen `RangeResponse`'s fields and unknown fields at `p`, or nil (the carrier's view; I-N). -/
def optRangeRespFz (p : Loc) : Option RangeRespC → IProp GF
  | none => iprop(⌜p = null⌝)
  | some r => rangeRespFz p r

/-- A `RangeResponse` being decoded at `p`, or nil (I-N). -/
def optRangeRespDec (p : Loc) : Option RangeRespC → IProp GF
  | none => iprop(⌜p = null⌝)
  | some r => rangeRespDecSt p r

instance optRangeResp_persistent (p : Loc) (o : Option RangeRespC) : Persistent (optRangeResp (GF := GF) p o) := by
  cases o <;> unfold optRangeResp <;> infer_instance

instance optRangeRespFz_persistent (p : Loc) (o : Option RangeRespC) :
    Persistent (optRangeRespFz (GF := GF) p o) := by
  cases o <;> unfold optRangeRespFz <;> infer_instance

instance optRangeRespFz_timeless (p : Loc) (o : Option RangeRespC) : Timeless (optRangeRespFz (GF := GF) p o) := by
  cases o <;> unfold optRangeRespFz <;> infer_instance

open Iris.ProofMode in
theorem optRangeResp_fz (p : Loc) (o : Option RangeRespC) : optRangeResp (GF := GF) p o ⊢ optRangeRespFz p o := by
  cases o <;> simp only [optRangeResp, optRangeRespFz]
  · iintro H; iexact H
  · iapply rangeRespRoC_fz

open Iris.ProofMode in
theorem optRangeRespFz_agree (p : Loc) (o1 o2 : Option RangeRespC) :
    optRangeRespFz (GF := GF) p o1 ⊢ optRangeRespFz p o2 -∗ ⌜o1.map rangeRespSize = o2.map rangeRespSize⌝ := by
  cases o1 <;> cases o2 <;> unfold optRangeRespFz
  · iintro _ _; ipureintro; rfl
  · unfold rangeRespFz; iintro %h ⟨%h', -⟩; exact absurd h h'
  · unfold rangeRespFz; iintro ⟨%h', -⟩ %h; exact absurd h h'
  · rename_i r1 r2
    iintro H1 H2
    ihave %a := rangeRespFz_agree p r1 r2 $$ H1 H2
    ipureintro; simp [a]

open Iris.ProofMode in
theorem optRangeRespDec_freeze (p : Loc) (o : Option RangeRespC) (hu : ∀ r, o = some r → rangeRespUfValid r)
    (E : CoPset) : optRangeRespDec (GF := GF) p o ⊢ |={E}=> optRangeResp p o := by
  cases ho : o with
  | none => simp only [optRangeRespDec, optRangeResp]; iintro H; imodintro; iexact H
  | some r =>
    simp only [optRangeRespDec, optRangeResp]
    iapply (rangeRespDecSt_freezeRo _ r (hu r ho) E)

/-- An optional `RangeResponse` field's store: a pointer to the sub-message's store, or nil. -/
def optRangeRespTree : Option RangeRespC → VTree
  | none => .leaf #(null : Loc)
  | some r => .ptr etcdserverpb.RangeResponse.ty (rangeRespTree r)

/-! ## The level -/

/-- **The level's visible fields frozen, with its sub-message's frozen fields** (the carrier; I-N). -/
def rangeStreamRespCells (l : Loc) (c : RangeStreamRespC) : IProp GF :=
  iprop(∃ pr : Loc, l.[etcdserverpb.RangeStreamResponse, go!"RangeResponse"] ↦□ pr ∗ optRangeRespFz pr c.resp)

/-- **The level's pointer field frozen, with its frozen sub-message** (I-N). -/
def rangeStreamRespSubs (l : Loc) (c : RangeStreamRespC) : IProp GF :=
  iprop(∃ pr : Loc, l.[etcdserverpb.RangeStreamResponse, go!"RangeResponse"] ↦□ pr ∗ optRangeResp pr c.resp)

instance rangeStreamRespCells_persistent (l : Loc) (c : RangeStreamRespC) :
    Persistent (rangeStreamRespCells (GF := GF) l c) := by
  unfold rangeStreamRespCells; infer_instance

instance rangeStreamRespSubs_persistent (l : Loc) (c : RangeStreamRespC) :
    Persistent (rangeStreamRespSubs (GF := GF) l c) := by
  unfold rangeStreamRespSubs; infer_instance

instance rangeStreamRespCells_timeless (l : Loc) (c : RangeStreamRespC) :
    Timeless (rangeStreamRespCells (GF := GF) l c) := by
  unfold rangeStreamRespCells; infer_instance

open Iris.ProofMode in
theorem rangeStreamRespCells_agree (l : Loc) (c1 c2 : RangeStreamRespC) :
    rangeStreamRespCells (GF := GF) l c1 ⊢ rangeStreamRespCells l c2 -∗
      ⌜c1.resp.map rangeRespSize = c2.resp.map rangeRespSize⌝ := by
  unfold rangeStreamRespCells
  iintro ⟨%pr, H1, Hr⟩ ⟨%pr', H1', Hr'⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H1'
  subst e1
  ihave %a := optRangeRespFz_agree _ _ _ $$ Hr Hr'
  ipureintro; exact a

end defs

open Iris.ProofMode in
instance pbLevelCells_rangeStreamResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.RangeStreamResponse where
  cells l uf n := iprop(∃ c : RangeStreamRespC, rangeStreamRespCells l c ∗
    ⌜c.uf = uf ∧ rangeStreamRespSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := rangeStreamRespCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    unfold rangeStreamRespSize
    rw [Ha, h1.1, h2.1]

theorem pbCells_rangeStreamResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.RangeStreamResponse l uf n =
      iprop(∃ c : RangeStreamRespC, rangeStreamRespCells l c ∗ ⌜c.uf = uf ∧ rangeStreamRespSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*RangeStreamResponse` holding exactly `c`** (I-N: a streamed range reply, frozen). -/
def rangeStreamRespRoC (l : Loc) (c : RangeStreamRespC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ rangeStreamRespSubs l c ∗ pbMsg etcdserverpb.RangeStreamResponse l c.uf ∗
    ⌜ufWire rangeStreamRespSchema c.uf⌝)

instance rangeStreamRespRoC_persistent (l : Loc) (c : RangeStreamRespC) :
    Persistent (rangeStreamRespRoC (GF := GF) l c) := by
  unfold rangeStreamRespRoC; infer_instance

/-- The present sub-message's size caches fresh, for good (I-N). -/
def rangeStreamRespSubFresh (pr : Loc) (c : RangeStreamRespC) : IProp GF :=
  match c.resp with | none => iprop(True) | some r => guardF (rangeRespSize r) (rangeRespFresh pr r)

instance rangeStreamRespSubFresh_persistent (pr : Loc) (c : RangeStreamRespC) :
    Persistent (rangeStreamRespSubFresh (GF := GF) pr c) := by
  unfold rangeStreamRespSubFresh
  rcases c with ⟨_ | _, _⟩ <;> simp only <;> infer_instance

/-- **The size caches of the frozen message and its sub-message fresh, for good** (`pbRangeStreamRespC`'s
`PbCodecOk` witness; I-N). -/
def rangeStreamRespFresh (l : Loc) (c : RangeStreamRespC) : IProp GF :=
  iprop(guardF (rangeStreamRespSize c) (pbFresh etcdserverpb.RangeStreamResponse l c.uf (rangeStreamRespSize c)) ∗
    ∃ pr : Loc, l.[etcdserverpb.RangeStreamResponse, go!"RangeResponse"] ↦□ pr ∗ rangeStreamRespSubFresh pr c)

instance rangeStreamRespFresh_persistent (l : Loc) (c : RangeStreamRespC) :
    Persistent (rangeStreamRespFresh (GF := GF) l c) := by
  unfold rangeStreamRespFresh; infer_instance

open Iris.ProofMode in
theorem rangeStreamRespRoC_cells (l : Loc) (c : RangeStreamRespC) :
    rangeStreamRespRoC (GF := GF) l c ⊢
      pbCells etcdserverpb.RangeStreamResponse l c.uf (rangeStreamRespSize c) := by
  rw [pbCells_rangeStreamResp]
  unfold rangeStreamRespRoC rangeStreamRespSubs
  iintro ⟨-, ⟨%pr, #H1, #Hr⟩, -, -⟩
  iexists c
  isplitl
  · unfold rangeStreamRespCells
    iexists pr
    iframe H1
    iapply optRangeResp_fz; iexact Hr
  ipureintro; exact ⟨rfl, rfl⟩

/-- **An owned `*RangeStreamResponse` holding `c`**, its cache `sc`, its frozen sub-message at `pr` (I-N). -/
def rangeStreamRespOwnP (l : Loc) (c : RangeStreamRespC) (sc : w32) (pr : Loc) : IProp GF :=
  iprop(∃ v : etcdserverpb.RangeStreamResponse, l ↦ v ∗
    ⌜v.RangeResponse' = pr ∧ v.sizeCache' = sc ∧ ufWire rangeStreamRespSchema c.uf⌝ ∗
    optRangeResp pr c.resp ∗ (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- An owned `*RangeStreamResponse` holding `c` (`PbOwned`'s `ownC`, and the decoded object; I-N). -/
def rangeStreamRespOwnC (l : Loc) (c : RangeStreamRespC) : IProp GF :=
  iprop(∃ (sc : w32) (pr : Loc), rangeStreamRespOwnP l c sc pr)

/-- An owned `*RangeStreamResponse` holding `c`, fresh (`PbOwned`'s `ownCFresh`; I-N). -/
def rangeStreamRespOwnFresh (l : Loc) (c : RangeStreamRespC) : IProp GF :=
  iprop(∃ pr : Loc, rangeStreamRespOwnP l c (cacheStore (rangeStreamRespSize c)) pr ∗ rangeStreamRespSubFresh pr c)

/-- Any owned `*RangeStreamResponse` (I-N). -/
def rangeStreamRespAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.RangeStreamResponse, l ↦ v)

/-- **A `*RangeStreamResponse` at `l` holding `c` while it is decoded or merged into**, its sub-message too
(I-N). -/
def rangeStreamRespDecSt (l : Loc) (c : RangeStreamRespC) : IProp GF :=
  iprop(∃ v : etcdserverpb.RangeStreamResponse,
    l ↦ v ∗ optRangeRespDec v.RangeResponse' c.resp ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message, its sub-message frozen**: the owned object. -/
theorem rangeStreamRespDecSt_freeze (l : Loc) (c : RangeStreamRespC) (hu : rangeStreamRespUfValid c) (E : CoPset) :
    rangeStreamRespDecSt (GF := GF) l c ⊢ |={E}=> rangeStreamRespOwnC l c := by
  obtain ⟨hu0, hu1⟩ := hu
  unfold rangeStreamRespDecSt rangeStreamRespOwnC rangeStreamRespOwnP
  iintro ⟨%v, Hl, Hr, HUs, -⟩
  imod (optRangeRespDec_freeze v.RangeResponse' c.resp hu1 E) $$ Hr with Hr
  imodintro
  iexists v.sizeCache', v.RangeResponse', v
  iframe Hl Hr
  isplitr
  · ipureintro; exact ⟨rfl, rfl, hu0⟩
  iexists (DFrac.own 1); iexact HUs

open Iris.ProofMode in
theorem rangeStreamRespDecSt_any (l : Loc) (c : RangeStreamRespC) :
    rangeStreamRespDecSt (GF := GF) l c ⊢ rangeStreamRespAny l := by
  unfold rangeStreamRespDecSt rangeStreamRespAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-- **`src` merged into `c`** (`PbModelMergeFrom`): a present sub-message of `src` merged into `c`'s
(allocated empty if nil), `src`'s unknown fields appended (I-N). -/
def rangeStreamRespMergeC (c src : RangeStreamRespC) : RangeStreamRespC :=
  ⟨match src.resp with
    | none => c.resp | some sr => some (rangeRespMergeC (c.resp.getD rangeRespEmpty) sr),
   c.uf ++ src.uf⟩

theorem rangeStreamRespMergeC_empty (src : RangeStreamRespC) :
    rangeStreamRespMergeC rangeStreamRespEmpty src = src := by
  rcases src with ⟨_ | r, u⟩ <;>
    simp [rangeStreamRespMergeC, rangeStreamRespEmpty, rangeRespMergeC_empty]

/-- **The store of a `RangeStreamResponse`** (`Store.lean`): the present sub-message a pointer to its own
store (`rangeRespTree`), an absent one nil. The unknown fields are not stored (I-N). -/
def rangeStreamRespTree (m : RangeStreamRespC) : VTree :=
  .strct etcdserverpb.RangeStreamResponse.ty
    [(go!"RangeResponse", go.GoType.PointerType etcdserverpb.RangeResponse.ty)]
    [optRangeRespTree m.resp]

/-- The levels of a `RangeStreamResponse`: its own, and the present sub-message's (I-N). -/
def rangeStreamRespLevels (c : RangeStreamRespC) : List (FieldSchema × List w8) :=
  (rangeStreamRespSchema, c.uf) ::
    (match c.resp with | none => [] | some r => rangeRespLevels r)

theorem rangeStreamRespLevels_valid (c : RangeStreamRespC) :
    (∀ p ∈ rangeStreamRespLevels c, ufWire p.1 p.2) ↔ rangeStreamRespUfValid c := by
  rcases c with ⟨_ | r, u⟩
  · simp [rangeStreamRespLevels, rangeStreamRespUfValid]
  · have := rangeRespLevels_valid r
    simp only [rangeStreamRespLevels, rangeStreamRespUfValid, List.mem_cons, forall_eq_or_imp,
      Option.some.injEq, forall_eq', ← this]

open Iris.ProofMode in
theorem rangeStreamRespRoC_valid (l : Loc) (c : RangeStreamRespC) :
    rangeStreamRespRoC (GF := GF) l c ⊢ ⌜rangeStreamRespUfValid c⌝ := by
  unfold rangeStreamRespRoC rangeStreamRespSubs
  iintro ⟨-, ⟨%pr, -, Hr⟩, -, %Hu⟩
  ihave %H1 : ⌜∀ r, c.resp = some r → rangeRespUfValid r⌝ $$ [Hr]
  · cases hr : c.resp with
    | none => ipureintro; intro r e; cases e
    | some r =>
      simp only [optRangeResp]
      ihave %H := rangeRespRoC_valid pr r $$ Hr
      ipureintro; intro r' e; simp only [Option.some.injEq] at e; subst e; exact H
  ipureintro; exact ⟨Hu, H1⟩

open Iris.ProofMode in
/-- **`RangeStreamResponse` at its wire content: the data** (no axiom; I-N). Its model is its content. -/
def pbRangeStreamRespM : PbModelC GF where
  ty := etcdserverpb.RangeStreamResponse.ty
  M := RangeStreamRespC
  ro l m := iprop(∃ c, rangeStreamRespRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := rangeStreamRespDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.RangeStreamResponse))
  dec l m := iprop(∃ c, rangeStreamRespOwnC l c ∗ ⌜id c = m⌝)
  C := RangeStreamRespC
  roC := rangeStreamRespRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := rangeStreamRespLevels
  size := rangeStreamRespSize
  tree := rangeStreamRespTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := rangeStreamRespRoC_valid l c $$ H
    ipureintro
    exact (rangeStreamRespLevels_valid c).2 Hu
  decC := rangeStreamRespOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`RangeStreamResponse`'s encoder**: `rangeStreamRespEnc`, its `enc_ok` the round trip (a theorem: no axiom;
I-N). -/
def pbRangeStreamRespC : PbTypeC GF where
  data := pbRangeStreamRespM
  encd := { enc := rangeStreamRespEnc
            enc_ok := fun c _ hu hs =>
              ⟨rangeStreamRespDecodeC_enc c ((rangeStreamRespLevels_valid c).1 hu) hs,
                rangeStreamRespEnc_length c⟩ }

/-- **`RangeStreamResponse`'s owned predicates** (`PbOwned`, #37 S4.0; I-N). -/
def pbRangeStreamRespO : PbOwned (pbRangeStreamRespC (GF := GF)) where
  ownC := rangeStreamRespOwnC
  ownCFresh := rangeStreamRespOwnFresh
  anyC := rangeStreamRespAny

@[simp] theorem pbEncC_pbRangeStreamRespC (c : RangeStreamRespC) :
    pbEncC (pbRangeStreamRespC (GF := GF)) c = rangeStreamRespEnc c := rfl
@[simp] theorem pbRangeStreamRespC_ty :
    (pbRangeStreamRespC (GF := GF)).data.ty = etcdserverpb.RangeStreamResponse.ty := rfl
@[simp] theorem pbRangeStreamRespC_roC : (pbRangeStreamRespC (GF := GF)).data.roC = rangeStreamRespRoC := rfl
@[simp] theorem pbRangeStreamRespC_size : (pbRangeStreamRespC (GF := GF)).data.size = rangeStreamRespSize := rfl
@[simp] theorem pbRangeStreamRespC_decC (l : Loc) (c : RangeStreamRespC) :
    (pbRangeStreamRespC (GF := GF)).data.decC l c = rangeStreamRespOwnC l c := rfl
@[simp] theorem pbRangeStreamRespC_blank (l : Loc) :
    (pbRangeStreamRespC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.RangeStreamResponse)) := rfl
theorem pbRangeStreamRespC_ufValid (c : RangeStreamRespC) :
    (pbRangeStreamRespC (GF := GF)).data.ufValid c ↔ rangeStreamRespUfValid c := rangeStreamRespLevels_valid c

open Iris.ProofMode in
/-- **A struct literal with a frozen sub-message is an owned `RangeStreamResponse`** (`ownC`'s intro law, as
`compactRespOwnC_intro`): the server builds each chunk so, its `RangeResponse` frozen first. -/
theorem rangeStreamRespOwnC_intro (l : Loc) (v : etcdserverpb.RangeStreamResponse) (o : Option RangeRespC)
    (du : DFrac) (uf : List w8) (hu : ufWire rangeStreamRespSchema uf) :
    l ↦ v ∗ optRangeResp v.RangeResponse' o ∗ v.unknownFields' ↦*{du} uf ⊢
      rangeStreamRespOwnC (GF := GF) l ⟨o, uf⟩ := by
  iintro ⟨Hl, Hr, Hu⟩
  unfold rangeStreamRespOwnC rangeStreamRespOwnP
  iexists v.sizeCache', v.RangeResponse', v
  iframe Hl Hr
  isplitr
  · ipureintro; exact ⟨rfl, rfl, hu⟩
  iexists du; iexact Hu

end defs2

end EtcdPb
end EtcdGrove
end Perennial
