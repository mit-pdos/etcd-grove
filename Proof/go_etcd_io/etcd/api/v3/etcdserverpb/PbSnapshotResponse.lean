/-
**`etcdserverpb.SnapshotResponse` as a protobuf message type at its wire content** (#37 S4.3 batch I, 2026-12-04;
`PbLeaseGrantResponse.lean` with its second `int64` the `bytes` field `Blob`, held as `PutRequest`'s `Key`): a nested
instance with one sub-message, `Header` (`ResponseHeader`), always **frozen** (`hdrRoC`, or nil), the scalar
`RemainingBytes` and the string `Version`, plain values, and the bytes `Blob`: frozen `↦*□` in the frozen message,
at some fraction in the owned one, whole in the decoded one (the decoder and `MergeFrom` store a fresh copy:
`CopyBytesOrNil`, `append([]byte{}, ...)`). A content **marshals** iff its string is valid UTF-8.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbSnapshotResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponse

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.SnapshotResponse :=
  ⟨etcdserverpb.SnapshotResponse.ty⟩

theorem pbSchemaOf_snapshotResp [GooseExts] [GoGlobalContext] :
    pbSchemaOf etcdserverpb.SnapshotResponse.ty = [] := by
  unfold pbSchemaOf etcdserverpb.SnapshotResponse.ty go_etcd_io.raft.v3.raftpb.Entry.ty
    go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty
    go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty
    go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty
    go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
  simp

namespace EtcdPb

open models_lab.pbcodec (utf8Valid)

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **The level's visible fields frozen, with its sub-message's frozen fields** (the carrier). -/
def snapshotRespCells (l : Loc) (c : SnapshotRespC) : IProp GF :=
  iprop(∃ (ph : Loc) (bl : GoSlice), l.[etcdserverpb.SnapshotResponse, go!"Header"] ↦□ ph ∗
    l.[etcdserverpb.SnapshotResponse, go!"RemainingBytes"] ↦□ c.remainingBytes ∗
    l.[etcdserverpb.SnapshotResponse, go!"Blob"] ↦□ bl ∗ bl ↦*□ c.blob ∗
    l.[etcdserverpb.SnapshotResponse, go!"Version"] ↦□ c.version ∗ optHdrFz ph c.header)

/-- **The level's visible fields frozen, with its frozen sub-message.** -/
def snapshotRespSubs (l : Loc) (c : SnapshotRespC) : IProp GF :=
  iprop(∃ (ph : Loc) (bl : GoSlice), l.[etcdserverpb.SnapshotResponse, go!"Header"] ↦□ ph ∗
    l.[etcdserverpb.SnapshotResponse, go!"RemainingBytes"] ↦□ c.remainingBytes ∗
    l.[etcdserverpb.SnapshotResponse, go!"Blob"] ↦□ bl ∗ bl ↦*□ c.blob ∗
    l.[etcdserverpb.SnapshotResponse, go!"Version"] ↦□ c.version ∗ optHdr ph c.header)

instance snapshotRespCells_persistent (l : Loc) (c : SnapshotRespC) :
    Persistent (snapshotRespCells (GF := GF) l c) := by
  unfold snapshotRespCells; infer_instance

instance snapshotRespSubs_persistent (l : Loc) (c : SnapshotRespC) :
    Persistent (snapshotRespSubs (GF := GF) l c) := by
  unfold snapshotRespSubs; infer_instance

instance snapshotRespCells_timeless (l : Loc) (c : SnapshotRespC) :
    Timeless (snapshotRespCells (GF := GF) l c) := by
  unfold snapshotRespCells; infer_instance

open Iris.ProofMode in
theorem snapshotRespCells_agree (l : Loc) (c1 c2 : SnapshotRespC) :
    snapshotRespCells (GF := GF) l c1 ⊢ snapshotRespCells l c2 -∗
      ⌜c1.header = c2.header ∧ c1.remainingBytes = c2.remainingBytes ∧ c1.blob = c2.blob ∧ c1.version = c2.version⌝ := by
  unfold snapshotRespCells
  iintro ⟨%ph, %bl, H1, H2, H3, HB, H4, Hh⟩ ⟨%ph', %bl', H1', H2', H3', HB', H4', Hh'⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H1'
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ H2 H2'
  ihave %eb := typedPointsto_agree_wand _ _ _ _ _ $$ H3 H3'
  subst eb
  ihave %e3 := ownSlice_agree _ _ _ _ _ $$ HB HB'
  ihave %e4 := typedPointsto_agree_wand _ _ _ _ _ $$ H4 H4'
  subst e1
  ihave %a1 := optHdrFz_agree _ _ _ $$ Hh Hh'
  ipureintro; exact ⟨a1, e2, e3, e4⟩

end defs

open Iris.ProofMode in
instance pbLevelCells_snapshotResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.SnapshotResponse where
  cells l uf n := iprop(∃ c : SnapshotRespC, snapshotRespCells l c ∗ ⌜c.uf = uf ∧ snapshotRespSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := snapshotRespCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    unfold snapshotRespSize
    rw [Ha.1, Ha.2.1, Ha.2.2.1, Ha.2.2.2, h1.1, h2.1]

theorem pbCells_snapshotResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.SnapshotResponse l uf n =
      iprop(∃ c : SnapshotRespC, snapshotRespCells l c ∗ ⌜c.uf = uf ∧ snapshotRespSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*SnapshotResponse` holding exactly `c`.** -/
def snapshotRespRoC (l : Loc) (c : SnapshotRespC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ snapshotRespSubs l c ∗ pbMsg etcdserverpb.SnapshotResponse l c.uf ∗
    ⌜ufWire snapshotRespSchema c.uf⌝)

instance snapshotRespRoC_persistent (l : Loc) (c : SnapshotRespC) :
    Persistent (snapshotRespRoC (GF := GF) l c) := by
  unfold snapshotRespRoC; infer_instance

/-- The present sub-message's size cache fresh, for good. -/
def snapshotRespSubFresh (ph : Loc) (c : SnapshotRespC) : IProp GF :=
  match c.header with | none => iprop(True) | some h => hdrFresh ph h

instance snapshotRespSubFresh_persistent (ph : Loc) (c : SnapshotRespC) :
    Persistent (snapshotRespSubFresh (GF := GF) ph c) := by
  unfold snapshotRespSubFresh
  rcases c with ⟨_ | _, _, _, _, _⟩ <;> simp only <;> infer_instance

/-- **The size caches of the frozen message and its sub-message fresh, for good** (`pbSnapshotRespC`'s
`PbCodecOk` witness). -/
def snapshotRespFresh (l : Loc) (c : SnapshotRespC) : IProp GF :=
  iprop(pbFresh etcdserverpb.SnapshotResponse l c.uf (snapshotRespSize c) ∗
    ∃ ph : Loc, l.[etcdserverpb.SnapshotResponse, go!"Header"] ↦□ ph ∗ snapshotRespSubFresh ph c)

instance snapshotRespFresh_persistent (l : Loc) (c : SnapshotRespC) :
    Persistent (snapshotRespFresh (GF := GF) l c) := by
  unfold snapshotRespFresh; infer_instance

open Iris.ProofMode in
theorem snapshotRespRoC_cells (l : Loc) (c : SnapshotRespC) :
    snapshotRespRoC (GF := GF) l c ⊢
      pbCells etcdserverpb.SnapshotResponse l c.uf (snapshotRespSize c) := by
  rw [pbCells_snapshotResp]
  unfold snapshotRespRoC snapshotRespSubs
  iintro ⟨-, ⟨%ph, %bl, #H1, #H2, #H3, #HB, #H4, #Hh⟩, -, -⟩
  iexists c
  isplitl
  · unfold snapshotRespCells
    iexists ph, bl
    iframe H1 H2 H3 HB H4
    iapply optHdr_fz; iexact Hh
  ipureintro; exact ⟨rfl, rfl⟩

/-- **An owned `*SnapshotResponse` holding `c`**, its cache `sc`, its frozen sub-message at `ph`. -/
def snapshotRespOwnP (l : Loc) (c : SnapshotRespC) (sc : w32) (ph : Loc) : IProp GF :=
  iprop(∃ v : etcdserverpb.SnapshotResponse, l ↦ v ∗
    ⌜v.Header' = ph ∧ v.RemainingBytes' = c.remainingBytes ∧ v.Version' = c.version ∧ v.sizeCache' = sc ∧
      ufWire snapshotRespSchema c.uf⌝ ∗
    optHdr ph c.header ∗ (∃ db, v.Blob' ↦*{db} c.blob) ∗ (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- An owned `*SnapshotResponse` holding `c` (`PbOwned`'s `ownC`, and the decoded object). -/
def snapshotRespOwnC (l : Loc) (c : SnapshotRespC) : IProp GF :=
  iprop(∃ (sc : w32) (ph : Loc), snapshotRespOwnP l c sc ph)

/-- An owned `*SnapshotResponse` holding `c`, fresh (`PbOwned`'s `ownCFresh`). -/
def snapshotRespOwnFresh (l : Loc) (c : SnapshotRespC) : IProp GF :=
  iprop(∃ ph : Loc, snapshotRespOwnP l c (cacheStore (snapshotRespSize c)) ph ∗ snapshotRespSubFresh ph c)

/-- Any owned `*SnapshotResponse`. -/
def snapshotRespAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.SnapshotResponse, l ↦ v)

/-- **A `*SnapshotResponse` at `l` holding `c` while it is decoded or merged into**, its sub-message too. -/
def snapshotRespDecSt (l : Loc) (c : SnapshotRespC) : IProp GF :=
  iprop(∃ v : etcdserverpb.SnapshotResponse,
    l ↦ v ∗ optHdrDec v.Header' c.header ∗ ⌜v.RemainingBytes' = c.remainingBytes ∧ v.Version' = c.version⌝ ∗
    v.Blob' ↦* c.blob ∗ v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message, its sub-message frozen**: the owned object. -/
theorem snapshotRespDecSt_freeze (l : Loc) (c : SnapshotRespC) (hu : snapshotRespUfValid c) (E : CoPset) :
    snapshotRespDecSt (GF := GF) l c ⊢ |={E}=> snapshotRespOwnC l c := by
  obtain ⟨hu0, hu1⟩ := hu
  unfold snapshotRespDecSt snapshotRespOwnC snapshotRespOwnP
  iintro ⟨%v, Hl, Hh, %Hd, HB, HUs, -⟩
  ihave Hh' : |={E}=> optHdr (GF := GF) v.Header' c.header $$ [Hh]
  · cases hh : c.header with
    | none => simp only [optHdrDec, optHdr]; iintro; iexact Hh
    | some h =>
      simp only [optHdrDec, optHdr]
      iapply (hdrDecSt_freeze _ h (hu1 h hh) E)
      iexact Hh
  imod Hh' with Hh
  imodintro
  iexists v.sizeCache', v.Header', v
  iframe Hl Hh
  isplitr
  · ipureintro; exact ⟨rfl, Hd.1, Hd.2, rfl, hu0⟩
  isplitl [HB]
  · iexists (DFrac.own 1); iexact HB
  iexists (DFrac.own 1); iexact HUs

open Iris.ProofMode in
theorem snapshotRespDecSt_any (l : Loc) (c : SnapshotRespC) :
    snapshotRespDecSt (GF := GF) l c ⊢ snapshotRespAny l := by
  unfold snapshotRespDecSt snapshotRespAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-- **`src` merged into `c`** (`PbModelMergeFrom`): `src`'s `Header` merged into `c`'s (allocated empty if
nil), a non-zero scalar and a non-empty string overwrite, `src`'s unknown fields appended. -/
def snapshotRespMergeC (c src : SnapshotRespC) : SnapshotRespC :=
  ⟨match src.header with
    | none => c.header | some sh => some (hdrMergeC (c.header.getD hdrEmpty) sh),
   if src.remainingBytes = 0 then c.remainingBytes else src.remainingBytes,
   if src.blob = [] then c.blob else src.blob,
   if src.version = [] then c.version else src.version,
   c.uf ++ src.uf⟩

theorem snapshotRespMergeC_empty (src : SnapshotRespC) :
    snapshotRespMergeC snapshotRespEmpty src = src := by
  rcases src with ⟨_ | h, x, y, e, u⟩ <;>
    by_cases hx : x = 0 <;> by_cases hy : y = [] <;> by_cases he : e = [] <;>
    simp only [snapshotRespMergeC, snapshotRespEmpty, hdrMergeC_empty, hx, hy, he, ite_true, ite_false,
      List.nil_append, Option.getD_none] <;>
    (try subst hx) <;> (try subst hy) <;> (try subst he) <;> rfl

/-- **The store of a `SnapshotResponse`** (`Store.lean`): the present `Header` a pointer to its store,
`RemainingBytes`, `Blob` (`nil` if empty), `Version`. The unknown fields are not stored. -/
def snapshotRespTree (m : SnapshotRespC) : VTree :=
  .strct etcdserverpb.SnapshotResponse.ty
    [(go!"Header", go.GoType.PointerType etcdserverpb.ResponseHeader.ty), (go!"RemainingBytes", go.uint64),
     (go!"Blob", go.GoType.SliceType go.byte), (go!"Version", go.string)]
    [optHdrTree m.header, .leaf #m.remainingBytes, bytesTree go.byte m.blob, .leaf #m.version]

/-- The levels of a `SnapshotResponse`: its own, and its `Header`'s if present. -/
def snapshotRespLevels (c : SnapshotRespC) : List (FieldSchema × List w8) :=
  (snapshotRespSchema, c.uf) ::
    (match c.header with | none => [] | some h => [(respHeaderSchema, h.uf)])

theorem snapshotRespLevels_valid (c : SnapshotRespC) :
    (∀ p ∈ snapshotRespLevels c, ufWire p.1 p.2) ↔ snapshotRespUfValid c := by
  rcases c with ⟨_ | h, x, y, e, u⟩ <;> simp [snapshotRespLevels, snapshotRespUfValid]

open Iris.ProofMode in
theorem snapshotRespRoC_valid (l : Loc) (c : SnapshotRespC) :
    snapshotRespRoC (GF := GF) l c ⊢ ⌜snapshotRespUfValid c⌝ := by
  unfold snapshotRespRoC snapshotRespSubs
  iintro ⟨-, ⟨%ph, %bl, -, -, -, -, -, Hh⟩, -, %Hu⟩
  ihave %H1 : ⌜∀ h, c.header = some h → ufWire respHeaderSchema h.uf⌝ $$ [Hh]
  · cases hh : c.header with
    | none => ipureintro; intro h e; cases e
    | some h =>
      simp only [optHdr]; unfold hdrRoC
      icases Hh with ⟨-, -, -, %H⟩
      ipureintro; intro h' e; simp only [Option.some.injEq] at e; subst e; exact H
  ipureintro; exact ⟨Hu, H1⟩

open Iris.ProofMode in
/-- **`SnapshotResponse` at its wire content: the data** (no axiom). Its model is its content; it
marshals iff its string is valid UTF-8. -/
def pbSnapshotRespM : PbModelC GF where
  ty := etcdserverpb.SnapshotResponse.ty
  M := SnapshotRespC
  ro l m := iprop(∃ c, snapshotRespRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals m := utf8Valid m.version = true
  wire m bs := snapshotRespDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.SnapshotResponse))
  dec l m := iprop(∃ c, snapshotRespOwnC l c ∗ ⌜id c = m⌝)
  C := SnapshotRespC
  roC := snapshotRespRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := snapshotRespLevels
  size := snapshotRespSize
  tree := snapshotRespTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := snapshotRespRoC_valid l c $$ H
    ipureintro
    exact (snapshotRespLevels_valid c).2 Hu
  decC := snapshotRespOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`SnapshotResponse`'s encoder**: `snapshotRespEnc`, its `enc_ok` the round trip (a theorem: no
axiom), for a content that marshals. -/
def pbSnapshotRespC : PbTypeC GF where
  data := pbSnapshotRespM
  encd := { enc := snapshotRespEnc
            enc_ok := fun c hm hu hs =>
              ⟨snapshotRespDecodeC_enc c ((snapshotRespLevels_valid c).1 hu) hm hs,
                snapshotRespEnc_length c⟩ }

/-- **`SnapshotResponse`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbSnapshotRespO : PbOwned (pbSnapshotRespC (GF := GF)) where
  ownC := snapshotRespOwnC
  ownCFresh := snapshotRespOwnFresh
  anyC := snapshotRespAny

@[simp] theorem pbEncC_pbSnapshotRespC (c : SnapshotRespC) :
    pbEncC (pbSnapshotRespC (GF := GF)) c = snapshotRespEnc c := rfl
@[simp] theorem pbSnapshotRespC_ty :
    (pbSnapshotRespC (GF := GF)).data.ty = etcdserverpb.SnapshotResponse.ty := rfl
@[simp] theorem pbSnapshotRespC_roC : (pbSnapshotRespC (GF := GF)).data.roC = snapshotRespRoC := rfl
@[simp] theorem pbSnapshotRespC_size : (pbSnapshotRespC (GF := GF)).data.size = snapshotRespSize := rfl
@[simp] theorem pbSnapshotRespC_decC (l : Loc) (c : SnapshotRespC) :
    (pbSnapshotRespC (GF := GF)).data.decC l c = snapshotRespOwnC l c := rfl
@[simp] theorem pbSnapshotRespC_blank (l : Loc) :
    (pbSnapshotRespC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.SnapshotResponse)) := rfl
theorem pbSnapshotRespC_ufValid (c : SnapshotRespC) :
    (pbSnapshotRespC (GF := GF)).data.ufValid c ↔ snapshotRespUfValid c := snapshotRespLevels_valid c
theorem pbSnapshotRespC_marshals (c : SnapshotRespC) :
    (pbSnapshotRespC (GF := GF)).data.marshals ((pbSnapshotRespC (GF := GF)).data.modelOf c) ↔
      utf8Valid c.version = true := .rfl

open Iris.ProofMode in
/-- **A struct literal with a frozen sub-message is an owned `SnapshotResponse`** (`ownC`'s intro law,
as `putRespOwnC_intro`): a server builds its reply so, its `Header` frozen first. -/
theorem snapshotRespOwnC_intro (l : Loc) (v : etcdserverpb.SnapshotResponse) (oh : Option HdrC)
    (db du : DFrac) (blob uf : List w8) (hu : ufWire snapshotRespSchema uf) :
    l ↦ v ∗ optHdr v.Header' oh ∗ v.Blob' ↦*{db} blob ∗ v.unknownFields' ↦*{du} uf ⊢
      snapshotRespOwnC (GF := GF) l ⟨oh, v.RemainingBytes', blob, v.Version', uf⟩ := by
  iintro ⟨Hl, Hh, Hb, Hu⟩
  unfold snapshotRespOwnC snapshotRespOwnP
  iexists v.sizeCache', v.Header', v
  iframe Hl Hh
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, hu⟩
  isplitl [Hb]
  · iexists db; iexact Hb
  iexists du; iexact Hu

end defs2

end EtcdPb
end EtcdGrove
end Perennial
