/-
**`etcdserverpb.HashResponse` as a protobuf message type at its wire content** (#37 S4.3 batch I,
2026-12-04; `PbLeaseKeepAliveResponse.lean` without its `TTL`, its `int64` `ID` the `uint32` `Hash`): a nested
instance with one sub-message, `Header` (`ResponseHeader`, `PbRespHeader.lean`), always **frozen** (`hdrRoC`, or
nil), and the scalar `Hash`, a plain value.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbHashResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponse

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.HashResponse :=
  ⟨etcdserverpb.HashResponse.ty⟩

theorem pbSchemaOf_hashResp [GooseExts] [GoGlobalContext] :
    pbSchemaOf etcdserverpb.HashResponse.ty = [] := by
  unfold pbSchemaOf etcdserverpb.HashResponse.ty go_etcd_io.raft.v3.raftpb.Entry.ty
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

/-- **The level's visible fields frozen, with its sub-message's frozen fields** (the carrier). -/
def hashRespCells (l : Loc) (c : HashRespC) : IProp GF :=
  iprop(∃ ph : Loc, l.[etcdserverpb.HashResponse, go!"Header"] ↦□ ph ∗
    l.[etcdserverpb.HashResponse, go!"Hash"] ↦□ c.hash ∗ optHdrFz ph c.header)

/-- **The level's visible fields frozen, with its frozen sub-message.** -/
def hashRespSubs (l : Loc) (c : HashRespC) : IProp GF :=
  iprop(∃ ph : Loc, l.[etcdserverpb.HashResponse, go!"Header"] ↦□ ph ∗
    l.[etcdserverpb.HashResponse, go!"Hash"] ↦□ c.hash ∗ optHdr ph c.header)

instance hashRespCells_persistent (l : Loc) (c : HashRespC) :
    Persistent (hashRespCells (GF := GF) l c) := by
  unfold hashRespCells; infer_instance

instance hashRespSubs_persistent (l : Loc) (c : HashRespC) :
    Persistent (hashRespSubs (GF := GF) l c) := by
  unfold hashRespSubs; infer_instance

instance hashRespCells_timeless (l : Loc) (c : HashRespC) :
    Timeless (hashRespCells (GF := GF) l c) := by
  unfold hashRespCells; infer_instance

open Iris.ProofMode in
theorem hashRespCells_agree (l : Loc) (c1 c2 : HashRespC) :
    hashRespCells (GF := GF) l c1 ⊢ hashRespCells l c2 -∗
      ⌜c1.header = c2.header ∧ c1.hash = c2.hash⌝ := by
  unfold hashRespCells
  iintro ⟨%ph, H1, H2, Hh⟩ ⟨%ph', H1', H2', Hh'⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H1'
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ H2 H2'
  subst e1
  ihave %a1 := optHdrFz_agree _ _ _ $$ Hh Hh'
  ipureintro; exact ⟨a1, e2⟩

end defs

open Iris.ProofMode in
instance pbLevelCells_hashResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.HashResponse where
  cells l uf n := iprop(∃ c : HashRespC, hashRespCells l c ∗ ⌜c.uf = uf ∧ hashRespSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := hashRespCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    unfold hashRespSize
    rw [Ha.1, Ha.2, h1.1, h2.1]

theorem pbCells_hashResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.HashResponse l uf n =
      iprop(∃ c : HashRespC, hashRespCells l c ∗ ⌜c.uf = uf ∧ hashRespSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*HashResponse` holding exactly `c`.** -/
def hashRespRoC (l : Loc) (c : HashRespC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ hashRespSubs l c ∗ pbMsg etcdserverpb.HashResponse l c.uf ∗
    ⌜ufWire hashRespSchema c.uf⌝)

instance hashRespRoC_persistent (l : Loc) (c : HashRespC) :
    Persistent (hashRespRoC (GF := GF) l c) := by
  unfold hashRespRoC; infer_instance

/-- The present sub-message's size cache fresh, for good. -/
def hashRespSubFresh (ph : Loc) (c : HashRespC) : IProp GF :=
  match c.header with | none => iprop(True) | some h => hdrFresh ph h

instance hashRespSubFresh_persistent (ph : Loc) (c : HashRespC) :
    Persistent (hashRespSubFresh (GF := GF) ph c) := by
  unfold hashRespSubFresh
  rcases c with ⟨_ | _, _, _⟩ <;> simp only <;> infer_instance

/-- **The size caches of the frozen message and its sub-message fresh, for good** (`pbHashRespC`'s
`PbCodecOk` witness). -/
def hashRespFresh (l : Loc) (c : HashRespC) : IProp GF :=
  iprop(pbFresh etcdserverpb.HashResponse l c.uf (hashRespSize c) ∗
    ∃ ph : Loc, l.[etcdserverpb.HashResponse, go!"Header"] ↦□ ph ∗ hashRespSubFresh ph c)

instance hashRespFresh_persistent (l : Loc) (c : HashRespC) :
    Persistent (hashRespFresh (GF := GF) l c) := by
  unfold hashRespFresh; infer_instance

open Iris.ProofMode in
theorem hashRespRoC_cells (l : Loc) (c : HashRespC) :
    hashRespRoC (GF := GF) l c ⊢
      pbCells etcdserverpb.HashResponse l c.uf (hashRespSize c) := by
  rw [pbCells_hashResp]
  unfold hashRespRoC hashRespSubs
  iintro ⟨-, ⟨%ph, #H1, #H2, #Hh⟩, -, -⟩
  iexists c
  isplitl
  · unfold hashRespCells
    iexists ph
    iframe H1 H2
    iapply optHdr_fz; iexact Hh
  ipureintro; exact ⟨rfl, rfl⟩

/-- **An owned `*HashResponse` holding `c`**, its cache `sc`, its frozen sub-message at `ph`. -/
def hashRespOwnP (l : Loc) (c : HashRespC) (sc : w32) (ph : Loc) : IProp GF :=
  iprop(∃ v : etcdserverpb.HashResponse, l ↦ v ∗
    ⌜v.Header' = ph ∧ v.Hash' = c.hash ∧ v.sizeCache' = sc ∧
      ufWire hashRespSchema c.uf⌝ ∗
    optHdr ph c.header ∗ (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- An owned `*HashResponse` holding `c` (`PbOwned`'s `ownC`, and the decoded object). -/
def hashRespOwnC (l : Loc) (c : HashRespC) : IProp GF :=
  iprop(∃ (sc : w32) (ph : Loc), hashRespOwnP l c sc ph)

/-- An owned `*HashResponse` holding `c`, fresh (`PbOwned`'s `ownCFresh`). -/
def hashRespOwnFresh (l : Loc) (c : HashRespC) : IProp GF :=
  iprop(∃ ph : Loc, hashRespOwnP l c (cacheStore (hashRespSize c)) ph ∗ hashRespSubFresh ph c)

/-- Any owned `*HashResponse`. -/
def hashRespAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.HashResponse, l ↦ v)

/-- **A `*HashResponse` at `l` holding `c` while it is decoded or merged into**, its sub-message too. -/
def hashRespDecSt (l : Loc) (c : HashRespC) : IProp GF :=
  iprop(∃ v : etcdserverpb.HashResponse,
    l ↦ v ∗ optHdrDec v.Header' c.header ∗ ⌜v.Hash' = c.hash⌝ ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message, its sub-message frozen**: the owned object. -/
theorem hashRespDecSt_freeze (l : Loc) (c : HashRespC) (hu : hashRespUfValid c) (E : CoPset) :
    hashRespDecSt (GF := GF) l c ⊢ |={E}=> hashRespOwnC l c := by
  obtain ⟨hu0, hu1⟩ := hu
  unfold hashRespDecSt hashRespOwnC hashRespOwnP
  iintro ⟨%v, Hl, Hh, %Hd, HUs, -⟩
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
  · ipureintro; exact ⟨rfl, Hd, rfl, hu0⟩
  iexists (DFrac.own 1); iexact HUs

open Iris.ProofMode in
theorem hashRespDecSt_any (l : Loc) (c : HashRespC) :
    hashRespDecSt (GF := GF) l c ⊢ hashRespAny l := by
  unfold hashRespDecSt hashRespAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-- **`src` merged into `c`** (`PbModelMergeFrom`): `src`'s `Header` merged into `c`'s (allocated empty if
nil), a non-zero scalar overwrites, `src`'s unknown fields appended. -/
def hashRespMergeC (c src : HashRespC) : HashRespC :=
  ⟨match src.header with
    | none => c.header | some sh => some (hdrMergeC (c.header.getD hdrEmpty) sh),
   if src.hash = 0 then c.hash else src.hash,
   c.uf ++ src.uf⟩

theorem hashRespMergeC_empty (src : HashRespC) :
    hashRespMergeC hashRespEmpty src = src := by
  rcases src with ⟨_ | h, x, u⟩ <;>
    by_cases hx : x = 0 <;>
    simp only [hashRespMergeC, hashRespEmpty, hdrMergeC_empty, hx, ite_true, ite_false,
      List.nil_append, Option.getD_none] <;>
    (try subst hx) <;> rfl

/-- **The store of a `HashResponse`** (`Store.lean`): the present `Header` a pointer to its store,
`Hash`. The unknown fields are not stored. -/
def hashRespTree (m : HashRespC) : VTree :=
  .strct etcdserverpb.HashResponse.ty
    [(go!"Header", go.GoType.PointerType etcdserverpb.ResponseHeader.ty), (go!"Hash", go.uint32)]
    [optHdrTree m.header, .leaf #m.hash]

/-- The levels of a `HashResponse`: its own, and its `Header`'s if present. -/
def hashRespLevels (c : HashRespC) : List (FieldSchema × List w8) :=
  (hashRespSchema, c.uf) ::
    (match c.header with | none => [] | some h => [(respHeaderSchema, h.uf)])

theorem hashRespLevels_valid (c : HashRespC) :
    (∀ p ∈ hashRespLevels c, ufWire p.1 p.2) ↔ hashRespUfValid c := by
  rcases c with ⟨_ | h, x, u⟩ <;> simp [hashRespLevels, hashRespUfValid]

open Iris.ProofMode in
theorem hashRespRoC_valid (l : Loc) (c : HashRespC) :
    hashRespRoC (GF := GF) l c ⊢ ⌜hashRespUfValid c⌝ := by
  unfold hashRespRoC hashRespSubs
  iintro ⟨-, ⟨%ph, -, -, Hh⟩, -, %Hu⟩
  ihave %H1 : ⌜∀ h, c.header = some h → ufWire respHeaderSchema h.uf⌝ $$ [Hh]
  · cases hh : c.header with
    | none => ipureintro; intro h e; cases e
    | some h =>
      simp only [optHdr]; unfold hdrRoC
      icases Hh with ⟨-, -, -, %H⟩
      ipureintro; intro h' e; simp only [Option.some.injEq] at e; subst e; exact H
  ipureintro; exact ⟨Hu, H1⟩

open Iris.ProofMode in
/-- **`HashResponse` at its wire content: the data** (no axiom). Its model is its content; it
every content marshals. -/
def pbHashRespM : PbModelC GF where
  ty := etcdserverpb.HashResponse.ty
  M := HashRespC
  ro l m := iprop(∃ c, hashRespRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := hashRespDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.HashResponse))
  dec l m := iprop(∃ c, hashRespOwnC l c ∗ ⌜id c = m⌝)
  C := HashRespC
  roC := hashRespRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := hashRespLevels
  size := hashRespSize
  tree := hashRespTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := hashRespRoC_valid l c $$ H
    ipureintro
    exact (hashRespLevels_valid c).2 Hu
  decC := hashRespOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`HashResponse`'s encoder**: `hashRespEnc`, its `enc_ok` the round trip (a theorem: no
axiom). -/
def pbHashRespC : PbTypeC GF where
  data := pbHashRespM
  encd := { enc := hashRespEnc
            enc_ok := fun c _ hu hs =>
              ⟨hashRespDecodeC_enc c ((hashRespLevels_valid c).1 hu) hs,
                hashRespEnc_length c⟩ }

/-- **`HashResponse`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbHashRespO : PbOwned (pbHashRespC (GF := GF)) where
  ownC := hashRespOwnC
  ownCFresh := hashRespOwnFresh
  anyC := hashRespAny

@[simp] theorem pbEncC_pbHashRespC (c : HashRespC) :
    pbEncC (pbHashRespC (GF := GF)) c = hashRespEnc c := rfl
@[simp] theorem pbHashRespC_ty :
    (pbHashRespC (GF := GF)).data.ty = etcdserverpb.HashResponse.ty := rfl
@[simp] theorem pbHashRespC_roC : (pbHashRespC (GF := GF)).data.roC = hashRespRoC := rfl
@[simp] theorem pbHashRespC_size : (pbHashRespC (GF := GF)).data.size = hashRespSize := rfl
@[simp] theorem pbHashRespC_decC (l : Loc) (c : HashRespC) :
    (pbHashRespC (GF := GF)).data.decC l c = hashRespOwnC l c := rfl
@[simp] theorem pbHashRespC_blank (l : Loc) :
    (pbHashRespC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.HashResponse)) := rfl
theorem pbHashRespC_ufValid (c : HashRespC) :
    (pbHashRespC (GF := GF)).data.ufValid c ↔ hashRespUfValid c := hashRespLevels_valid c
open Iris.ProofMode in
/-- **A struct literal with a frozen sub-message is an owned `HashResponse`** (`ownC`'s intro law,
as `putRespOwnC_intro`): a server builds its reply so, its `Header` frozen first. -/
theorem hashRespOwnC_intro (l : Loc) (v : etcdserverpb.HashResponse) (oh : Option HdrC)
    (du : DFrac) (uf : List w8) (hu : ufWire hashRespSchema uf) :
    l ↦ v ∗ optHdr v.Header' oh ∗ v.unknownFields' ↦*{du} uf ⊢
      hashRespOwnC (GF := GF) l ⟨oh, v.Hash', uf⟩ := by
  iintro ⟨Hl, Hh, Hu⟩
  unfold hashRespOwnC hashRespOwnP
  iexists v.sizeCache', v.Header', v
  iframe Hl Hh
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, hu⟩
  iexists du; iexact Hu

end defs2

end EtcdPb
end EtcdGrove
end Perennial
