/-
**`etcdserverpb.LeaseTimeToLiveResponse` as a protobuf message type at its wire content** (#37 S4.3 batch F,
2026-12-03; by the S4.1 recipe: `PbLeaseGrantResponse.lean`'s header and scalars, its string a third `int64`,
and `PbLeaseLeasesResponse.lean`'s repeated field with `bytes` elements): its sub-message `Header`
(`ResponseHeader`) is always **frozen** (`hdrRoC`, or nil), and so are the bytes of every element of `Keys`
(`s ↦*□ k`), in the frozen message and in the owned one alike (as `LeaseLeasesResponse`'s elements): the
decoder and `Clone` freeze the copies they make before handing the message out.

- **The carrier**: the level's visible fields `↦□` (`Header`, `ID`, `TTL`, `GrantedTTL`, `Keys`), the
  slice's element slices `↦*□`, each element's bytes `↦*□` (`keysFz`), the present `Header`'s frozen fields:
  timeless, and two carriers agree structurally (`keysFz_agree`).
- **The witness** `leaseTTLRespFresh l c`: the level's flag and the present `Header`'s.
- **Owned** (`leaseTTLRespOwnP l c sc ph ks ss`): the struct at `1`, its `Header` pointer `ph`, its slice `ks`
  holding the element slices `ss` at some fraction (frozen elements), its unknown fields at some fraction.
- **Decoded** (`leaseTTLRespDecSt`): the struct and the `Header` owned whole (`hdrDecSt`), the slice owned with
  its capacity (the decoder appends to it), its elements frozen.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseTimeToLiveResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponse

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.LeaseTimeToLiveResponse :=
  ⟨etcdserverpb.LeaseTimeToLiveResponse.ty⟩

theorem pbSchemaOf_leaseTTLResp [GooseExts] [GoGlobalContext] :
    pbSchemaOf etcdserverpb.LeaseTimeToLiveResponse.ty = [] := by
  unfold pbSchemaOf etcdserverpb.LeaseTimeToLiveResponse.ty go_etcd_io.raft.v3.raftpb.Entry.ty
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

/-! ### Lists of frozen byte slices (a repeated `bytes` field's elements) -/

/-- **The elements of a repeated `bytes` field, frozen**: each slice `s` of `ss` holds its key `k` for good. -/
def keysFz (ss : List GoSlice) (ks : List (List w8)) : IProp GF :=
  iprop([∗list] s;k ∈ ss;ks, s ↦*□ k)

instance keysFz_persistent (ss : List GoSlice) (ks : List (List w8)) : Persistent (keysFz (GF := GF) ss ks) := by
  unfold keysFz; infer_instance

instance keysFz_timeless (ss : List GoSlice) (ks : List (List w8)) : Timeless (keysFz (GF := GF) ss ks) := by
  unfold keysFz; infer_instance

/-- **The elements of a repeated `bytes` field, owned** (as the decoder and the merge make them, each a fresh copy). -/
def keysOwn (ss : List GoSlice) (ks : List (List w8)) : IProp GF :=
  iprop([∗list] s;k ∈ ss;ks, s ↦* k)

open Iris.ProofMode in
/-- **Owned elements, frozen.** -/
theorem keysOwn_freeze (ss : List GoSlice) (E : CoPset) : ∀ ks : List (List w8),
    keysOwn (GF := GF) ss ks ⊢ |={E}=> keysFz ss ks := by
  unfold keysOwn keysFz
  induction ss with
  | nil =>
    intro ks
    cases ks with
    | nil => iintro -; imodintro; iapply BigSepL2.bigSepL2_nil.2; itrivial
    | cons k ks => iintro H; ihave %h := BigSepL2.bigSepL2_length $$ H; simp at h
  | cons s ss ih =>
    intro ks
    cases ks with
    | nil => iintro H; ihave %h := BigSepL2.bigSepL2_length $$ H; simp at h
    | cons k ks =>
      iintro H
      icases BigSepL2.bigSepL2_cons.1 $$ H with ⟨Hk, H⟩
      imod ownSlice_persist $$ Hk with #Hk
      imod (ih ks) $$ H with #H
      imodintro
      iapply BigSepL2.bigSepL2_cons.2
      iframe Hk H

open Iris.ProofMode in
/-- Two frozen element lists at the same slices agree. -/
theorem keysFz_agree (ss : List GoSlice) : ∀ ks1 ks2 : List (List w8),
    keysFz (GF := GF) ss ks1 ⊢ keysFz ss ks2 -∗ ⌜ks1 = ks2⌝ := by
  unfold keysFz
  induction ss with
  | nil =>
    intro ks1 ks2
    iintro H1 H2
    ihave %h1 := BigSepL2.bigSepL2_nil_inv_left $$ H1
    ihave %h2 := BigSepL2.bigSepL2_nil_inv_left $$ H2
    ipureintro; rw [h1, h2]
  | cons s ss ih =>
    intro ks1 ks2
    iintro H1 H2
    icases BigSepL2.bigSepL2_cons_inv_left.1 $$ H1 with ⟨%k1, %ks1', %e1, H1, H1s⟩
    icases BigSepL2.bigSepL2_cons_inv_left.1 $$ H2 with ⟨%k2, %ks2', %e2, H2, H2s⟩
    ihave %a := ownSlice_agree _ _ _ _ _ $$ H1 H2
    ihave %b := ih ks1' ks2' $$ H1s H2s
    ipureintro; subst e1 e2 a b; rfl

/-! ### The carrier -/

/-- **The level's visible fields frozen, with its sub-message's frozen fields and its keys** (the carrier). -/
def leaseTTLRespCells (l : Loc) (c : LeaseTTLRespC) : IProp GF :=
  iprop(∃ (ph : Loc) (ks : GoSlice) (ss : List GoSlice),
    l.[etcdserverpb.LeaseTimeToLiveResponse, go!"Header"] ↦□ ph ∗
    l.[etcdserverpb.LeaseTimeToLiveResponse, go!"ID"] ↦□ c.id ∗
    l.[etcdserverpb.LeaseTimeToLiveResponse, go!"TTL"] ↦□ c.ttl ∗
    l.[etcdserverpb.LeaseTimeToLiveResponse, go!"GrantedTTL"] ↦□ c.grantedTtl ∗
    l.[etcdserverpb.LeaseTimeToLiveResponse, go!"Keys"] ↦□ ks ∗ ks ↦*□ ss ∗ keysFz ss c.keys ∗
    optHdrFz ph c.header)

/-- **The level's visible fields frozen, with its frozen sub-message and its keys.** -/
def leaseTTLRespSubs (l : Loc) (c : LeaseTTLRespC) : IProp GF :=
  iprop(∃ (ph : Loc) (ks : GoSlice) (ss : List GoSlice),
    l.[etcdserverpb.LeaseTimeToLiveResponse, go!"Header"] ↦□ ph ∗
    l.[etcdserverpb.LeaseTimeToLiveResponse, go!"ID"] ↦□ c.id ∗
    l.[etcdserverpb.LeaseTimeToLiveResponse, go!"TTL"] ↦□ c.ttl ∗
    l.[etcdserverpb.LeaseTimeToLiveResponse, go!"GrantedTTL"] ↦□ c.grantedTtl ∗
    l.[etcdserverpb.LeaseTimeToLiveResponse, go!"Keys"] ↦□ ks ∗ ks ↦*□ ss ∗ keysFz ss c.keys ∗
    optHdr ph c.header)

instance leaseTTLRespCells_persistent (l : Loc) (c : LeaseTTLRespC) :
    Persistent (leaseTTLRespCells (GF := GF) l c) := by
  unfold leaseTTLRespCells; infer_instance

instance leaseTTLRespSubs_persistent (l : Loc) (c : LeaseTTLRespC) :
    Persistent (leaseTTLRespSubs (GF := GF) l c) := by
  unfold leaseTTLRespSubs; infer_instance

instance leaseTTLRespCells_timeless (l : Loc) (c : LeaseTTLRespC) :
    Timeless (leaseTTLRespCells (GF := GF) l c) := by
  unfold leaseTTLRespCells; infer_instance

open Iris.ProofMode in
theorem leaseTTLRespCells_agree (l : Loc) (c1 c2 : LeaseTTLRespC) :
    leaseTTLRespCells (GF := GF) l c1 ⊢ leaseTTLRespCells l c2 -∗
      ⌜c1.header = c2.header ∧ c1.id = c2.id ∧ c1.ttl = c2.ttl ∧ c1.grantedTtl = c2.grantedTtl ∧
        c1.keys = c2.keys⌝ := by
  unfold leaseTTLRespCells
  iintro ⟨%ph, %ks, %ss, H1, H2, H3, H4, H5, H6, Hk, Hh⟩ ⟨%ph', %ks', %ss', H1', H2', H3', H4', H5', H6', Hk', Hh'⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H1'
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ H2 H2'
  ihave %e3 := typedPointsto_agree_wand _ _ _ _ _ $$ H3 H3'
  ihave %e4 := typedPointsto_agree_wand _ _ _ _ _ $$ H4 H4'
  ihave %e5 := typedPointsto_agree_wand _ _ _ _ _ $$ H5 H5'
  subst e1 e5
  ihave %e6 := ownSlice_agree _ _ _ _ _ $$ H6 H6'
  subst e6
  ihave %a1 := optHdrFz_agree _ _ _ $$ Hh Hh'
  ihave %a2 := keysFz_agree _ _ _ $$ Hk Hk'
  ipureintro; exact ⟨a1, e2, e3, e4, a2⟩

end defs

open Iris.ProofMode in
instance pbLevelCells_leaseTTLResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.LeaseTimeToLiveResponse where
  cells l uf n := iprop(∃ c : LeaseTTLRespC, leaseTTLRespCells l c ∗ ⌜c.uf = uf ∧ leaseTTLRespSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := leaseTTLRespCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    unfold leaseTTLRespSize
    rw [Ha.1, Ha.2.1, Ha.2.2.1, Ha.2.2.2.1, Ha.2.2.2.2, h1.1, h2.1]

theorem pbCells_leaseTTLResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.LeaseTimeToLiveResponse l uf n =
      iprop(∃ c : LeaseTTLRespC, leaseTTLRespCells l c ∗ ⌜c.uf = uf ∧ leaseTTLRespSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*LeaseTimeToLiveResponse` holding exactly `c`.** -/
def leaseTTLRespRoC (l : Loc) (c : LeaseTTLRespC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ leaseTTLRespSubs l c ∗ pbMsg etcdserverpb.LeaseTimeToLiveResponse l c.uf ∗
    ⌜ufWire leaseTTLRespSchema c.uf⌝)

instance leaseTTLRespRoC_persistent (l : Loc) (c : LeaseTTLRespC) :
    Persistent (leaseTTLRespRoC (GF := GF) l c) := by
  unfold leaseTTLRespRoC; infer_instance

/-- The present sub-message's size cache fresh, for good. -/
def leaseTTLRespSubFresh (ph : Loc) (c : LeaseTTLRespC) : IProp GF :=
  match c.header with | none => iprop(True) | some h => hdrFresh ph h

instance leaseTTLRespSubFresh_persistent (ph : Loc) (c : LeaseTTLRespC) :
    Persistent (leaseTTLRespSubFresh (GF := GF) ph c) := by
  unfold leaseTTLRespSubFresh
  rcases c with ⟨_ | _, _, _, _, _, _⟩ <;> simp only <;> infer_instance

/-- **The size caches of the frozen message and its sub-message fresh, for good** (`pbLeaseTTLRespC`'s
`PbCodecOk` witness). -/
def leaseTTLRespFresh (l : Loc) (c : LeaseTTLRespC) : IProp GF :=
  iprop(pbFresh etcdserverpb.LeaseTimeToLiveResponse l c.uf (leaseTTLRespSize c) ∗
    ∃ ph : Loc, l.[etcdserverpb.LeaseTimeToLiveResponse, go!"Header"] ↦□ ph ∗ leaseTTLRespSubFresh ph c)

instance leaseTTLRespFresh_persistent (l : Loc) (c : LeaseTTLRespC) :
    Persistent (leaseTTLRespFresh (GF := GF) l c) := by
  unfold leaseTTLRespFresh; infer_instance

open Iris.ProofMode in
theorem leaseTTLRespRoC_cells (l : Loc) (c : LeaseTTLRespC) :
    leaseTTLRespRoC (GF := GF) l c ⊢
      pbCells etcdserverpb.LeaseTimeToLiveResponse l c.uf (leaseTTLRespSize c) := by
  rw [pbCells_leaseTTLResp]
  unfold leaseTTLRespRoC leaseTTLRespSubs
  iintro ⟨-, ⟨%ph, %ks, %ss, #H1, #H2, #H3, #H4, #H5, #H6, #Hk, #Hh⟩, -, -⟩
  iexists c
  isplitl
  · unfold leaseTTLRespCells
    iexists ph, ks, ss
    iframe H1 H2 H3 H4 H5 H6 Hk
    iapply optHdr_fz; iexact Hh
  ipureintro; exact ⟨rfl, rfl⟩

/-- **An owned `*LeaseTimeToLiveResponse` holding `c`**, its cache `sc`, its frozen sub-message at `ph`, its
slice `ks` of frozen element slices `ss`. -/
def leaseTTLRespOwnP (l : Loc) (c : LeaseTTLRespC) (sc : w32) (ph : Loc) (ks : GoSlice) (ss : List GoSlice) :
    IProp GF :=
  iprop(∃ v : etcdserverpb.LeaseTimeToLiveResponse, l ↦ v ∗
    ⌜v.Header' = ph ∧ v.ID' = c.id ∧ v.TTL' = c.ttl ∧ v.GrantedTTL' = c.grantedTtl ∧ v.Keys' = ks ∧
      v.sizeCache' = sc ∧ ufWire leaseTTLRespSchema c.uf⌝ ∗
    optHdr ph c.header ∗ (∃ ds, ks ↦*{ds} ss) ∗ keysFz ss c.keys ∗ (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- An owned `*LeaseTimeToLiveResponse` holding `c` (`PbOwned`'s `ownC`, and the decoded object). -/
def leaseTTLRespOwnC (l : Loc) (c : LeaseTTLRespC) : IProp GF :=
  iprop(∃ (sc : w32) (ph : Loc) (ks : GoSlice) (ss : List GoSlice), leaseTTLRespOwnP l c sc ph ks ss)

/-- An owned `*LeaseTimeToLiveResponse` holding `c`, fresh (`PbOwned`'s `ownCFresh`). -/
def leaseTTLRespOwnFresh (l : Loc) (c : LeaseTTLRespC) : IProp GF :=
  iprop(∃ (ph : Loc) (ks : GoSlice) (ss : List GoSlice),
    leaseTTLRespOwnP l c (cacheStore (leaseTTLRespSize c)) ph ks ss ∗ leaseTTLRespSubFresh ph c)

/-- Any owned `*LeaseTimeToLiveResponse`. -/
def leaseTTLRespAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.LeaseTimeToLiveResponse, l ↦ v)

/-- **A `*LeaseTimeToLiveResponse` at `l` holding `c` while it is decoded or merged into**, its sub-message and
its slice and its elements owned. -/
def leaseTTLRespDecSt (l : Loc) (c : LeaseTTLRespC) : IProp GF :=
  iprop(∃ v : etcdserverpb.LeaseTimeToLiveResponse,
    l ↦ v ∗ optHdrDec v.Header' c.header ∗
    ⌜v.ID' = c.id ∧ v.TTL' = c.ttl ∧ v.GrantedTTL' = c.grantedTtl⌝ ∗
    (∃ ss : List GoSlice, v.Keys' ↦* ss ∗ ownSliceCap GoSlice v.Keys' (DFrac.own 1) ∗ keysOwn ss c.keys) ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message, its sub-message frozen**: the owned object. -/
theorem leaseTTLRespDecSt_freeze (l : Loc) (c : LeaseTTLRespC) (hu : leaseTTLRespUfValid c) (E : CoPset) :
    leaseTTLRespDecSt (GF := GF) l c ⊢ |={E}=> leaseTTLRespOwnC l c := by
  obtain ⟨hu0, hu1⟩ := hu
  unfold leaseTTLRespDecSt leaseTTLRespOwnC leaseTTLRespOwnP
  iintro ⟨%v, Hl, Hh, %Hd, ⟨%ss, Hss, -, Hks⟩, HUs, -⟩
  ihave Hh' : |={E}=> optHdr (GF := GF) v.Header' c.header $$ [Hh]
  · cases hh : c.header with
    | none => simp only [optHdrDec, optHdr]; iintro; iexact Hh
    | some h =>
      simp only [optHdrDec, optHdr]
      iapply (hdrDecSt_freeze _ h (hu1 h hh) E)
      iexact Hh
  imod Hh' with Hh
  imod (keysOwn_freeze ss E c.keys) $$ Hks with Hks
  imodintro
  iexists v.sizeCache', v.Header', v.Keys', ss, v
  iframe Hl Hh Hks
  isplitr
  · ipureintro; exact ⟨rfl, Hd.1, Hd.2.1, Hd.2.2, rfl, rfl, hu0⟩
  isplitl [Hss]
  · iexists (DFrac.own 1); iexact Hss
  iexists (DFrac.own 1); iexact HUs

open Iris.ProofMode in
theorem leaseTTLRespDecSt_any (l : Loc) (c : LeaseTTLRespC) :
    leaseTTLRespDecSt (GF := GF) l c ⊢ leaseTTLRespAny l := by
  unfold leaseTTLRespDecSt leaseTTLRespAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-- **`src` merged into `c`** (`PbModelMergeFrom`): `src`'s `Header` merged into `c`'s (allocated empty if
nil), a non-zero scalar overwrites, each of `src`'s keys copied and appended, `src`'s unknown fields
appended. -/
def leaseTTLRespMergeC (c src : LeaseTTLRespC) : LeaseTTLRespC :=
  ⟨match src.header with
    | none => c.header | some sh => some (hdrMergeC (c.header.getD hdrEmpty) sh),
   if src.id = 0 then c.id else src.id,
   if src.ttl = 0 then c.ttl else src.ttl,
   if src.grantedTtl = 0 then c.grantedTtl else src.grantedTtl,
   c.keys ++ src.keys,
   c.uf ++ src.uf⟩

theorem leaseTTLRespMergeC_empty (src : LeaseTTLRespC) :
    leaseTTLRespMergeC leaseTTLRespEmpty src = src := by
  rcases src with ⟨_ | h, x, y, z, ks, u⟩ <;>
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> by_cases hz : z = 0 <;>
    simp only [leaseTTLRespMergeC, leaseTTLRespEmpty, hdrMergeC_empty, hx, hy, hz, ite_true, ite_false,
      List.nil_append, Option.getD_none] <;>
    (try subst hx) <;> (try subst hy) <;> (try subst hz) <;> rfl

/-- **The store of a `LeaseTimeToLiveResponse`** (`Store.lean`): the present `Header` a pointer to its store,
`ID`, `TTL`, `GrantedTTL`, each key a byte slice (`nil` if empty, the slice `nil` if no key). The unknown
fields are not stored. -/
def leaseTTLRespTreeC (m : LeaseTTLRespC) : VTree :=
  .strct etcdserverpb.LeaseTimeToLiveResponse.ty
    [(go!"Header", go.GoType.PointerType etcdserverpb.ResponseHeader.ty), (go!"ID", go.int64),
     (go!"TTL", go.int64), (go!"GrantedTTL", go.int64), (go!"Keys", go.GoType.SliceType (go.GoType.SliceType go.byte))]
    [optHdrTree m.header, .leaf #m.id, .leaf #m.ttl, .leaf #m.grantedTtl,
     sliceTree (go.GoType.SliceType go.byte) (m.keys.map fun k => bytesTree go.byte k)]

/-- The levels of a `LeaseTimeToLiveResponse`: its own, and its `Header`'s if present. -/
def leaseTTLRespLevels (c : LeaseTTLRespC) : List (FieldSchema × List w8) :=
  (leaseTTLRespSchema, c.uf) ::
    (match c.header with | none => [] | some h => [(respHeaderSchema, h.uf)])

theorem leaseTTLRespLevels_valid (c : LeaseTTLRespC) :
    (∀ p ∈ leaseTTLRespLevels c, ufWire p.1 p.2) ↔ leaseTTLRespUfValid c := by
  rcases c with ⟨_ | h, x, y, z, ks, u⟩ <;> simp [leaseTTLRespLevels, leaseTTLRespUfValid]

open Iris.ProofMode in
theorem leaseTTLRespRoC_valid (l : Loc) (c : LeaseTTLRespC) :
    leaseTTLRespRoC (GF := GF) l c ⊢ ⌜leaseTTLRespUfValid c⌝ := by
  unfold leaseTTLRespRoC leaseTTLRespSubs
  iintro ⟨-, ⟨%ph, %ks, %ss, -, -, -, -, -, -, -, Hh⟩, -, %Hu⟩
  ihave %H1 : ⌜∀ h, c.header = some h → ufWire respHeaderSchema h.uf⌝ $$ [Hh]
  · cases hh : c.header with
    | none => ipureintro; intro h e; cases e
    | some h =>
      simp only [optHdr]; unfold hdrRoC
      icases Hh with ⟨-, -, -, %H⟩
      ipureintro; intro h' e; simp only [Option.some.injEq] at e; subst e; exact H
  ipureintro; exact ⟨Hu, H1⟩

open Iris.ProofMode in
/-- **`LeaseTimeToLiveResponse` at its wire content: the data** (no axiom). Its model is its content. -/
def pbLeaseTTLRespM : PbModelC GF where
  ty := etcdserverpb.LeaseTimeToLiveResponse.ty
  M := LeaseTTLRespC
  ro l m := iprop(∃ c, leaseTTLRespRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := leaseTTLRespDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.LeaseTimeToLiveResponse))
  dec l m := iprop(∃ c, leaseTTLRespOwnC l c ∗ ⌜id c = m⌝)
  C := LeaseTTLRespC
  roC := leaseTTLRespRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := leaseTTLRespLevels
  size := leaseTTLRespSize
  tree := leaseTTLRespTreeC
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := leaseTTLRespRoC_valid l c $$ H
    ipureintro
    exact (leaseTTLRespLevels_valid c).2 Hu
  decC := leaseTTLRespOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`LeaseTimeToLiveResponse`'s encoder**: `leaseTTLRespEnc`, its `enc_ok` the round trip (a theorem). -/
def pbLeaseTTLRespC : PbTypeC GF where
  data := pbLeaseTTLRespM
  encd := { enc := leaseTTLRespEnc
            enc_ok := fun c _ hu hs =>
              ⟨leaseTTLRespDecodeC_enc c ((leaseTTLRespLevels_valid c).1 hu) hs, leaseTTLRespEnc_length c⟩ }

/-- **`LeaseTimeToLiveResponse`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbLeaseTTLRespO : PbOwned (pbLeaseTTLRespC (GF := GF)) where
  ownC := leaseTTLRespOwnC
  ownCFresh := leaseTTLRespOwnFresh
  anyC := leaseTTLRespAny

@[simp] theorem pbEncC_pbLeaseTTLRespC (c : LeaseTTLRespC) :
    pbEncC (pbLeaseTTLRespC (GF := GF)) c = leaseTTLRespEnc c := rfl
@[simp] theorem pbLeaseTTLRespC_ty :
    (pbLeaseTTLRespC (GF := GF)).data.ty = etcdserverpb.LeaseTimeToLiveResponse.ty := rfl
@[simp] theorem pbLeaseTTLRespC_roC : (pbLeaseTTLRespC (GF := GF)).data.roC = leaseTTLRespRoC := rfl
@[simp] theorem pbLeaseTTLRespC_size : (pbLeaseTTLRespC (GF := GF)).data.size = leaseTTLRespSize := rfl
@[simp] theorem pbLeaseTTLRespC_decC (l : Loc) (c : LeaseTTLRespC) :
    (pbLeaseTTLRespC (GF := GF)).data.decC l c = leaseTTLRespOwnC l c := rfl
@[simp] theorem pbLeaseTTLRespC_blank (l : Loc) :
    (pbLeaseTTLRespC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.LeaseTimeToLiveResponse)) := rfl
theorem pbLeaseTTLRespC_ufValid (c : LeaseTTLRespC) :
    (pbLeaseTTLRespC (GF := GF)).data.ufValid c ↔ leaseTTLRespUfValid c := leaseTTLRespLevels_valid c

open Iris.ProofMode in
/-- **A struct literal with a frozen sub-message and frozen keys is an owned `LeaseTimeToLiveResponse`**
(`ownC`'s intro law, as `leaseLeasesRespOwnC_intro`): its `Header` and its keys' bytes frozen first. -/
theorem leaseTTLRespOwnC_intro (l : Loc) (v : etcdserverpb.LeaseTimeToLiveResponse) (oh : Option HdrC)
    (ss : List GoSlice) (ks : List (List w8)) (ds du : DFrac) (uf : List w8) (hu : ufWire leaseTTLRespSchema uf) :
    l ↦ v ∗ optHdr v.Header' oh ∗ v.Keys' ↦*{ds} ss ∗ keysFz ss ks ∗ v.unknownFields' ↦*{du} uf ⊢
      leaseTTLRespOwnC (GF := GF) l ⟨oh, v.ID', v.TTL', v.GrantedTTL', ks, uf⟩ := by
  iintro ⟨Hl, Hh, Hss, Hks, Hu⟩
  unfold leaseTTLRespOwnC leaseTTLRespOwnP
  iexists v.sizeCache', v.Header', v.Keys', ss, v
  iframe Hl Hh Hks
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hu⟩
  isplitl [Hss]
  · iexists ds; iexact Hss
  iexists du; iexact Hu

end defs2

end EtcdPb
end EtcdGrove
end Perennial
