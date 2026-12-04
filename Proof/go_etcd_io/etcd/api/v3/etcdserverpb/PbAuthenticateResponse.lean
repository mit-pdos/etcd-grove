/-
**`etcdserverpb.AuthenticateResponse` as a protobuf message type at its wire content** (#37 S4.3 batch D,
2026-12-03; by the S4.1 recipe: `PbLeaseGrantResponse.lean` without its two `int64`s): a nested instance
with one sub-message, `Header` (`ResponseHeader`, `PbRespHeader.lean`), always **frozen** (`hdrRoC`, or nil),
and the string `Token`, a plain value (a Go string is immutable: its field's points-to is all of it). As
`LeaseGrantResponse`'s string: a content **marshals** iff its string is valid UTF-8 (`pbcodec`'s
`utf8Valid`), the decoder refuses any other (`PbAuthenticateResponseWire.lean`'s header).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthenticateResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponse

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.AuthenticateResponse :=
  ⟨etcdserverpb.AuthenticateResponse.ty⟩

theorem pbSchemaOf_authenticateResp [GooseExts] [GoGlobalContext] :
    pbSchemaOf etcdserverpb.AuthenticateResponse.ty = [] := by
  unfold pbSchemaOf etcdserverpb.AuthenticateResponse.ty go_etcd_io.raft.v3.raftpb.Entry.ty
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
def authenticateRespCells (l : Loc) (c : AuthenticateRespC) : IProp GF :=
  iprop(∃ ph : Loc, l.[etcdserverpb.AuthenticateResponse, go!"Header"] ↦□ ph ∗
    l.[etcdserverpb.AuthenticateResponse, go!"Token"] ↦□ c.token ∗ optHdrFz ph c.header)

/-- **The level's visible fields frozen, with its frozen sub-message.** -/
def authenticateRespSubs (l : Loc) (c : AuthenticateRespC) : IProp GF :=
  iprop(∃ ph : Loc, l.[etcdserverpb.AuthenticateResponse, go!"Header"] ↦□ ph ∗
    l.[etcdserverpb.AuthenticateResponse, go!"Token"] ↦□ c.token ∗ optHdr ph c.header)

instance authenticateRespCells_persistent (l : Loc) (c : AuthenticateRespC) :
    Persistent (authenticateRespCells (GF := GF) l c) := by
  unfold authenticateRespCells; infer_instance

instance authenticateRespSubs_persistent (l : Loc) (c : AuthenticateRespC) :
    Persistent (authenticateRespSubs (GF := GF) l c) := by
  unfold authenticateRespSubs; infer_instance

instance authenticateRespCells_timeless (l : Loc) (c : AuthenticateRespC) :
    Timeless (authenticateRespCells (GF := GF) l c) := by
  unfold authenticateRespCells; infer_instance

open Iris.ProofMode in
theorem authenticateRespCells_agree (l : Loc) (c1 c2 : AuthenticateRespC) :
    authenticateRespCells (GF := GF) l c1 ⊢ authenticateRespCells l c2 -∗
      ⌜c1.header = c2.header ∧ c1.token = c2.token⌝ := by
  unfold authenticateRespCells
  iintro ⟨%ph, H1, H4, Hh⟩ ⟨%ph', H1', H4', Hh'⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H1'
  ihave %e4 := typedPointsto_agree_wand _ _ _ _ _ $$ H4 H4'
  subst e1
  ihave %a1 := optHdrFz_agree _ _ _ $$ Hh Hh'
  ipureintro; exact ⟨a1, e4⟩

end defs

open Iris.ProofMode in
instance pbLevelCells_authenticateResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.AuthenticateResponse where
  cells l uf n := iprop(∃ c : AuthenticateRespC, authenticateRespCells l c ∗ ⌜c.uf = uf ∧ authenticateRespSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := authenticateRespCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    unfold authenticateRespSize
    rw [Ha.1, Ha.2, h1.1, h2.1]

theorem pbCells_authenticateResp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.AuthenticateResponse l uf n =
      iprop(∃ c : AuthenticateRespC, authenticateRespCells l c ∗ ⌜c.uf = uf ∧ authenticateRespSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*AuthenticateResponse` holding exactly `c`.** -/
def authenticateRespRoC (l : Loc) (c : AuthenticateRespC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ authenticateRespSubs l c ∗ pbMsg etcdserverpb.AuthenticateResponse l c.uf ∗
    ⌜ufWire authenticateRespSchema c.uf⌝)

instance authenticateRespRoC_persistent (l : Loc) (c : AuthenticateRespC) :
    Persistent (authenticateRespRoC (GF := GF) l c) := by
  unfold authenticateRespRoC; infer_instance

/-- The present sub-message's size cache fresh, for good. -/
def authenticateRespSubFresh (ph : Loc) (c : AuthenticateRespC) : IProp GF :=
  match c.header with | none => iprop(True) | some h => hdrFresh ph h

instance authenticateRespSubFresh_persistent (ph : Loc) (c : AuthenticateRespC) :
    Persistent (authenticateRespSubFresh (GF := GF) ph c) := by
  unfold authenticateRespSubFresh
  rcases c with ⟨_ | _, _, _⟩ <;> simp only <;> infer_instance

/-- **The size caches of the frozen message and its sub-message fresh, for good** (`pbAuthenticateRespC`'s
`PbCodecOk` witness). -/
def authenticateRespFresh (l : Loc) (c : AuthenticateRespC) : IProp GF :=
  iprop(pbFresh etcdserverpb.AuthenticateResponse l c.uf (authenticateRespSize c) ∗
    ∃ ph : Loc, l.[etcdserverpb.AuthenticateResponse, go!"Header"] ↦□ ph ∗ authenticateRespSubFresh ph c)

instance authenticateRespFresh_persistent (l : Loc) (c : AuthenticateRespC) :
    Persistent (authenticateRespFresh (GF := GF) l c) := by
  unfold authenticateRespFresh; infer_instance

open Iris.ProofMode in
theorem authenticateRespRoC_cells (l : Loc) (c : AuthenticateRespC) :
    authenticateRespRoC (GF := GF) l c ⊢
      pbCells etcdserverpb.AuthenticateResponse l c.uf (authenticateRespSize c) := by
  rw [pbCells_authenticateResp]
  unfold authenticateRespRoC authenticateRespSubs
  iintro ⟨-, ⟨%ph, #H1, #H4, #Hh⟩, -, -⟩
  iexists c
  isplitl
  · unfold authenticateRespCells
    iexists ph
    iframe H1 H4
    iapply optHdr_fz; iexact Hh
  ipureintro; exact ⟨rfl, rfl⟩

/-- **An owned `*AuthenticateResponse` holding `c`**, its cache `sc`, its frozen sub-message at `ph`. -/
def authenticateRespOwnP (l : Loc) (c : AuthenticateRespC) (sc : w32) (ph : Loc) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthenticateResponse, l ↦ v ∗
    ⌜v.Header' = ph ∧ v.Token' = c.token ∧ v.sizeCache' = sc ∧
      ufWire authenticateRespSchema c.uf⌝ ∗
    optHdr ph c.header ∗ (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- An owned `*AuthenticateResponse` holding `c` (`PbOwned`'s `ownC`, and the decoded object). -/
def authenticateRespOwnC (l : Loc) (c : AuthenticateRespC) : IProp GF :=
  iprop(∃ (sc : w32) (ph : Loc), authenticateRespOwnP l c sc ph)

/-- An owned `*AuthenticateResponse` holding `c`, fresh (`PbOwned`'s `ownCFresh`). -/
def authenticateRespOwnFresh (l : Loc) (c : AuthenticateRespC) : IProp GF :=
  iprop(∃ ph : Loc, authenticateRespOwnP l c (cacheStore (authenticateRespSize c)) ph ∗ authenticateRespSubFresh ph c)

/-- Any owned `*AuthenticateResponse`. -/
def authenticateRespAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.AuthenticateResponse, l ↦ v)

/-- **A `*AuthenticateResponse` at `l` holding `c` while it is decoded or merged into**, its sub-message too. -/
def authenticateRespDecSt (l : Loc) (c : AuthenticateRespC) : IProp GF :=
  iprop(∃ v : etcdserverpb.AuthenticateResponse,
    l ↦ v ∗ optHdrDec v.Header' c.header ∗ ⌜v.Token' = c.token⌝ ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message, its sub-message frozen**: the owned object. -/
theorem authenticateRespDecSt_freeze (l : Loc) (c : AuthenticateRespC) (hu : authenticateRespUfValid c) (E : CoPset) :
    authenticateRespDecSt (GF := GF) l c ⊢ |={E}=> authenticateRespOwnC l c := by
  obtain ⟨hu0, hu1⟩ := hu
  unfold authenticateRespDecSt authenticateRespOwnC authenticateRespOwnP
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
theorem authenticateRespDecSt_any (l : Loc) (c : AuthenticateRespC) :
    authenticateRespDecSt (GF := GF) l c ⊢ authenticateRespAny l := by
  unfold authenticateRespDecSt authenticateRespAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-- **`src` merged into `c`** (`PbModelMergeFrom`): `src`'s `Header` merged into `c`'s (allocated empty if
nil), a non-empty string overwrites, `src`'s unknown fields appended. -/
def authenticateRespMergeC (c src : AuthenticateRespC) : AuthenticateRespC :=
  ⟨match src.header with
    | none => c.header | some sh => some (hdrMergeC (c.header.getD hdrEmpty) sh),
   if src.token = [] then c.token else src.token,
   c.uf ++ src.uf⟩

theorem authenticateRespMergeC_empty (src : AuthenticateRespC) :
    authenticateRespMergeC authenticateRespEmpty src = src := by
  rcases src with ⟨_ | h, e, u⟩ <;>
    by_cases he : e = [] <;>
    simp only [authenticateRespMergeC, authenticateRespEmpty, hdrMergeC_empty, he, ite_true, ite_false,
      List.nil_append, Option.getD_none] <;>
    (try subst he) <;> rfl

/-- **The store of a `AuthenticateResponse`** (`Store.lean`): the present `Header` a pointer to its store,
`Token`. The unknown fields are not stored. -/
def authenticateRespTree (m : AuthenticateRespC) : VTree :=
  .strct etcdserverpb.AuthenticateResponse.ty
    [(go!"Header", go.GoType.PointerType etcdserverpb.ResponseHeader.ty), (go!"Token", go.string)]
    [optHdrTree m.header, .leaf #m.token]

/-- The levels of a `AuthenticateResponse`: its own, and its `Header`'s if present. -/
def authenticateRespLevels (c : AuthenticateRespC) : List (FieldSchema × List w8) :=
  (authenticateRespSchema, c.uf) ::
    (match c.header with | none => [] | some h => [(respHeaderSchema, h.uf)])

theorem authenticateRespLevels_valid (c : AuthenticateRespC) :
    (∀ p ∈ authenticateRespLevels c, ufWire p.1 p.2) ↔ authenticateRespUfValid c := by
  rcases c with ⟨_ | h, e, u⟩ <;> simp [authenticateRespLevels, authenticateRespUfValid]

open Iris.ProofMode in
theorem authenticateRespRoC_valid (l : Loc) (c : AuthenticateRespC) :
    authenticateRespRoC (GF := GF) l c ⊢ ⌜authenticateRespUfValid c⌝ := by
  unfold authenticateRespRoC authenticateRespSubs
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
/-- **`AuthenticateResponse` at its wire content: the data** (no axiom). Its model is its content; it
marshals iff its string is valid UTF-8. -/
def pbAuthenticateRespM : PbModelC GF where
  ty := etcdserverpb.AuthenticateResponse.ty
  M := AuthenticateRespC
  ro l m := iprop(∃ c, authenticateRespRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals m := utf8Valid m.token = true
  wire m bs := authenticateRespDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthenticateResponse))
  dec l m := iprop(∃ c, authenticateRespOwnC l c ∗ ⌜id c = m⌝)
  C := AuthenticateRespC
  roC := authenticateRespRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := authenticateRespLevels
  size := authenticateRespSize
  tree := authenticateRespTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := authenticateRespRoC_valid l c $$ H
    ipureintro
    exact (authenticateRespLevels_valid c).2 Hu
  decC := authenticateRespOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`AuthenticateResponse`'s encoder**: `authenticateRespEnc`, its `enc_ok` the round trip (a theorem: no
axiom), for a content that marshals. -/
def pbAuthenticateRespC : PbTypeC GF where
  data := pbAuthenticateRespM
  encd := { enc := authenticateRespEnc
            enc_ok := fun c hm hu hs =>
              ⟨authenticateRespDecodeC_enc c ((authenticateRespLevels_valid c).1 hu) hm hs,
                authenticateRespEnc_length c⟩ }

/-- **`AuthenticateResponse`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbAuthenticateRespO : PbOwned (pbAuthenticateRespC (GF := GF)) where
  ownC := authenticateRespOwnC
  ownCFresh := authenticateRespOwnFresh
  anyC := authenticateRespAny

@[simp] theorem pbEncC_pbAuthenticateRespC (c : AuthenticateRespC) :
    pbEncC (pbAuthenticateRespC (GF := GF)) c = authenticateRespEnc c := rfl
@[simp] theorem pbAuthenticateRespC_ty :
    (pbAuthenticateRespC (GF := GF)).data.ty = etcdserverpb.AuthenticateResponse.ty := rfl
@[simp] theorem pbAuthenticateRespC_roC : (pbAuthenticateRespC (GF := GF)).data.roC = authenticateRespRoC := rfl
@[simp] theorem pbAuthenticateRespC_size : (pbAuthenticateRespC (GF := GF)).data.size = authenticateRespSize := rfl
@[simp] theorem pbAuthenticateRespC_decC (l : Loc) (c : AuthenticateRespC) :
    (pbAuthenticateRespC (GF := GF)).data.decC l c = authenticateRespOwnC l c := rfl
@[simp] theorem pbAuthenticateRespC_blank (l : Loc) :
    (pbAuthenticateRespC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.AuthenticateResponse)) := rfl
theorem pbAuthenticateRespC_ufValid (c : AuthenticateRespC) :
    (pbAuthenticateRespC (GF := GF)).data.ufValid c ↔ authenticateRespUfValid c := authenticateRespLevels_valid c
theorem pbAuthenticateRespC_marshals (c : AuthenticateRespC) :
    (pbAuthenticateRespC (GF := GF)).data.marshals ((pbAuthenticateRespC (GF := GF)).data.modelOf c) ↔
      utf8Valid c.token = true := .rfl

open Iris.ProofMode in
/-- **A struct literal with a frozen sub-message is an owned `AuthenticateResponse`** (`ownC`'s intro law,
as `putRespOwnC_intro`): a server builds its reply so, its `Header` frozen first. -/
theorem authenticateRespOwnC_intro (l : Loc) (v : etcdserverpb.AuthenticateResponse) (oh : Option HdrC)
    (du : DFrac) (uf : List w8) (hu : ufWire authenticateRespSchema uf) :
    l ↦ v ∗ optHdr v.Header' oh ∗ v.unknownFields' ↦*{du} uf ⊢
      authenticateRespOwnC (GF := GF) l ⟨oh, v.Token', uf⟩ := by
  iintro ⟨Hl, Hh, Hu⟩
  unfold authenticateRespOwnC authenticateRespOwnP
  iexists v.sizeCache', v.Header', v
  iframe Hl Hh
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, hu⟩
  iexists du; iexact Hu

end defs2

end EtcdPb
end EtcdGrove
end Perennial
