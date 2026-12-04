/-
**`raftpb.HardState` as a registered protobuf message type at its wire content** (wal-fsfix2 item 3,
option (a), approved by the user 2026-11-20 via etcd-grove-03: the pattern of `walpb.Snapshot`'s
`PbSnapshot.lean`), so that `proto.MarshalPb.spec` covers `pbutil.MustMarshalMessage` of a hard state
(`WalPbIn.MarshalHsLaw`, `RaftModel/LawsHsMarshal.lean`).

- The wire content is `WalHsC` (`RaftModel/Codec.lean`): `Term`, `Vote`, `Commit` nil or set, the
  unknown fields; its model `WalHsC.model` (what the getters read).
- `hsRoC l c` (`RaftModel/Pb.lean`): a frozen `*raftpb.HardState` holding exactly `c`, its hidden fields
  in raft's `protobuf` invariant (`pbMsg`, at `pbSchemaOf raftpb.HardState.ty = hsSchema`).
- `hsDecC l c`: the decoded object, owned whole (`hsOwnC`), its unknown fields valid at `hsSchema`.
- **The encoder is a transparent Lean function** (`hsEnc`, `RaftModel/Codec.lean`), the decoder
  `hsDecode` too: the model of `hsDecodeC`, `Wire.lean`'s decoder at `hsSchema` merged into the empty
  hard state (#37, 2026-12-03: until then `hsDecode` was opaque and its round trip `hsEncC_ok` an
  axiom); the size `hsSize c` the encoding's length.
- `hsEncC_ok`: protobuf-go decodes `hsEnc c` back to `c`'s model when the unknown fields are valid at
  `hsSchema`, now a theorem (`hsDecodeC_hsEnc`, from `Wire.decode_encode`). What it rests on is
  `Wire.lean`'s decoder being protobuf-go's, as for `Entry`/`Record`/`Message`. The tests that
  measured the axiom still check the encoder and decoder against protobuf-go:

**Trusted** (as for every registered type):
- `hsSchema` (`PbSchema.lean`, `raft.proto:101-105`: `term` 1, `vote` 2, `commit` 3, varints), in
  `pbSchemaOf`'s table;
- (measured, formerly for the axiom `hsEncC_ok`) `examples/stdlib/walpb/hardstate_test.go` (`TestHardStateEncoder`: 200,000
  random contents, `proto.Marshal`/`proto.Size` against `hsEnc` and its length, `proto.Unmarshal(hsEnc c)`
  giving back exactly `c`, its getters `WalHsC.model`, the unknown fields from `genUFAt`: numbers 1-40,
  minimal tags, no groups; `TestHardStateSchema`: the descriptor against `hsSchema`;
  `hardstate_adv_test.go`, from the independent attack: `TestHardStateEncoderAllUf`, the same at unknown
  fields that are any `ufWire`-valid bytes, groups and large numbers included, and `TestHardStateD1`, the
  decoder's post D1 of `UnmarshalPb.lean` at `HardState` on 1,000,000 adversarial inputs); the descriptor
  check `etc/pbschema-check.py` reads `hsSchema` as a root's, with its negative tests;
- (until #37 S5, 2026-12-03) `pbHsC_reg`, the registration `pbModelOf GF raftpb.HardState.ty = some …`: the
  generic `proto` specs take `PbCodecOk pbHsC`, proved (`PbHardStateCodecOk.lean`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.RaftModel.Pb
public import Proof.google_golang_org.protobuf.proto.Store
public import Proof.google_golang_org.protobuf.proto.Wire

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 WalEnc

/-- **The size of a hard state's encoding**: its length (`proto.Size`, tested against it). -/
def hsSize [GooseExts] (c : WalHsC) : Nat := (hsEnc c).length

/-! ## The pure decoder (`PbHardStateDec.lean` has its step lemmas) -/

section pure
variable [GooseExts]

/-- A known record's value written into the hard state (`PbModelDecodeField`'s three known cases: a
varint numbered 1 (`Term`), 2 (`Vote`) or 3 (`Commit`)). -/
def hsApplyK (c : WalHsC) (p : Nat × Wire.FVal) : WalHsC :=
  { c with
    term := ((Wire.lastVarint [p] 1).map (BitVec.ofNat 64)).or c.term
    vote := ((Wire.lastVarint [p] 2).map (BitVec.ofNat 64)).or c.vote
    commit := ((Wire.lastVarint [p] 3).map (BitVec.ofNat 64)).or c.commit }

/-- **Decoded records and unknown fields merged into `c`**: the records in order, the unknown fields
appended. -/
def hsMerge (c : WalHsC) (p : List (Nat × Wire.FVal) × List w8) : WalHsC :=
  { p.1.foldl hsApplyK c with uf := c.uf ++ p.2 }

/-- **`bs` decoded into a hard state holding `c`** (protobuf-go's `unmarshalPointer`, merging), or
`none` where it errs. -/
def hsDecodeInto (c : WalHsC) (bs : List w8) : Option WalHsC :=
  (Wire.decode hsSchema bs).map (hsMerge c)

/-- The empty hard state (`HardState{}`). -/
def hsEmpty : WalHsC := ⟨none, none, none, []⟩

/-- **`proto.Unmarshal` into a `raftpb.HardState`**: what the hard state then holds exactly, or `none` where
it returns an error. -/
def hsDecodeC (bs : List w8) : Option WalHsC := hsDecodeInto hsEmpty bs

/-- **Decoding a `raftpb.HardState`'s bytes** (`proto.Unmarshal`): the model (what the getters read)
of `hsDecodeC bs`, or `none`. (Until 2026-12-03 opaque, its round trip the axiom `hsEncC_ok`.) -/
def hsDecode (bs : List w8) : Option HardStateM := (hsDecodeC bs).map WalHsC.model

/-- A hard state's records (`hsEnc`'s, as `Wire.lean`'s). -/
def hsRecs (c : WalHsC) : List (Nat × Wire.FVal) :=
  Wire.optF 1 (fun x : w64 => .varint (uint.nat x)) c.term ++
  Wire.optF 2 (fun x : w64 => .varint (uint.nat x)) c.vote ++
  Wire.optF 3 (fun x : w64 => .varint (uint.nat x)) c.commit

theorem optVarintField_wire (num : Nat) (o : Option w64) :
    optVarintField num (o.map uint.nat) =
      Wire.encFields (Wire.optF num (fun x : w64 => .varint (uint.nat x)) o) := by
  cases o <;>
    simp [optVarintField, Wire.optF, Wire.encFields, Wire.record, Wire.tag, Wire.FVal.wt,
      Wire.FVal.payload]

theorem hsEnc_wire (c : WalHsC) : hsEnc c = Wire.encode (hsRecs c) c.uf := by
  simp only [hsEnc, Wire.encode, hsRecs, Wire.encFields_append, optVarintField_wire]

/-- **A hard state's encoding decodes back to exactly it** (`Wire.decode_encode`). -/
theorem hsDecodeC_hsEnc (c : WalHsC) (hu : ufWire hsSchema c.uf) : hsDecodeC (hsEnc c) = some c := by
  have hf : ∀ x : w64, uint.nat x < 2 ^ 64 := fun x => by word
  have hok : ∀ p ∈ hsRecs c, Wire.RecOk hsSchema p := by
    intro p hp
    simp only [hsRecs, List.mem_append] at hp
    rcases hp with (hp | hp) | hp
    · cases ht : c.term <;> simp [ht, Wire.optF] at hp; subst hp
      exact ⟨by simp, by simp, rfl, hf _⟩
    · cases ht : c.vote <;> simp [ht, Wire.optF] at hp; subst hp
      exact ⟨by simp, by simp, rfl, hf _⟩
    · cases ht : c.commit <;> simp [ht, Wire.optF] at hp; subst hp
      exact ⟨by simp, by simp, rfl, hf _⟩
  rw [hsDecodeC, hsDecodeInto, hsEnc_wire, Wire.decode_encode hok hu]
  rcases c with ⟨t, v, m, uf⟩
  cases t <;> cases v <;> cases m <;>
    simp [hsRecs, Wire.optF, hsMerge, hsApplyK, hsEmpty, uint.nat, Wire.lastVarint]

end pure

/-- **`raftpb.HardState`'s encoding round-trips** (until 2026-12-03 the axiom at the trust boundary;
now a theorem, from `hsDecodeC_hsEnc`; statement unchanged, the size premise unused). -/
theorem hsEncC_ok [GooseExts] (c : WalHsC) : ufWire hsSchema c.uf → hsSize c < 2 ^ 63 →
    hsDecode (hsEnc c) = some c.model := by
  intro hu _
  simp only [hsDecode, hsDecodeC_hsEnc c hu, Option.map_some]

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- A frozen hard state's unknown fields are valid at `hsSchema`. -/
theorem hsRoC_uf (l : Loc) (c : WalHsC) : hsRoC (GF := GF) l c ⊢ ⌜ufWire hsSchema c.uf⌝ := by
  unfold hsRoC
  iintro ⟨-, Hpb⟩
  ihave %H := pbMsg_ufWire (GF := GF) raftpb.HardState l c.uf $$ Hpb
  ipureintro
  rwa [show PbGoType.goTy raftpb.HardState = raftpb.HardState.ty from rfl, pbSchemaOf_hardState] at H

/-- **A decoded `*raftpb.HardState` at `l` holding exactly `c`, owned whole** (as `snapOwnC`: the
decoded message is fresh, and protobuf-go keeps no reference to it after `Unmarshal` returns), its
unknown fields valid at `hsSchema`. -/
def hsDecC (l : Loc) (c : WalHsC) : IProp GF :=
  iprop(hsOwnC l c ∗ ⌜ufWire hsSchema c.uf⌝)

/-- **The store of a hard state** (each scalar `nil` if zero). -/
def hsTree (m : HardStateM) : VTree :=
  .strct raftpb.HardState.ty
    [(go!"Term", go.GoType.PointerType go.uint64), (go!"Vote", go.GoType.PointerType go.uint64),
     (go!"Commit", go.GoType.PointerType go.uint64)]
    [cellTree go.uint64 m.Term', cellTree go.uint64 m.Vote', cellTree go.uint64 m.Commit']

/-- **`raftpb.HardState` at its wire content: the data** (no axiom). -/
def pbHsM : PbModelC GF where
  ty := raftpb.HardState.ty
  M := HardStateM
  ro l m := iprop(∃ c, hsRoC l c ∗ ⌜c.model = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := hsDecode bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val raftpb.HardState))
  dec l m := iprop(∃ c, hsDecC l c ∗ ⌜c.model = m⌝)
  C := WalHsC
  roC := hsRoC
  roC_persistent _ _ := inferInstance
  modelOf := WalHsC.model
  levels c := [(hsSchema, c.uf)]
  size := hsSize
  tree := hsTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := hsRoC_uf l c $$ H
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC l c := hsDecC l c
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`raftpb.HardState` at its wire content** (the registered instance): the data and the encoder
`hsEnc`, whose `enc_ok` is `hsEncC_ok` (a theorem since 2026-12-03). -/
def pbHsC : PbTypeC GF where
  data := pbHsM
  encd := { enc := hsEnc
            enc_ok := fun c _ hu hs => ⟨hsEncC_ok c (hu _ (List.mem_singleton.2 rfl)) hs, rfl⟩ }

@[simp] theorem pbEncC_pbHsC (c : WalHsC) : pbEncC (pbHsC (GF := GF)) c = hsEnc c := rfl
@[simp] theorem pbHsC_ty : (pbHsC (GF := GF)).data.ty = raftpb.HardState.ty := rfl
@[simp] theorem pbHsC_roC : (pbHsC (GF := GF)).data.roC = hsRoC := rfl
@[simp] theorem pbHsC_C : (pbHsC (GF := GF)).data.C = WalHsC := rfl
@[simp] theorem pbHsC_modelOf : (pbHsC (GF := GF)).data.modelOf = WalHsC.model := rfl
@[simp] theorem pbHsC_size : (pbHsC (GF := GF)).data.size = hsSize := rfl
@[simp] theorem pbHsC_marshals (m : HardStateM) : (pbHsC (GF := GF)).data.marshals m = True := rfl
@[simp] theorem pbHsC_decC (l : Loc) (c : WalHsC) : (pbHsC (GF := GF)).data.decC l c = hsDecC l c := rfl

end defs

/-! (#37 S5, 2026-12-03) Until then the registration axiom `pbHsC_reg` (`pbModelOf GF raftpb.HardState.ty = some pbHsC`) stood
here; the generic `proto` specs now take `PbCodecOk pbHsC`, proved from the type's methods
(`PbHardStateCodecOk.lean`, `pbHsC_codecOk`). (The registration's review note stays true of the instance: its
decoded object `decC` is `hsDecC`, which owns the unknown fields (`unknownFields ↦ us ∗ us ↦* uf` at 1), not
raft's `pbMsg` (frozen `↦□`): the WAL's `readAll` resets its `state` and `verifyRange` decodes into one
`state` again and again, which is sound only because of that ownership. Moving `HardState`'s `decC` onto
`pbMsg` would make those writes into a handed-out message (review of 2026-12-03, target 2;
`notes/axiom-review/pbmsg-uf-frozen.md`).) -/

/-! ## `Sat` (the model-param gate's rule 7) -/

section sat
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.raftpb.Assumptions]
variable [package_sem' : go_etcd_io.raft.v3.Assumptions]

/-- **A hard state's struct literal**: its value, which, stored anywhere, is a decoded hard state at
some wire content with the model `m`. -/
theorem treeWp_hsTree (m : HardStateM) (Φ : val → IProp GF) :
    (∀ x : raftpb.HardState, (∀ p : Loc, p ↦ x ={⊤}=∗ ∃ c, hsDecC p c ∗ ⌜c.model = m⌝) -∗
      Φ #x) ⊢
      treeWp (hsTree m) Φ := by
  iintro H
  simp only [hsTree, treeWp, treeWpL]
  iapply treeWp_cell
  iintro %pt Hpt
  isplitr
  · ipureintro; exact isPanic_intoVal pt
  iapply treeWp_cell
  iintro %pv Hpv
  isplitr
  · ipureintro; exact isPanic_intoVal pv
  iapply treeWp_cell
  iintro %pc Hpc
  isplitr
  · ipureintro; exact isPanic_intoVal pc
  simp [litBody, strctKes, kesσ, envσ]
  wp_auto
  iapply H
  iintro %l Hl
  ihave %Hnn := typedPointsto_not_null $$ Hl
  icases typedPointsto_split _ _ _ $$ Hl with Hl
  simp only [TypedPointsto.typedPointstoDef]
  icases Hl with ⟨HS, HT, HV, HC, HU, HSC, -⟩
  ihave Hnil := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  imod optCell_freeze pt m.Term' $$ Hpt with ⟨%o1, #c1, %h1⟩
  imod optCell_freeze pv m.Vote' $$ Hpv with ⟨%o2, #c2, %h2⟩
  imod optCell_freeze pc m.Commit' $$ Hpc with ⟨%o3, #c3, %h3⟩
  imodintro
  iexists ⟨o1, o2, o3, []⟩
  unfold hsDecC hsOwnC
  isplitl
  · isplitl
    · iexists pt, pv, pc, _, _, _
      isplitr
      · ipureintro; exact Hnn
      simp only
      iframe
      isplitr; · iexact c1
      isplitr; · iexact c2
      isplitr; · iexact c3
      iexact Hnil
    · ipureintro; exact ufWire_nil _
  · ipureintro
    cases m
    simp only [WalHsC.model] at h1 h2 h3 ⊢
    rw [← h1, ← h2, ← h3]
    rfl

/-- **`pbHsC`'s decoded model is satisfiable** by the generic store. -/
theorem pbHsC_sat : (pbHsM (GF := GF)).Sat := by
  refine ⟨⟨raftpb.HardState, inferInstance, inferInstance,
    (inferInstance : IntoValTyped raftpb.HardState raftpb.HardState.ty), fun l => .rfl⟩, ?_⟩
  intro m l
  simp only [pbHsM]
  iintro Hl
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := raftpb.HardState) (ty := raftpb.HardState.ty) l
    (zero_val raftpb.HardState))
  iapply (treeWp_hsTree (GF := GF) m)
  iintro %x Hx
  iexists x
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro Hl
  iapply Hx $$ Hl

end sat

end EtcdGrove
end Perennial
