/-
**`client.ClientBatch` as a registered protobuf message type at its wire content** (QuePaxa's
`raxos/proto/client`, the one message QuePaxa sends with `proto.Marshal`/`proto.Unmarshal`:
`clientwrapper.go`, between the clients and the proxies), in the pattern of `walpb.Snapshot`
(`Proof/go_etcd_io/etcd/server/v3/storage/wal/walpb/PbSnapshot.lean`): step 1 of
`notes/quepaxa-plain-plan.md` (§8), axioms 1 and 2 of its §9. The proxy and the client marshal and
unmarshal it with the generic `proto.MarshalPb.spec`/`UnmarshalPb.spec` at `pbClientBatchC`
(`Hyp.lean`'s `PbSpecs`; step 5, item 7).

`client.proto` (proto3):

    message ClientBatch {
      int64 sender = 1;
      message SingleMessage { string message = 1; }
      repeated SingleMessage messages = 2;
      string id = 3;
    }

- **The wire content** `CbC`: `Sender`, the messages (each its `Message` and its own unknown fields,
  `CbSingleC`), `Id`, the batch's unknown fields. Its model `CbM` (`CbC.model`): what the program reads,
  `Sender`, the messages' strings, `Id` (`CbM.batch`: the consensus proof's `Batch`).
- **The encoder** `cbEnc` is a transparent Lean function (`Msg.lean`'s `encBatch` with each level's
  unknown fields appended, as protobuf-go appends them after the known fields: `cbEnc_noUF`), the
  decoder `cbDecode` opaque. The schemas `cbSchema`, `cbSingleSchema`: each declared number with the
  wire type its decoder takes.
- `cbRoC l c`: a frozen `*ClientBatch` holding exactly `c` (field-wise persistent points-tos, its
  messages frozen too), each level's runtime fields (`state`, `sizeCache`, `unknownFields`) in an
  invariant (`cbHidden`, `cbSingleHidden`: `state` unset or the type's own `MessageInfo`, `stateOk`, as
  `Msg.lean`'s `rtCB` since dsv-fix6), and `isPkgInit pkg_id.raxos.proto.client` (dsv-fix6: the
  generated `ProtoReflect` indexes the package's message-type table, which only its generated `init`
  fills; `notes/axiom-review/dsv-fix6/quepaxa-pb.md`, counterexample C).
- `cbOwnC l c`: the decoded object, owned whole: what `proto.Unmarshal` leaves.

**Trusted, pending the trust-base review** (two axioms, as for every registered type):
- `cbEncC_ok`: protobuf-go decodes `cbEnc c` back to `c`'s model when both levels' unknown fields
  are valid at their schemas and every string is valid UTF-8 (`batchOk`; protobuf-go refuses a proto3
  string that is not, both ways). Measured: `examples/dsverify/quepaxa/examples/raxospb/`
  (`clientbatch_test.go`: 200,000 random contents, `proto.Marshal`/`proto.Size` against
  `cbEnc`/`cbSize`, `proto.Unmarshal(cbEnc c)` giving back exactly `c` at both levels, the descriptors
  against the schemas, invalid UTF-8 refused both ways; `clientbatch_adv_test.go`: unknown fields with
  groups, groups 10001 deep (10002 refused by both), large and reserved numbers, declared numbers
  with other wire types, non-minimal values, at both levels).
- `pbClientBatchC_reg`: the registration, of the exact shape `pbModelOf GF ClientBatch.ty = some …`.
-/
module

public import Proof.google_golang_org.protobuf.proto.InvProto
public import QuePaxa.Proof.raxos.Msg
public import QuePaxa.Proof.raxos.replica.src.PerTypeConsensusDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial.raxos.msg

open Iris Iris.BI Perennial.EtcdGrove
open Perennial.raxos.pure (Batch)

/-! ## The wire content and its model -/

/-- **A `ClientBatch_SingleMessage`'s wire content**: its `Message`, its unknown fields. -/
structure CbSingleC where
  str : GoString
  uf : List w8
deriving DecidableEq

/-- **A `ClientBatch`'s wire content**: `Sender`, the messages, `Id`, the unknown fields. -/
structure CbC where
  sender : w64
  msgs : List CbSingleC
  id : GoString
  uf : List w8
deriving DecidableEq

/-- **A `ClientBatch`'s model**: what the program reads (`Sender`, the messages' strings, `Id`). -/
structure CbM where
  sender : w64
  cmds : List GoString
  id : GoString
deriving DecidableEq

/-- The model of a wire content. -/
def CbC.model (c : CbC) : CbM := ⟨c.sender, c.msgs.map (·.str), c.id⟩

/-- **A model as the consensus proof's `Batch`** (the sender as the `int64` it is). -/
def CbM.batch (m : CbM) : Batch := ⟨m.id, sint.Z m.sender, m.cmds⟩

/-- `ClientBatch`'s schema: `sender` (int64: varint), `messages` (a message: length-delimited), `id`
(a string: length-delimited). Checked against the descriptor by `TestClientBatchSchema`. -/
def cbSchema : FieldSchema := [(1, [0]), (2, [2]), (3, [2])]

/-- `ClientBatch_SingleMessage`'s schema: `message` (a string). -/
def cbSingleSchema : FieldSchema := [(1, [2])]

/-- Each level's schema and unknown fields: the batch's, then each message's. -/
def CbC.levels (c : CbC) : List (FieldSchema × List w8) :=
  (cbSchema, c.uf) :: c.msgs.map (fun s => (cbSingleSchema, s.uf))

/-- **A single message's encoding**: its string (omitted when empty), then its unknown fields. -/
def cbSingleEnc (s : CbSingleC) : List w8 := fStr 1 s.str ++ s.uf

/-- **A `ClientBatch`'s encoding** (`proto.Marshal`'s, deterministic for this type: fields in number
order, a field at its zero value omitted, each message always written, each level's unknown fields
last). Transcribed by `cbEnc` in `examples/dsverify/quepaxa/examples/raxospb/clientbatch_test.go`. -/
def cbEnc (c : CbC) : List w8 :=
  fVarint 1 (sint.Z c.sender) ++ (c.msgs.map (fun s => fBytes 2 (cbSingleEnc s))).flatten ++
    fStr 3 c.id ++ c.uf

/-- **protobuf's size of a `ClientBatch`** (`proto.Size`): its encoding's length. -/
def cbSize (c : CbC) : Nat := (cbEnc c).length

/-- With no unknown fields, the encoding is `Msg.lean`'s `encBatch` of the model. -/
theorem cbEnc_noUF (c : CbC) (hu : c.uf = []) (hs : ∀ s ∈ c.msgs, s.uf = []) :
    cbEnc c = encBatch c.model.batch := by
  have hm : c.msgs.map (fun s => fBytes 2 (cbSingleEnc s)) =
      (c.msgs.map (·.str)).map (fun m => fBytes 2 (encSingle m)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro s h
    simp [cbSingleEnc, encSingle, hs s h]
  simp only [cbEnc, encBatch, CbC.model, CbM.batch, hu, List.append_nil, hm]

/-- **The wire content of a batch with no unknown fields** (each command one message): what the
program builds and what a decode of `encBatch b` gives back. -/
def cbOfBatch (b : Batch) : CbC := ⟨W64 b.sender, b.cmds.map (fun m => ⟨m, []⟩), b.id, []⟩

theorem cbOfBatch_batch (b : Batch) (h : i64Ok b.sender) : (cbOfBatch b).model.batch = b := by
  obtain ⟨id, s, cmds⟩ := b
  unfold i64Ok at h
  have hs : sint.Z (W64 s) = s := by word
  simp [cbOfBatch, CbC.model, CbM.batch, List.map_map, Function.comp_def, hs]

theorem cbOfBatch_levels (b : Batch) : ∀ p ∈ (cbOfBatch b).levels, ufWire p.1 p.2 := by
  intro p hp
  simp only [cbOfBatch, CbC.levels, List.map_map, List.mem_cons, List.mem_map] at hp
  rcases hp with rfl | ⟨s, -, rfl⟩ <;> exact ufWire_nil _

theorem cbEnc_cbOfBatch (b : Batch) (h : i64Ok b.sender) : cbEnc (cbOfBatch b) = encBatch b := by
  rw [cbEnc_noUF _ rfl (by
    intro s hs
    simp only [cbOfBatch, List.mem_map] at hs
    obtain ⟨m, -, rfl⟩ := hs
    rfl), cbOfBatch_batch b h]

/-- **Decoding a `ClientBatch`'s bytes** (opaque: `proto.Unmarshal`): the model, or `none`. -/
opaque cbDecode (bs : List w8) : Option CbM

/-- **The trust boundary: `ClientBatch`'s encoding** (pending the trust-base review; see the file
header): with both levels' unknown fields valid at their schemas and every string valid UTF-8,
protobuf-go decodes `cbEnc c` back to `c`'s model. -/
axiom cbEncC_ok (c : CbC) : (∀ p ∈ c.levels, ufWire p.1 p.2) → cbSize c < 2 ^ 63 →
    batchOk c.model.batch → cbDecode (cbEnc c) = some c.model

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-! ## The frozen object -/

/-- **The runtime fields of a frozen `*ClientBatch`** (protobuf writes `state` and `sizeCache` while
marshalling, so they stay in an invariant; `unknownFields` with them, as `PbSnapshot.lean`'s
`snapHidden`): `state` unset or `ClientBatch`'s `MessageInfo`. -/
def cbHidden (l : Loc) (uf : List w8) : IProp GF :=
  iprop(inv pbRtN iprop(∃ (st : google_golang_org.protobuf.internal.impl.MessageState)
      (sc : w32) (us : GoSlice),
    l.[raxos.proto.client.ClientBatch, go!"state"] ↦ st ∗
      l.[raxos.proto.client.ClientBatch, go!"sizeCache"] ↦ sc ∗
      l.[raxos.proto.client.ClientBatch, go!"unknownFields"] ↦ us ∗ us ↦* uf ∗
      ⌜stateOk (clientMI 0) st⌝))

/-- The runtime fields of a frozen `*ClientBatch_SingleMessage`. -/
def cbSingleHidden (l : Loc) (uf : List w8) : IProp GF :=
  iprop(inv pbRtN iprop(∃ (st : google_golang_org.protobuf.internal.impl.MessageState)
      (sc : w32) (us : GoSlice),
    l.[raxos.proto.client.ClientBatch_SingleMessage, go!"state"] ↦ st ∗
      l.[raxos.proto.client.ClientBatch_SingleMessage, go!"sizeCache"] ↦ sc ∗
      l.[raxos.proto.client.ClientBatch_SingleMessage, go!"unknownFields"] ↦ us ∗ us ↦* uf ∗
      ⌜stateOk (clientMI 2) st⌝))

/-- **A frozen `*ClientBatch_SingleMessage` holding exactly `s`.** -/
def cbSingleRoC (p : Loc) (s : CbSingleC) : IProp GF :=
  iprop(⌜p ≠ null⌝ ∗ p.[raxos.proto.client.ClientBatch_SingleMessage, go!"Message"] ↦□ s.str ∗
    cbSingleHidden p s.uf)

/-- **A frozen `*ClientBatch` at `l` holding exactly `c`**, its package initialized (see the file
header), every level's unknown fields valid. -/
def cbRoC (l : Loc) (c : CbC) : IProp GF :=
  iprop(∃ (ms : GoSlice) (ps : List Loc),
    ⌜l ≠ null⌝ ∗
    l.[raxos.proto.client.ClientBatch, go!"Sender"] ↦□ c.sender ∗
    l.[raxos.proto.client.ClientBatch, go!"Messages"] ↦□ ms ∗ ms ↦*□ ps ∗
    ([∗list] s;p ∈ c.msgs;ps, cbSingleRoC p s) ∗
    l.[raxos.proto.client.ClientBatch, go!"Id"] ↦□ c.id ∗
    cbHidden l c.uf ∗ ⌜∀ p ∈ c.levels, ufWire p.1 p.2⌝ ∗
    isPkgInit (PROP := IProp GF) pkg_id.raxos.proto.client)

instance cbHidden_persistent (l : Loc) (uf : List w8) :
    Persistent (cbHidden (GF := GF) l uf) := by unfold cbHidden; infer_instance
instance cbSingleHidden_persistent (l : Loc) (uf : List w8) :
    Persistent (cbSingleHidden (GF := GF) l uf) := by unfold cbSingleHidden; infer_instance
instance cbSingleRoC_persistent (p : Loc) (s : CbSingleC) :
    Persistent (cbSingleRoC (GF := GF) p s) := by unfold cbSingleRoC; infer_instance

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
instance cbRoC_persistent (l : Loc) (c : CbC) : Persistent (cbRoC (GF := GF) l c) := by
  unfold cbRoC; infer_instance

/-- A frozen batch's unknown fields are valid at every level. -/
theorem cbRoC_uf (l : Loc) (c : CbC) : cbRoC (GF := GF) l c ⊢ ⌜∀ p ∈ c.levels, ufWire p.1 p.2⌝ := by
  unfold cbRoC
  iintro ⟨%ms, %ps, -, -, -, -, -, -, -, %Hu, -⟩
  ipureintro; exact Hu

/-! ## The decoded object -/

/-- **A decoded `*ClientBatch_SingleMessage` holding exactly `s`, owned.** -/
def cbSingleOwnC (p : Loc) (s : CbSingleC) : IProp GF :=
  iprop(∃ v : raxos.proto.client.ClientBatch_SingleMessage,
    p ↦ v ∗ ⌜v.Message' = s.str ∧ stateOk (clientMI 2) v.state'⌝ ∗ v.unknownFields' ↦* s.uf)

/-- **A decoded `*ClientBatch` at `l` holding exactly `c`, owned whole** (the decoded message is
fresh, and protobuf-go keeps no reference to it after `Unmarshal` returns), every level's unknown
fields valid. -/
def cbOwnC (l : Loc) (c : CbC) : IProp GF :=
  iprop(∃ (v : raxos.proto.client.ClientBatch) (ps : List Loc),
    l ↦ v ∗ ⌜v.Sender' = c.sender ∧ v.Id' = c.id ∧ stateOk (clientMI 0) v.state'⌝ ∗
    v.Messages' ↦* ps ∗ ([∗list] s;p ∈ c.msgs;ps, cbSingleOwnC p s) ∗
    v.unknownFields' ↦* c.uf ∗ ⌜∀ p ∈ c.levels, ufWire p.1 p.2⌝)

/-! ## The registered instance -/

/-- **The store of a single message** (a fresh pointer to its struct). -/
def cbSingleTree (m : GoString) : VTree :=
  .ptr raxos.proto.client.ClientBatch_SingleMessage.ty
    (.strct raxos.proto.client.ClientBatch_SingleMessage.ty [(go!"Message", go.string)] [.leaf #m])

/-- **The store of a batch** (its messages `nil` if none, as protobuf-go decodes them). -/
def cbTree (m : CbM) : VTree :=
  .strct raxos.proto.client.ClientBatch.ty
    [(go!"Sender", go.int64),
     (go!"Messages", go.GoType.SliceType (go.GoType.PointerType raxos.proto.client.ClientBatch_SingleMessage.ty)),
     (go!"Id", go.string)]
    [.leaf #m.sender,
     sliceTree (go.GoType.PointerType raxos.proto.client.ClientBatch_SingleMessage.ty) (m.cmds.map cbSingleTree),
     .leaf #m.id]

/-- **`client.ClientBatch` at its wire content: the data** (no axiom). -/
def pbClientBatchM : PbModelC GF where
  ty := raxos.proto.client.ClientBatch.ty
  M := CbM
  ro l m := iprop(∃ c, cbRoC l c ∗ ⌜c.model = m⌝)
  ro_persistent _ _ := inferInstance
  marshals m := batchOk m.batch
  wire m bs := cbDecode bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val raxos.proto.client.ClientBatch))
  dec l m := iprop(∃ c, cbOwnC l c ∗ ⌜c.model = m⌝)
  C := CbC
  roC := cbRoC
  roC_persistent _ _ := inferInstance
  modelOf := CbC.model
  levels := CbC.levels
  size := cbSize
  tree := cbTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := cbRoC_uf l c
  decC l c := cbOwnC l c
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`client.ClientBatch` at its wire content** (the registered instance): the data and the encoder
`cbEnc`, whose `enc_ok` is `cbEncC_ok`. -/
def pbClientBatchC : PbTypeC GF where
  data := pbClientBatchM
  encd := { enc := cbEnc
            enc_ok := fun c hm hu hs => ⟨cbEncC_ok c hu hs hm, rfl⟩ }

@[simp] theorem pbEncC_pbClientBatchC (c : CbC) : pbEncC (pbClientBatchC (GF := GF)) c = cbEnc c := rfl
@[simp] theorem pbClientBatchC_ty :
    (pbClientBatchC (GF := GF)).data.ty = raxos.proto.client.ClientBatch.ty := rfl
@[simp] theorem pbClientBatchC_roC : (pbClientBatchC (GF := GF)).data.roC = cbRoC := rfl
@[simp] theorem pbClientBatchC_C : (pbClientBatchC (GF := GF)).data.C = CbC := rfl
@[simp] theorem pbClientBatchC_modelOf : (pbClientBatchC (GF := GF)).data.modelOf = CbC.model := rfl
@[simp] theorem pbClientBatchC_size : (pbClientBatchC (GF := GF)).data.size = cbSize := rfl
@[simp] theorem pbClientBatchC_decC (l : Loc) (c : CbC) :
    (pbClientBatchC (GF := GF)).data.decC l c = cbOwnC l c := rfl

end defs

/-- **The registration** of `pbClientBatchC` (exact shape; pending the trust-base review): the one model
of the Go type `client.ClientBatch` at its wire content. -/
axiom pbClientBatchC_reg [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
    [GoGlobalContext] {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics] :
    pbModelOf GF raxos.proto.client.ClientBatch.ty = some (pbClientBatchC (GF := GF))

/-! ## `Sat` (the model-param gate's rule 7) -/

section sat
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : raxos.proto.client.Assumptions]

/-- **A single message's store**: a fresh pointer to an owned message holding `m`, no unknown
fields. -/
theorem treeWp_cbSingle (m : GoString) (Φ : val → IProp GF) :
    (∀ p : Loc, cbSingleOwnC p ⟨m, []⟩ -∗ Φ #p) ⊢ treeWp (cbSingleTree m) Φ := by
  iintro H
  unfold cbSingleTree
  iapply (treeWp_ptr (V := raxos.proto.client.ClientBatch_SingleMessage))
  simp only [treeWp, treeWpL]
  simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iintro %p Hp
  ihave Hnil := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  iapply H
  unfold cbSingleOwnC
  iexists _
  iframe Hp
  isplitr
  · ipureintro; exact ⟨rfl, stateOk_zero _⟩
  iexact Hnil

/-- **`pbClientBatchM`'s decoded model is satisfiable** by the generic store. -/
theorem pbClientBatchM_sat : (pbClientBatchM (GF := GF)).Sat := by
  refine ⟨⟨raxos.proto.client.ClientBatch, inferInstance, inferInstance,
    (inferInstance : IntoValTyped raxos.proto.client.ClientBatch raxos.proto.client.ClientBatch.ty),
    fun l => .rfl⟩, ?_⟩
  intro m l
  simp only [pbClientBatchM]
  iintro Hl
  iapply (storeInto_wp_typed (V := raxos.proto.client.ClientBatch)
    (ty := raxos.proto.client.ClientBatch.ty) l (zero_val raxos.proto.client.ClientBatch))
  simp only [cbTree, treeWp, treeWpL, isPanic_intoVal]
  isplitr
  · ipureintro; trivial
  iapply (treeWp_sliceMap (V := Loc) cbSingleTree (fun s p => cbSingleOwnC (GF := GF) p ⟨s, []⟩)
    (fun a Φ => treeWp_cbSingle a Φ))
  iintro %ps %sl %Hps Hs Hsl -
  isplitr
  · ipureintro; exact isPanic_intoVal sl
  simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro Hl
  ihave Hnil := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  iexists ⟨m.sender, m.cmds.map (fun s => ⟨s, []⟩), m.id, []⟩
  isplitl
  · unfold cbOwnC
    iexists _, ps
    iframe Hl Hsl
    isplitr
    · ipureintro; exact ⟨rfl, rfl, stateOk_zero _⟩
    isplitl [Hs]
    · iapply (BigSepL2.bigSepL2_map_left (fun s => (⟨s, []⟩ : CbSingleC))).2
      iexact Hs
    isplitl
    · iexact Hnil
    ipureintro
    intro p hp
    simp only [CbC.levels, List.map_map, List.mem_cons, List.mem_map] at hp
    rcases hp with rfl | ⟨s, -, rfl⟩ <;> exact ufWire_nil _
  ipureintro
  rcases m with ⟨se, cm, id⟩
  simp [CbC.model, List.map_map, Function.comp_def]

end sat

/-! ## The decoded and frozen objects as the program's representations (`Msg.lean`'s) -/

section rep
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : raxos.proto.client.Assumptions]

/-- A decoded single message with no unknown fields is the program's owned representation. -/
theorem cbSingleOwnC_repCSingle (p : Loc) (m : GoString) :
    cbSingleOwnC (GF := GF) p ⟨m, []⟩ ⊢ repCSingle p (DFrac.own 1) m := by
  unfold cbSingleOwnC repCSingle
  iintro ⟨%v, Hp, %Hv, Hu⟩
  ihave %Hul := ownSlice_len _ _ _ $$ Hu
  iexists v
  rw [ptCSingle_own]
  isplitl [Hp]
  · iframe Hp; ipureintro; exact Hv.2
  obtain ⟨h1, h2⟩ := Hul
  simp only [List.length_nil] at h1
  isplitr
  · ipureintro; word
  · ipureintro; exact Hv.1

/-- **A decoded batch with no unknown fields is the program's owned representation** (what
`unmarshalB` hands the proxy and the client). -/
theorem cbOwnC_repCB (l : Loc) (b : Batch) (h : i64Ok b.sender) :
    cbOwnC (GF := GF) l (cbOfBatch b) ⊢ repCB l (DFrac.own 1) b := by
  unfold cbOwnC repCB
  simp only [cbOfBatch]
  iintro ⟨%v, %ps, Hl, %Hv, Hms, Hps, Hu, -⟩
  ihave %Hul := ownSlice_len _ _ _ $$ Hu
  iexists v
  rw [ptCB_own]
  isplitl [Hl]
  · iframe Hl; ipureintro; exact Hv.2.2
  unfold repCBVal
  iexists ps
  obtain ⟨h1, h2⟩ := Hul
  simp only [List.length_nil] at h1
  isplitr
  · ipureintro
    unfold i64Ok at h
    refine ⟨?_, Hv.2.1, by word⟩
    rw [Hv.1]; word
  iframe Hms
  iapply repList_of_sepL2 repCSingle (DFrac.own 1) (fun _ => True) b.cmds ps (fun _ _ => trivial)
  ihave Hps := (BigSepL2.bigSepL2_map_left (fun m => (⟨m, []⟩ : CbSingleC))
    (Φ := fun _ s p => cbSingleOwnC (GF := GF) p s) (l1 := b.cmds) (l2 := ps)).1 $$ Hps
  iapply (BigSepL2.bigSepL2_impl (Φ := fun _ m p => cbSingleOwnC (GF := GF) p ⟨m, []⟩)) $$ Hps
  imodintro
  iintro %k %m %p %_ %_ H %_
  iapply cbSingleOwnC_repCSingle $$ H

/-- **Freezing a fresh `*ClientBatch_SingleMessage`** (a literal: no unknown fields): its runtime
fields go to an invariant, its `Message` is persisted. -/
theorem cbSingle_freeze (E : CoPset) (p : Loc) (x : raxos.proto.client.ClientBatch_SingleMessage)
    (hu : x.unknownFields' = slice.nil) (hst : stateOk (clientMI 2) x.state') :
    typedPointsto (GF := GF) p x (DFrac.own 1) ⊢ |={E}=> cbSingleRoC p ⟨x.Message', []⟩ := by
  iintro Hx
  ihave %Hnn := typedPointsto_not_null $$ Hx
  iStructNamed Hx
  rw [hu]
  ihave Hnil := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  imod inv_alloc pbRtN E (iprop(∃ (st : google_golang_org.protobuf.internal.impl.MessageState)
      (sc : w32) (us : GoSlice),
    p.[raxos.proto.client.ClientBatch_SingleMessage, go!"state"] ↦ st ∗
      p.[raxos.proto.client.ClientBatch_SingleMessage, go!"sizeCache"] ↦ sc ∗
      p.[raxos.proto.client.ClientBatch_SingleMessage, go!"unknownFields"] ↦ us ∗ us ↦* ([] : List w8) ∗
      ⌜stateOk (clientMI 2) st⌝)) $$ [state sizeCache unknownFields Hnil] with #Hi
  · inext
    iexists x.state', x.sizeCache', slice.nil
    iframe
    isplitl [Hnil]
    · iexact Hnil
    ipureintro; exact hst
  ipersist Message
  imodintro
  unfold cbSingleRoC cbSingleHidden
  iframe #
  ipureintro; exact Hnn

/-- Freezing fresh single messages, one per command. -/
theorem cbSingles_freeze (E : CoPset) : ∀ (ms : List GoString) (ps : List Loc),
    ([∗list] m;p ∈ ms;ps, ∃ x : raxos.proto.client.ClientBatch_SingleMessage,
        typedPointsto (GF := GF) p x (DFrac.own 1) ∗
        ⌜x.Message' = m ∧ x.unknownFields' = slice.nil ∧ stateOk (clientMI 2) x.state'⌝) ⊢
      |={E}=> [∗list] m;p ∈ ms;ps, cbSingleRoC (GF := GF) p ⟨m, []⟩
  | [], [] => by iintro -; imodintro; iapply BigSepL2.bigSepL2_nil.2; iempintro
  | [], _ :: _ => by
    iintro H
    ihave %Hl := BigSepL2.bigSepL2_length $$ H
    simp at Hl
  | _ :: _, [] => by
    iintro H
    ihave %Hl := BigSepL2.bigSepL2_length $$ H
    simp at Hl
  | m :: ms, p :: ps => by
    iintro H
    icases BigSepL2.bigSepL2_cons.1 $$ H with ⟨⟨%x, Hx, %Hxp⟩, Hs⟩
    obtain ⟨rfl, hu, hst⟩ := Hxp
    imod cbSingle_freeze E p x hu hst $$ Hx with #Hx
    imod cbSingles_freeze E ms ps $$ Hs with Hs
    imodintro
    iapply BigSepL2.bigSepL2_cons.2
    iframe Hx Hs

/-- **Freezing a fresh `*ClientBatch`** (a literal: no unknown fields, at any level) holding the
batch `b`: the frozen object `pbClientBatchC`'s `roC` asks (`proto.MarshalPb.spec`). -/
theorem cbRoC_freeze (E : CoPset) (l : Loc) (v : raxos.proto.client.ClientBatch) (ps : List Loc)
    (b : Batch) (hs : sint.Z v.Sender' = b.sender) (hid : v.Id' = b.id)
    (hu : v.unknownFields' = slice.nil) (hst : stateOk (clientMI 0) v.state') :
    ⊢@{IProp GF} isPkgInit pkg_id.raxos.proto.client -∗ typedPointsto l v (DFrac.own 1) -∗
      v.Messages' ↦* ps -∗
      ([∗list] m;p ∈ b.cmds;ps, ∃ x : raxos.proto.client.ClientBatch_SingleMessage,
        typedPointsto p x (DFrac.own 1) ∗
        ⌜x.Message' = m ∧ x.unknownFields' = slice.nil ∧ stateOk (clientMI 2) x.state'⌝) ={E}=∗
      cbRoC l (cbOfBatch b) := by
  iintro #Hpkg Hv Hms Hps
  have hS : v.Sender' = W64 b.sender := by rw [← hs]; word
  ihave %Hnn := typedPointsto_not_null $$ Hv
  imod ownSlice_persist _ _ _ $$ Hms with #Hms
  imod cbSingles_freeze E b.cmds ps $$ Hps with #Hps
  iStructNamed Hv
  rw [hu]
  ihave Hnil := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  imod inv_alloc pbRtN E (iprop(∃ (st : google_golang_org.protobuf.internal.impl.MessageState)
      (sc : w32) (us : GoSlice),
    l.[raxos.proto.client.ClientBatch, go!"state"] ↦ st ∗
      l.[raxos.proto.client.ClientBatch, go!"sizeCache"] ↦ sc ∗
      l.[raxos.proto.client.ClientBatch, go!"unknownFields"] ↦ us ∗ us ↦* ([] : List w8) ∗
      ⌜stateOk (clientMI 0) st⌝)) $$ [state sizeCache unknownFields Hnil] with #Hi
  · inext
    iexists v.state', v.sizeCache', slice.nil
    iframe
    isplitl [Hnil]
    · iexact Hnil
    ipureintro; exact hst
  ipersist Sender; ipersist Messages; ipersist Id
  imodintro
  unfold cbRoC cbHidden
  iexists v.Messages', ps
  simp only [cbOfBatch]
  rw [← hS, ← hid]
  iframe #
  isplitr
  · ipureintro; exact Hnn
  isplitl
  · iapply (BigSepL2.bigSepL2_map_left (fun m => (⟨m, []⟩ : CbSingleC))
      (Φ := fun _ s p => cbSingleRoC (GF := GF) p s) (l1 := b.cmds) (l2 := ps)).2
    iexact Hps
  ipureintro
  intro p hp
  simp only [CbC.levels, List.map_map, List.mem_cons, List.mem_map] at hp
  rcases hp with rfl | ⟨s, -, rfl⟩ <;> exact ufWire_nil _

/-- A list of representations, one per element (the inverse of `repList_of_sepL2`). -/
theorem sepL2_of_repList {A : Type} (rep : Loc → DFrac → A → IProp GF) (dq : DFrac) :
    ∀ (xs : List A) (ps : List Loc), repList rep ps dq xs ⊢ [∗list] a;p ∈ xs;ps, rep p dq a
  | [], [] => by iintro -; iapply BigSepL2.bigSepL2_nil.2; iempintro
  | [], _ :: _ => by unfold repList; iintro ⟨%Hl, -⟩; simp at Hl
  | _ :: _, [] => by unfold repList; iintro ⟨%Hl, -⟩; simp at Hl
  | x :: xs, p :: ps => by
    unfold repList
    iintro ⟨%Hl, H⟩
    icases (BigSepL.bigSepL_cons (Φ := fun i q => iprop(∃ y, ⌜(x :: xs)[i]? = some y⌝ ∗ rep q dq y))).1
      $$ H with ⟨⟨%y, %Hy, Hy⟩, Hs⟩
    simp only [List.getElem?_cons_zero, Option.some.injEq] at Hy
    subst Hy
    iapply BigSepL2.bigSepL2_cons.2
    iframe Hy
    iapply sepL2_of_repList rep dq xs ps
    unfold repList
    isplitr
    · ipureintro; simpa using Hl
    iapply BigSepL.bigSepL_mono (Φ := fun i q => iprop(∃ y, ⌜(x :: xs)[i + 1]? = some y⌝ ∗ rep q dq y))
      (fun {i q} _ => by
        iintro ⟨%y, %Hy, H⟩
        iexists y; iframe; ipureintro; simpa using Hy) $$ Hs

/-- A frozen batch's `Sender` field. -/
theorem cbRoC_sender (l : Loc) (c : CbC) :
    cbRoC (GF := GF) l c ⊢ l.[raxos.proto.client.ClientBatch, go!"Sender"] ↦□ c.sender := by
  unfold cbRoC
  iintro ⟨%ms, %ps, -, #H, -⟩
  iexact H

end rep

end Perennial.raxos.msg
