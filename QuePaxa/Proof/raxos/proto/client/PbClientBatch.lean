/-
**`client.ClientBatch` as a registered protobuf message type at its wire content** (QuePaxa's
`raxos/proto/client`, the one message QuePaxa sends with `proto.Marshal`/`proto.Unmarshal`:
`clientwrapper.go`, between the clients and the proxies), in the pattern of `walpb.Snapshot`
(`Proof/go_etcd_io/etcd/server/v3/storage/wal/walpb/PbSnapshot.lean`): step 1 of
`notes/quepaxa-plain-plan.md` (§8). The proxy and the client marshal and unmarshal it with the generic
`proto.MarshalPb.spec`/`UnmarshalPb.spec` at `pbClientBatchC` (`Hyp.lean`'s `PbSpecs`; step 5, item 7).

- **The wire content** `CbC`, its model `CbM`, the encoder `cbEnc`, the size `cbSize`, the decoder
  `cbDecode` (a definition since 2026-12-03, `cbDecodeC`) and the round trip `cbEncC_ok` (a theorem since
  2026-12-03): `PbClientBatchWire.lean`, names unchanged.
- `cbRoC l c`: a frozen `*ClientBatch` holding exactly `c` (field-wise persistent points-tos, its
  messages frozen too), each level's runtime fields raft's `pbMsg` (`cbHidden`, `cbSingleHidden`, since
  2026-12-03, pb37-h-cb; `notes/axiom-review/cb-uf-frozen.md`: `state` and `sizeCache` in `pbN`'s invariant
  with the size cache's flag, the unknown fields frozen beside it), every level's unknown fields valid, and
  `isPkgInit pkg_id.raxos.proto.client` (dsv-fix6: the generated `ProtoReflect` indexes the package's
  message-type table, which only its generated `init` fills; `notes/axiom-review/dsv-fix6/quepaxa-pb.md`,
  counterexample C). (Until 2026-12-03 the invariant kept the unknown fields at fraction 1 and `state`
  unset or the type's own `MessageInfo`, `stateOk`, as `Msg.lean`'s `rtCB`; `pbMsg` keeps no `stateOk`: no
  method of the protobuf model reads `state`, and the decoded object `cbOwnC` still says it.)
- **The carriers** (`PbLevelCells`, `notes/decisions.md`, "raft's `pbMsg` with a size-cache flag"): a
  message's frozen `Message` and unknown fields (`cbSingleFz`); a batch's frozen `Sender`, `Id`, unknown
  fields and its messages' slice with each message's carrier, held structurally (`cbFz`), so that two
  carriers of one frozen batch agree on its whole content.
- **The witness** `cbFresh l c`: the batch's flag (`pbFresh`) and each message's (`cbSingleFresh`), at the
  pointers its frozen `Messages` slice holds; `cbCodecFresh` adds `sync/atomic`'s initialization (as
  `snapCodecFresh`: `PbFreshOk`'s append contract gives none, and the cached append sizes the messages).
- `cbOwnC l c`: the decoded object, owned whole: what `proto.Unmarshal` leaves; `cbDecSt l c`, the object
  while decoded or merged into (with its slices' capacities).

**Trusted, pending the trust-base review**: `pbClientBatchC_reg`, the registration, of the exact shape
`pbModelOf GF ClientBatch.ty = some …`. (`cbEncC_ok` was an axiom until 2026-12-03.) The evidence that
the registered encoder is protobuf-go's: `examples/dsverify/quepaxa/examples/raxospb/`
(`clientbatch_test.go`: 200,000 random contents, `proto.Marshal`/`proto.Size` against `cbEnc`/`cbSize`,
`proto.Unmarshal(cbEnc c)` giving back exactly `c` at both levels, the descriptors against the schemas,
invalid UTF-8 refused both ways; `clientbatch_adv_test.go`: unknown fields with groups, groups 10001
deep, large and reserved numbers, declared numbers with other wire types, non-minimal values, at both
levels).
-/
module

public import Proof.google_golang_org.protobuf.proto.InvProto
public import Proof.go_etcd_io.raft.v3.InvPbCore
public import QuePaxa.Proof.raxos.Msg
public import QuePaxa.Proof.raxos.proto.client.PbClientBatchWire
public import QuePaxa.Proof.raxos.replica.src.PerTypeConsensusDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial.raxos.msg

open Iris Iris.BI Perennial.EtcdGrove
open Perennial.raxos.pure (Batch)

instance [GooseExts] [GoGlobalContext] : PbGoType raxos.proto.client.ClientBatch :=
  ⟨raxos.proto.client.ClientBatch.ty⟩
instance [GooseExts] [GoGlobalContext] : PbGoType raxos.proto.client.ClientBatch_SingleMessage :=
  ⟨raxos.proto.client.ClientBatch_SingleMessage.ty⟩

/-! ## The carriers -/

section carriers
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A single message's frozen visible fields and unknown fields** (its carrier; timeless). -/
def cbSingleFz (p : Loc) (s : CbSingleC) : IProp GF :=
  iprop(⌜p ≠ null⌝ ∗ p.[raxos.proto.client.ClientBatch_SingleMessage, go!"Message"] ↦□ s.str ∗
    ∃ us : GoSlice, p.[raxos.proto.client.ClientBatch_SingleMessage, go!"unknownFields"] ↦□ us ∗ us ↦*□ s.uf)

/-- **A batch's frozen visible fields and unknown fields, with its messages' carriers** (its carrier). -/
def cbFz (l : Loc) (c : CbC) : IProp GF :=
  iprop(l.[raxos.proto.client.ClientBatch, go!"Sender"] ↦□ c.sender ∗
    l.[raxos.proto.client.ClientBatch, go!"Id"] ↦□ c.id ∗
    (∃ (ms : GoSlice) (ps : List Loc), l.[raxos.proto.client.ClientBatch, go!"Messages"] ↦□ ms ∗
      ms ↦*□ ps ∗ [∗list] s;p ∈ c.msgs;ps, cbSingleFz p s) ∗
    ∃ us : GoSlice, l.[raxos.proto.client.ClientBatch, go!"unknownFields"] ↦□ us ∗ us ↦*□ c.uf)

instance cbSingleFz_persistent (p : Loc) (s : CbSingleC) : Persistent (cbSingleFz (GF := GF) p s) := by
  unfold cbSingleFz; infer_instance
instance cbSingleFz_timeless (p : Loc) (s : CbSingleC) : Timeless (cbSingleFz (GF := GF) p s) := by
  unfold cbSingleFz; infer_instance
instance cbFz_persistent (l : Loc) (c : CbC) : Persistent (cbFz (GF := GF) l c) := by
  unfold cbFz; infer_instance
instance cbFz_timeless (l : Loc) (c : CbC) : Timeless (cbFz (GF := GF) l c) := by
  unfold cbFz; infer_instance

open Iris.ProofMode in
theorem cbSingleFz_agree (p : Loc) (s1 s2 : CbSingleC) :
    cbSingleFz (GF := GF) p s1 ⊢ cbSingleFz p s2 -∗ ⌜s1 = s2⌝ := by
  unfold cbSingleFz
  iintro ⟨-, H1, %us, HU, HUs⟩ ⟨-, H2, %us', HU', HUs'⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H2
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ HU HU'
  subst e2
  ihave %e3 := ownSlice_agree _ _ _ _ _ $$ HUs HUs'
  ipureintro
  rcases s1 with ⟨_, _⟩; rcases s2 with ⟨_, _⟩
  simp_all

open Iris.ProofMode in
theorem cbSinglesFz_agree : ∀ (ps : List Loc) (ms1 ms2 : List CbSingleC),
    ([∗list] s;p ∈ ms1;ps, cbSingleFz (GF := GF) p s) ⊢
      ([∗list] s;p ∈ ms2;ps, cbSingleFz (GF := GF) p s) -∗ ⌜ms1 = ms2⌝
  | [], ms1, ms2 => by
    iintro H1 H2
    ihave %l1 := BigSepL2.bigSepL2_length $$ H1
    ihave %l2 := BigSepL2.bigSepL2_length $$ H2
    ipureintro
    simp at l1 l2
    rw [l1, l2]
  | p :: ps, ms1, ms2 => by
    iintro H1 H2
    ihave %l1 := BigSepL2.bigSepL2_length $$ H1
    ihave %l2 := BigSepL2.bigSepL2_length $$ H2
    rcases ms1 with _ | ⟨s1, ms1⟩
    · simp at l1
    rcases ms2 with _ | ⟨s2, ms2⟩
    · simp at l2
    icases BigSepL2.bigSepL2_cons.1 $$ H1 with ⟨Hs1, H1⟩
    icases BigSepL2.bigSepL2_cons.1 $$ H2 with ⟨Hs2, H2⟩
    ihave %e := cbSingleFz_agree p s1 s2 $$ Hs1 Hs2
    ihave %e' := cbSinglesFz_agree ps ms1 ms2 $$ H1 H2
    ipureintro; rw [e, e']

open Iris.ProofMode in
theorem cbFz_agree (l : Loc) (c1 c2 : CbC) : cbFz (GF := GF) l c1 ⊢ cbFz l c2 -∗ ⌜c1 = c2⌝ := by
  unfold cbFz
  iintro ⟨HS, HI, ⟨%ms, %ps, HM, HMs, Hss⟩, %us, HU, HUs⟩ ⟨HS', HI', ⟨%ms', %ps', HM', HMs', Hss'⟩, %us', HU', HUs'⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HS HS'
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ HI HI'
  ihave %e3 := typedPointsto_agree_wand _ _ _ _ _ $$ HM HM'
  subst e3
  ihave %e4 := ownSlice_agree _ _ _ _ _ $$ HMs HMs'
  subst e4
  ihave %e5 := cbSinglesFz_agree ps c1.msgs c2.msgs $$ Hss Hss'
  ihave %e6 := typedPointsto_agree_wand _ _ _ _ _ $$ HU HU'
  subst e6
  ihave %e7 := ownSlice_agree _ _ _ _ _ $$ HUs HUs'
  ipureintro
  rcases c1 with ⟨_, _, _, _⟩; rcases c2 with ⟨_, _, _, _⟩
  simp_all

end carriers

open Iris.ProofMode in
instance pbLevelCells_cbSingle [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF raxos.proto.client.ClientBatch_SingleMessage where
  cells p uf n := iprop(∃ s : CbSingleC, cbSingleFz p s ∗ ⌜s.uf = uf ∧ cbSingleSize s = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree p uf n m := by
    iintro ⟨%s1, H1, %h1⟩ ⟨%s2, H2, %h2⟩
    ihave %e := cbSingleFz_agree p s1 s2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2, e]

open Iris.ProofMode in
instance pbLevelCells_cb [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF raxos.proto.client.ClientBatch where
  cells l uf n := iprop(∃ c : CbC, cbFz l c ∗ ⌜c.uf = uf ∧ cbSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %e := cbFz_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2, e]

theorem pbCells_cbSingle [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (p : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) raxos.proto.client.ClientBatch_SingleMessage p uf n =
      iprop(∃ s : CbSingleC, cbSingleFz p s ∗ ⌜s.uf = uf ∧ cbSingleSize s = n⌝) := rfl

theorem pbCells_cb [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) raxos.proto.client.ClientBatch l uf n =
      iprop(∃ c : CbC, cbFz l c ∗ ⌜c.uf = uf ∧ cbSize c = n⌝) := rfl

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-! ## The frozen object -/

/-- **The runtime fields of a frozen `*ClientBatch`** (raft's `pbMsg`: `state` and `sizeCache`, which
protobuf writes while marshalling, in `pbN`'s invariant with the size cache's flag; the unknown fields
frozen beside it; see the file header). -/
def cbHidden (l : Loc) (uf : List w8) : IProp GF := pbMsg raxos.proto.client.ClientBatch l uf

/-- The runtime fields of a frozen `*ClientBatch_SingleMessage`. -/
def cbSingleHidden (l : Loc) (uf : List w8) : IProp GF :=
  pbMsg raxos.proto.client.ClientBatch_SingleMessage l uf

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

open Iris.ProofMode in
/-- A frozen message's carrier. -/
theorem cbSingleRoC_fz (p : Loc) (s : CbSingleC) : cbSingleRoC (GF := GF) p s ⊢ cbSingleFz p s := by
  unfold cbSingleRoC cbSingleFz cbSingleHidden pbMsg
  iintro ⟨%Hp, #HM, -, ⟨%us, #HU, #HUs⟩, -⟩
  iframe HM
  isplitr
  · ipureintro; exact Hp
  iexists us; iframe HU HUs

open Iris.ProofMode in
theorem cbSinglesRoC_fz : ∀ (ms : List CbSingleC) (ps : List Loc),
    ([∗list] s;p ∈ ms;ps, cbSingleRoC (GF := GF) p s) ⊢ [∗list] s;p ∈ ms;ps, cbSingleFz p s := by
  intro ms ps
  iintro H
  iapply (BigSepL2.bigSepL2_impl (Φ := fun _ s p => cbSingleRoC (GF := GF) p s)) $$ H
  imodintro
  iintro %k %s %p %_ %_ H
  iapply cbSingleRoC_fz $$ H

open Iris.ProofMode in
/-- A frozen batch's carrier. -/
theorem cbRoC_fz (l : Loc) (c : CbC) : cbRoC (GF := GF) l c ⊢ cbFz l c := by
  unfold cbRoC cbFz cbHidden pbMsg
  iintro ⟨%ms, %ps, -, #HS, #HM, #HMs, #Hss, #HI, ⟨-, ⟨%us, #HU, #HUs⟩, -⟩, -, -⟩
  iframe HS HI
  isplitl
  · iexists ms, ps
    iframe HM HMs
    iapply cbSinglesRoC_fz $$ Hss
  iexists us; iframe HU HUs

open Iris.ProofMode in
theorem cbSingleRoC_cells (p : Loc) (s : CbSingleC) :
    cbSingleRoC (GF := GF) p s ⊢ pbCells raxos.proto.client.ClientBatch_SingleMessage p s.uf (cbSingleSize s) := by
  rw [pbCells_cbSingle]
  iintro H
  iexists s
  isplitl
  · iapply cbSingleRoC_fz $$ H
  ipureintro; exact ⟨rfl, rfl⟩

open Iris.ProofMode in
theorem cbRoC_cells (l : Loc) (c : CbC) :
    cbRoC (GF := GF) l c ⊢ pbCells raxos.proto.client.ClientBatch l c.uf (cbSize c) := by
  rw [pbCells_cb]
  iintro H
  iexists c
  isplitl
  · iapply cbRoC_fz $$ H
  ipureintro; exact ⟨rfl, rfl⟩

/-! ## The size caches' witnesses -/

/-- **A frozen message's size cache fresh, for good** (its flag set to its size). -/
def cbSingleFresh (p : Loc) (s : CbSingleC) : IProp GF :=
  pbFresh raxos.proto.client.ClientBatch_SingleMessage p s.uf (cbSingleSize s)

/-- The messages' witnesses, at the pointers the frozen `Messages` slice holds. -/
def cbMsgsFresh (l : Loc) (c : CbC) : IProp GF :=
  iprop(∃ (ms : GoSlice) (ps : List Loc), l.[raxos.proto.client.ClientBatch, go!"Messages"] ↦□ ms ∗
    ms ↦*□ ps ∗ [∗list] s;p ∈ c.msgs;ps, cbSingleFresh p s)

/-- **A frozen batch's size caches fresh, for good**: its own flag set to its size, and each message's. -/
def cbFresh (l : Loc) (c : CbC) : IProp GF :=
  iprop(pbFresh raxos.proto.client.ClientBatch l c.uf (cbSize c) ∗ cbMsgsFresh l c)

/-- **`pbClientBatchC`'s `PbCodecOk` witness**: `cbFresh` with `sync/atomic`'s initialization (persistent,
true once the program runs): the cached `PbModelAppend` sizes the messages (`LoadInt32`), and `PbFreshOk`'s
append contract has no `isPkgInit` of its own (as `snapCodecFresh`). -/
def cbCodecFresh (l : Loc) (c : CbC) : IProp GF :=
  iprop(cbFresh l c ∗ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic)

instance cbSingleFresh_persistent (p : Loc) (s : CbSingleC) : Persistent (cbSingleFresh (GF := GF) p s) := by
  unfold cbSingleFresh; infer_instance
instance cbMsgsFresh_persistent (l : Loc) (c : CbC) : Persistent (cbMsgsFresh (GF := GF) l c) := by
  unfold cbMsgsFresh; infer_instance
instance cbFresh_persistent (l : Loc) (c : CbC) : Persistent (cbFresh (GF := GF) l c) := by
  unfold cbFresh; infer_instance
instance cbCodecFresh_persistent (l : Loc) (c : CbC) : Persistent (cbCodecFresh (GF := GF) l c) := by
  unfold cbCodecFresh; infer_instance

open Iris.ProofMode in
/-- The messages' witnesses at the pointers a frozen `Messages` field holds. -/
theorem cbMsgsFresh_at (l : Loc) (c : CbC) (ms : GoSlice) (ps : List Loc) :
    (l.[raxos.proto.client.ClientBatch, go!"Messages"] ↦□ ms : IProp GF) -∗ ms ↦*□ ps -∗ cbMsgsFresh l c -∗
      [∗list] s;p ∈ c.msgs;ps, cbSingleFresh p s := by
  unfold cbMsgsFresh
  iintro #HM #HMs ⟨%ms', %ps', #HM', #HMs', #Hf⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HM HM'
  subst e1
  ihave %e2 := ownSlice_agree _ _ _ _ _ $$ HMs HMs'
  subst e2
  iexact Hf

/-! ## The decoded object -/

/-- **A `*ClientBatch_SingleMessage` at `p` holding `s` while it is decoded or merged into** (owned, its
unknown fields' capacity too). -/
def cbSingleDecSt (p : Loc) (s : CbSingleC) : IProp GF :=
  iprop(∃ v : raxos.proto.client.ClientBatch_SingleMessage,
    p ↦ v ∗ ⌜v.Message' = s.str ∧ stateOk (clientMI 2) v.state'⌝ ∗ v.unknownFields' ↦* s.uf ∗
    ownSliceCap w8 v.unknownFields' (DFrac.own 1))

/-- **A `*ClientBatch` at `l` holding `c` while it is decoded or merged into**, its messages too. -/
def cbDecSt (l : Loc) (c : CbC) : IProp GF :=
  iprop(∃ (v : raxos.proto.client.ClientBatch) (ps : List Loc),
    l ↦ v ∗ ⌜v.Sender' = c.sender ∧ v.Id' = c.id ∧ stateOk (clientMI 0) v.state'⌝ ∗
    v.Messages' ↦* ps ∗ ownSliceCap Loc v.Messages' (DFrac.own 1) ∗
    ([∗list] s;p ∈ c.msgs;ps, cbSingleDecSt p s) ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

/-- **`src` merged into a message holding `s`** (`PbModelMergeFrom`): a non-empty string copied, the
unknown fields appended. -/
def cbSingleMergeC (s src : CbSingleC) : CbSingleC :=
  ⟨if src.str = [] then s.str else src.str, s.uf ++ src.uf⟩

/-- **`src` merged into a batch holding `c`** (`PbModelMergeFrom`): a non-zero sender and a non-empty id
copied, each message merged into a new one (so copied) and appended, the unknown fields appended. -/
def cbMergeC (c src : CbC) : CbC :=
  ⟨if src.sender = 0 then c.sender else src.sender, c.msgs ++ src.msgs,
    if src.id = [] then c.id else src.id, c.uf ++ src.uf⟩

theorem cbSingleMergeC_empty (src : CbSingleC) : cbSingleMergeC cbSingleEmpty src = src := by
  rcases src with ⟨str, u⟩
  by_cases h : str = [] <;> simp [cbSingleMergeC, cbSingleEmpty, h]

theorem cbMergeC_empty (src : CbC) : cbMergeC cbEmpty src = src := by
  rcases src with ⟨se, ms, id, u⟩
  by_cases h1 : se = 0 <;> by_cases h2 : id = [] <;> simp [cbMergeC, cbEmpty, h1, h2] <;>
    (try (intro h; exact absurd h h1))

/-! ## The decoded object, owned -/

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

open Iris.ProofMode in
theorem cbSingleDecSt_own (p : Loc) (s : CbSingleC) : cbSingleDecSt (GF := GF) p s ⊢ cbSingleOwnC p s := by
  unfold cbSingleDecSt cbSingleOwnC
  iintro ⟨%v, Hp, %Hv, Hu, -⟩
  iexists v
  iframe Hp Hu
  ipureintro; exact Hv

open Iris.ProofMode in
/-- **A decoded or merged-into batch, its levels' unknown fields valid, is the owned object.** -/
theorem cbDecSt_own (l : Loc) (c : CbC) (hu : c.ufOk) : cbDecSt (GF := GF) l c ⊢ cbOwnC l c := by
  unfold cbDecSt cbOwnC
  iintro ⟨%v, %ps, Hl, %Hv, Hms, -, Hss, Hu, -⟩
  iexists v, ps
  iframe Hl Hms Hu
  isplitr
  · ipureintro; exact Hv
  isplitl
  · iapply (BigSepL2.bigSepL2_impl (Φ := fun _ s p => cbSingleDecSt (GF := GF) p s)) $$ Hss
    imodintro
    iintro %k %s %p %_ %_ H
    iapply cbSingleDecSt_own $$ H
  ipureintro; exact hu

open Iris.ProofMode in
/-- The caller's witness split: the batch's own flag, and its messages' witnesses at the frozen slice. -/
theorem cbFresh_split (l : Loc) (c : CbC) (ms : GoSlice) (ps : List Loc) (fr : Bool) :
    (l.[raxos.proto.client.ClientBatch, go!"Messages"] ↦□ ms : IProp GF) -∗ ms ↦*□ ps -∗
      (if fr then cbFresh l c else True) -∗
      (if fr then pbFresh raxos.proto.client.ClientBatch l c.uf (cbSize c) else True) ∗
      (if fr then [∗list] s;p ∈ c.msgs;ps, cbSingleFresh p s else True) := by
  iintro #HM #HMs Hfr
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iframe
  · simp only [↓reduceIte]
    iunfold cbFresh at Hfr
    icases Hfr with ⟨#H1, #H2⟩
    iframe H1
    iapply (cbMsgsFresh_at l c ms ps) $$ HM HMs H2

open Iris.ProofMode in
/-- One message's witness, from the messages' (if the caller holds them). -/
theorem cbFresh_lookup (ps : List Loc) (ms : List CbSingleC) (j : Nat) (p : Loc) (s : CbSingleC)
    (hp : ps[j]? = some p) (hs : ms[j]? = some s) (fr : Bool) :
    (if fr then [∗list] s;p ∈ ms;ps, cbSingleFresh (GF := GF) p s else True) ⊢
      if fr then cbSingleFresh p s else True := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro _; itrivial
  · simp only [↓reduceIte]
    iintro #H
    iapply (BigSepL2.bigSepL2_lookup (Φ := fun _ s p => cbSingleFresh (GF := GF) p s) hs hp) $$ H

open Iris.ProofMode in
/-- The witnesses of the first `j` messages, and the next one's: the first `j + 1`. -/
theorem cbFresh_snoc (P : Prop) (ps : List Loc) (ms : List CbSingleC) (j : Nat) (p : Loc) (s : CbSingleC)
    (hp : ps[j]? = some p) (hs : ms[j]? = some s) (hP : P → cbSingleSize s < 2 ^ 63) :
    (⌜P⌝ -∗ [∗list] s;p ∈ ms.take j;ps.take j, cbSingleFresh (GF := GF) p s) -∗
      (⌜cbSingleSize s < 2 ^ 63⌝ -∗ cbSingleFresh p s) -∗
      ⌜P⌝ -∗ [∗list] s;p ∈ ms.take (j + 1);ps.take (j + 1), cbSingleFresh (GF := GF) p s := by
  iintro Hw Hk %h
  rw [List.take_add_one, List.take_add_one, hp, hs]
  simp only [Option.toList_some]
  iapply (BigSepL2.bigSepL2_snoc (Φ := fun _ s p => cbSingleFresh (GF := GF) p s)).2
  isplitl [Hw]
  · iapply Hw; ipureintro; exact h
  · iapply Hk; ipureintro; exact hP h

open Iris.ProofMode in
/-- A message's witness after its size call: its own (uncached), or the caller's (cached, under the witness). -/
theorem cbSingleFresh_either (p : Loc) (s : CbSingleC) (CB fr : Bool) (hcf : CB = true → fr = true) :
    (⌜CB = false ∧ cbSingleSize s < 2 ^ 63⌝ -∗ cbSingleFresh (GF := GF) p s) -∗
      (if fr then cbSingleFresh p s else True) -∗ ⌜cbSingleSize s < 2 ^ 63⌝ -∗ cbSingleFresh p s := by
  iintro Hw Hf %h
  cases CB
  · iapply Hw; ipureintro; exact ⟨rfl, h⟩
  · rw [hcf rfl]
    simp only [↓reduceIte]
    iexact Hf

open Iris.ProofMode in
/-- An empty batch being decoded into, from its zero struct. -/
theorem cbDecSt_empty (l : Loc) (v : raxos.proto.client.ClientBatch) (h1 : v.Sender' = 0) (h2 : v.Id' = [])
    (h3 : v.Messages' = slice.nil) (h4 : v.unknownFields' = slice.nil)
    (h5 : stateOk (clientMI 0) v.state') :
    (l ↦ v : IProp GF) ⊢ cbDecSt l cbEmpty := by
  iintro Hl
  unfold cbDecSt cbEmpty
  iexists v, []
  iframe Hl
  rw [h3, h4]
  isplitr
  · ipureintro; exact ⟨h1, h2, h5⟩
  isplitr
  · iapply ownSlice_nil
  isplitr
  · iapply ownSliceCap_nil
  isplitr
  · simp only [cbEmpty]; iapply BigSepL2.bigSepL2_nil.2; iempintro
  isplitr
  · iapply ownSlice_nil
  · iapply ownSliceCap_nil


open Iris.ProofMode in
/-- A new empty message being decoded into, from its zero struct. -/
theorem cbSingleDecSt_empty (p : Loc) (v : raxos.proto.client.ClientBatch_SingleMessage)
    (h1 : v.Message' = []) (h2 : v.unknownFields' = slice.nil) (h3 : stateOk (clientMI 2) v.state') :
    (p ↦ v : IProp GF) ⊢ cbSingleDecSt p cbSingleEmpty := by
  iintro Hp
  unfold cbSingleDecSt cbSingleEmpty
  iexists v
  iframe Hp
  rw [h2]
  isplitr
  · ipureintro; exact ⟨h1, h3⟩
  isplitr
  · iapply ownSlice_nil
  · iapply ownSliceCap_nil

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
  imod pbMsg_alloc raxos.proto.client.ClientBatch_SingleMessage p x.state' x.sizeCache' slice.nil [] E
    (ufWire_nil _) $$ [state sizeCache unknownFields Hnil] with #Hi
  · iframe
    iexact Hnil
  ipersist Message
  imodintro
  unfold cbSingleRoC cbSingleHidden
  iframe Message Hi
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
  imod pbMsg_alloc raxos.proto.client.ClientBatch l v.state' v.sizeCache' slice.nil [] E
    (ufWire_nil _) $$ [state sizeCache unknownFields Hnil] with #Hi
  · iframe
    iexact Hnil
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
