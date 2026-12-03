/-
**`walpb.Record` as a registered protobuf message type at its wire content** (the per-type pattern
of raft's `PbEntryType.lean`, for the WAL: W6 of `notes/wal-fsext-plan.md`, §2.3 "Record bytes").

- The wire content is `WalEnc.RecC` (`Proof/go_etcd_io/etcd/server/v3/storage/WalPbWire.lean`):
  `Type`, `Crc` nil or set (zero included), `Data` nil or not, the unknown fields. Its model is the
  decoder's view `WalEnc.WalRec` (`RecC.model`).
- `recHidden l uf`: the hidden fields (`state`, `sizeCache`, `unknownFields`) in an invariant, as
  raft's `pbMsg`, with the unknown fields as protobuf-go's decoder leaves them at `record.proto`'s
  schema (`ufWire recSchema uf`). (raft's `pbMsg` is not reachable from the part: it lives over the
  main raft root package, whose names the part's raft root declares too.)
- `recPtsCC l dq c`: a `*walpb.Record` at `l` holding exactly `c`, its fields at `dq` (cells and
  bytes persistent); `recRoC l c` its frozen form (`dq = □`), what `Size`/`Marshal` read; the
  decoded object (`decC`) is the owned form.
- **The encoder and the decoder are transparent Lean functions** (`WalEnc.recEnc`, the wire format,
  and `recDecode`, `WalEnc.recDecodeRaw`: what `proto.Unmarshal` makes of the bytes; opaque until
  2026-11-23).
- **The decoded object is owned whole** (`recOwnC l c`, the instance's `decC`; 2026-11-13, W3a):
  every field, the hidden ones (`state`, `sizeCache`, `unknownFields`) included, at `1`, and `Data`'s
  bytes owned. Unlike raft's types, whose decoded objects put the hidden fields in an invariant
  (`pbMsg`): the WAL's decoder reuses one `*walpb.Record` (`rec.Reset()`, then `proto.Unmarshal`
  into it, decoder.go:82/:125), and `Reset` writes the whole struct (`*x = Record{}`), which an
  invariant holding the hidden fields (at fixed unknown fields) would not survive. Faithful: the
  decoded message is fresh (`Data` copied out of the input), and protobuf-go keeps no reference to
  it after `Unmarshal` returns. A frozen record (`recRoC`, what `Marshal` reads) keeps the invariant.

**Trusted, pending the user's review**: the registration `pbRecordC_reg`, of the exact shape
`pbModelOf GF walpb.Record.ty = some …`. (Until 2026-11-23, protobuf stage S2, also `recEncC_ok`,
that protobuf-go decodes `recEnc c` back to `c`'s model when `c`'s unknown fields are valid at the
schema; now a theorem, `recDecode` being `WalPbWire.lean`'s `recDecodeRaw`, so that the trusted
`proto.UnmarshalWalRecord` claims agreement with that Lean decoder, checked against protobuf-go by
`Proof/google_golang_org/protobuf/proto/RecordWireVectors.lean`.) `recEnc`'s evidence:
`examples/stdlib/walpb` (`TestRecordEncoder`: 200,000 random contents, `proto.Marshal`,
`MarshalOptions{UseCachedSize: true}.MarshalAppend` and `proto.Size` against `recEnc`/`recSize`;
`TestRecordSchema`: the descriptor against `recSchema`; protobuf-go v1.36.12, go1.27.3), and the
vectors module.
`recSchema` is `pbSchemaOf walpb.Record.ty` (`PbSchema.lean`), which `etc/pbschema-check.py` reads
against the Go descriptor, as raftpb's (and `examples/stdlib/walpb`'s `TestRecordSchema`).
-/
module

public import Proof.google_golang_org.protobuf.proto.InvProto
public import Proof.google_golang_org.protobuf.proto.PbCache
public import Perennial.Ghost.DGhostVar
public import GeneratedProof.go_etcd_io.etcd.server.v3.storage.wal.walpb
public import Proof.go_etcd_io.etcd.server.v3.storage.WalPbWire

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage.wal WalEnc

/-- **Decoding a `walpb.Record`'s bytes** (`proto.Unmarshal`): the decoder's view, or `none`.
`recDecodeRaw` (`WalPbWire.lean`, protobuf stage S2: until 2026-11-23 opaque), checked against
protobuf-go by `RecordWireVectors.lean`. -/
def recDecode (bs : List w8) : Option WalRec := recDecodeRaw bs

/-- **`walpb.Record`'s encoding round-trips** (until 2026-11-23 the axiom at the trust boundary; now
a theorem, from `Wire.decode_encode`; see the file header). -/
theorem recEncC_ok (c : RecC) : ufWire recSchema c.uf → recSize c < 2 ^ 63 →
    recDecode (recEnc c) = some c.model := by
  intro hu hs
  refine recDecodeRaw_enc c hu ?_
  intro d hd
  rcases c with ⟨t, k, d', u⟩
  simp only at hd
  subst hd
  simp only [recSize] at hs
  omega

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- A proto2 optional scalar's cell, frozen: `nil`, or set (possibly to zero). -/
def recCell {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] (p : Loc) : Option V → IProp GF
  | none => iprop(⌜p = null⌝)
  | some v => iprop(p ↦□ v)

/-- A `bytes` field, frozen: `nil`, or a non-nil slice holding the bytes. -/
def recBytes (ds : GoSlice) : Option (List w8) → IProp GF
  | none => iprop(⌜ds = slice.nil⌝)
  | some bs => iprop(⌜ds ≠ slice.nil⌝ ∗ ds ↦*□ bs)

instance recCell_persistent {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] (p : Loc)
    (o : Option V) : Persistent (recCell (GF := GF) p o) := by
  cases o <;> unfold recCell <;> infer_instance

instance recBytes_persistent (ds : GoSlice) (o : Option (List w8)) :
    Persistent (recBytes (GF := GF) ds o) := by
  cases o <;> unfold recBytes <;> infer_instance

/-- **The visible fields of a frozen `*walpb.Record` holding `c`'s** (`Type`, `Crc`, `Data`; not the hidden
fields): what a recomputing `PbModelSize` reads, so what fixes the size its store records
(`recCacheSt`). -/
def recFieldsRO (l : Loc) (c : RecC) : IProp GF :=
  iprop(∃ (pt pc : Loc) (ds : GoSlice),
    l.[walpb.Record, go!"Type"] ↦□ pt ∗ recCell pt c.typ ∗
    l.[walpb.Record, go!"Crc"] ↦□ pc ∗ recCell pc c.crc ∗
    l.[walpb.Record, go!"Data"] ↦□ ds ∗ recBytes ds c.data)

instance recFieldsRO_persistent (l : Loc) (c : RecC) : Persistent (recFieldsRO (GF := GF) l c) := by
  unfold recFieldsRO; infer_instance

instance recCell_timeless {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] (p : Loc)
    (o : Option V) : Timeless (recCell (GF := GF) p o) := by
  cases o <;> unfold recCell <;> infer_instance

instance recBytes_timeless (ds : GoSlice) (o : Option (List w8)) :
    Timeless (recBytes (GF := GF) ds o) := by
  cases o <;> unfold recBytes <;> infer_instance

instance recFieldsRO_timeless (l : Loc) (c : RecC) : Timeless (recFieldsRO (GF := GF) l c) := by
  unfold recFieldsRO; infer_instance

/-- **The size cache's ghost state** (`notes/decisions.md`, "protobuf-go's size cache: `pbCacheFresh`
defined"): a monotone flag `γ`, unset (`none`, owned by the invariant) until a recomputing `PbModelSize`
of the frozen record sets it to the size `n` it stored (`some n`, persistent); from then on the cache
holds `cacheStore n` and the record's visible fields are frozen at a content of size `n` (below
`2^63`) with the record's unknown fields `uf`, which every later store agrees with (`recFieldsRO_agree`). -/
def recCacheSt (l : Loc) (uf : List w8) (γ : GName) (sc : w32) : Option Nat → IProp GF
  | none => iprop(dghostVar γ (DFrac.own 1) (none : Option Nat))
  | some n => iprop(dghostVar γ DFrac.discard (some n) ∗ ⌜sc = cacheStore n⌝ ∗
      ∃ c, recFieldsRO l c ∗ ⌜c.uf = uf ∧ recSize c = n ∧ n < 2 ^ 63⌝)

instance recCacheSt_timeless (l : Loc) (uf : List w8) (γ : GName) (sc : w32) (o : Option Nat) :
    Timeless (recCacheSt (GF := GF) l uf γ sc o) := by
  cases o
  · simp only [recCacheSt]; infer_instance
  · simp only [recCacheSt]; infer_instance

/-- **The invariant of a `*walpb.Record`'s runtime-written hidden fields** (`state`, `sizeCache`), with
the size cache's flag `γ`. -/
def recCacheInv (l : Loc) (uf : List w8) (γ : GName) : IProp GF :=
  iprop(inv (nroot.@"protobuf") iprop(∃ (st : google_golang_org.protobuf.internal.impl.MessageState)
      (sc : w32) (o : Option Nat),
    l.[walpb.Record, go!"state"] ↦ st ∗ l.[walpb.Record, go!"sizeCache"] ↦ sc ∗ recCacheSt l uf γ sc o))

instance recCacheInv_persistent (l : Loc) (uf : List w8) (γ : GName) :
    Persistent (recCacheInv (GF := GF) l uf γ) := by
  unfold recCacheInv; infer_instance

/-- **The hidden fields of a `*walpb.Record`** (see the file header): `state` and `sizeCache` in an
invariant with the size cache's flag (`recCacheInv`: protobuf-go, and the protobuf model's `PbModelSize`,
store the size cache atomically into a frozen message), the unknown fields frozen with the other
fields (read, never written, by `Marshal`; #37 stage S3, 2026-11-23: until then in the invariant too,
which a non-atomic load of the slice could not open). (Until 2026-12-03 the invariant said nothing of the
cache: the cache mode `Any` of `PbCache.lean`.) -/
def recHidden (l : Loc) (uf : List w8) : IProp GF :=
  iprop((∃ γ, recCacheInv l uf γ) ∗
    (∃ us : GoSlice, l.[walpb.Record, go!"unknownFields"] ↦□ us ∗ us ↦*□ uf) ∗ ⌜ufWire recSchema uf⌝)

instance recHidden_persistent (l : Loc) (uf : List w8) : Persistent (recHidden (GF := GF) l uf) := by
  unfold recHidden recCacheInv; infer_instance

/-- **The record's size cache is fresh, for good** (`walpb.Record`'s `PbCodecOk` witness, persistent):
its flag is set to `c`'s size, so the cache holds `cacheStore (recSize c)` now and in every later state.
Left by a recomputing `PbModelSize` of the frozen record (`Record__PbModelSize.lean`). -/
def recFresh (l : Loc) (c : RecC) : IProp GF :=
  iprop(∃ γ, recCacheInv l c.uf γ ∗ dghostVar γ DFrac.discard (some (recSize c)))

instance recFresh_persistent (l : Loc) (c : RecC) : Persistent (recFresh (GF := GF) l c) := by
  unfold recFresh recCacheInv; infer_instance

/-- **Allocating the hidden fields' invariant**, the flag unset (at freezing). -/
theorem recCacheInv_alloc (l : Loc) (uf : List w8) (st : google_golang_org.protobuf.internal.impl.MessageState)
    (sc : w32) (E : CoPset) :
    ⊢ (l.[walpb.Record, go!"state"] ↦ st : IProp GF) -∗ l.[walpb.Record, go!"sizeCache"] ↦ sc -∗
      |={E}=> ∃ γ, recCacheInv l uf γ := by
  iintro Hst Hsc
  imod dghostVar_alloc (GF := GF) (none : Option Nat) with ⟨%γ, Hγ⟩
  imod inv_alloc (nroot.@"protobuf") E (iprop(∃ (st : google_golang_org.protobuf.internal.impl.MessageState)
      (sc : w32) (o : Option Nat),
    l.[walpb.Record, go!"state"] ↦ st ∗ l.[walpb.Record, go!"sizeCache"] ↦ sc ∗
      recCacheSt l uf γ sc o)) $$ [Hst Hsc Hγ] with #Hinv
  · inext
    iexists st, sc, none
    iframe
    simp only [recCacheSt]
    iexact Hγ
  imodintro
  iexists γ
  unfold recCacheInv
  iexact Hinv

/-- **A `*walpb.Record` at `l` holding exactly `c`**, its fields at `dq`. -/
def recPtsCC (l : Loc) (dq : DFrac) (c : RecC) : IProp GF :=
  iprop(∃ (pt pc : Loc) (ds : GoSlice),
    ⌜l ≠ null⌝ ∗
    l.[walpb.Record, go!"Type"] ↦{dq} pt ∗ recCell pt c.typ ∗
    l.[walpb.Record, go!"Crc"] ↦{dq} pc ∗ recCell pc c.crc ∗
    l.[walpb.Record, go!"Data"] ↦{dq} ds ∗ recBytes ds c.data ∗
    recHidden l c.uf)

/-- A `bytes` field, owned: `nil`, or a non-nil slice holding the bytes. -/
def recBytesOwn (ds : GoSlice) : Option (List w8) → IProp GF
  | none => iprop(⌜ds = slice.nil⌝)
  | some bs => iprop(⌜ds ≠ slice.nil⌝ ∗ ds ↦* bs)

/-- **A decoded `*walpb.Record` at `l` holding exactly `c`, owned whole** (see the file header). -/
def recOwnC (l : Loc) (c : RecC) : IProp GF :=
  iprop(∃ v : walpb.Record,
    l ↦ v ∗ recCell v.Type' c.typ ∗ recCell v.Crc' c.crc ∗ recBytesOwn v.Data' c.data ∗
    v.unknownFields' ↦* c.uf ∗ ⌜ufWire recSchema c.uf⌝)

/-- **A frozen `*walpb.Record` holding exactly `c`**. -/
abbrev recRoC (l : Loc) (c : RecC) : IProp GF := recPtsCC l DFrac.discard c

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
instance recRoC_persistent (l : Loc) (c : RecC) : Persistent (recRoC (GF := GF) l c) := by
  unfold recRoC recPtsCC; infer_instance

/-- The frozen record's unknown fields are valid at the schema. -/
theorem recRoC_uf (l : Loc) (c : RecC) : recRoC (GF := GF) l c ⊢ ⌜ufWire recSchema c.uf⌝ := by
  unfold recRoC recPtsCC recHidden
  iintro ⟨%pt, %pc, %ds, -, -, -, -, -, -, -, -, -, %Hu⟩
  ipureintro; exact Hu

/-- A frozen record's visible fields. -/
theorem recRoC_fields (l : Loc) (c : RecC) : recRoC (GF := GF) l c ⊢ recFieldsRO l c := by
  unfold recRoC recPtsCC recFieldsRO
  iintro ⟨%pt, %pc, %ds, -, #HT, #HTc, #HC, #HCc, #HD, #HDc, -⟩
  iexists pt, pc, ds
  iframe #

theorem recCell_agree {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] (p : Loc)
    (o1 o2 : Option V) : recCell (GF := GF) p o1 ⊢ recCell p o2 -∗ ⌜o1 = o2⌝ := by
  cases o1 <;> cases o2 <;> unfold recCell
  · iintro _ _; ipureintro; rfl
  · iintro %h H
    ihave %hn := typedPointsto_not_null _ _ _ $$ H
    exact absurd h hn
  · iintro H %h
    ihave %hn := typedPointsto_not_null _ _ _ $$ H
    exact absurd h hn
  · iintro H1 H2
    ihave %h := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H2
    ipureintro; rw [h]

theorem recBytes_agree (ds : GoSlice) (o1 o2 : Option (List w8)) :
    recBytes (GF := GF) ds o1 ⊢ recBytes ds o2 -∗ ⌜o1 = o2⌝ := by
  cases o1 <;> cases o2 <;> unfold recBytes
  · iintro _ _; ipureintro; rfl
  · iintro %h ⟨%h', -⟩
    exact absurd h h'
  · iintro ⟨%h', -⟩ %h
    exact absurd h h'
  · iintro ⟨-, H1⟩ ⟨-, H2⟩
    ihave %h := ownSlice_agree _ _ _ _ _ $$ H1 H2
    ipureintro; rw [h]

/-- **Two frozen views of a record's visible fields agree** (the frozen fields fix the size a
recomputation stores: `recCacheSt`). -/
theorem recFieldsRO_agree (l : Loc) (c1 c2 : RecC) :
    recFieldsRO (GF := GF) l c1 ⊢ recFieldsRO l c2 -∗
      ⌜c1.typ = c2.typ ∧ c1.crc = c2.crc ∧ c1.data = c2.data⌝ := by
  unfold recFieldsRO
  iintro ⟨%pt, %pc, %ds, HT, HTc, HC, HCc, HD, HDc⟩ ⟨%pt', %pc', %ds', HT', HTc', HC', HCc', HD', HDc'⟩
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HT HT'
  ihave %h2 := typedPointsto_agree_wand _ _ _ _ _ $$ HC HC'
  ihave %h3 := typedPointsto_agree_wand _ _ _ _ _ $$ HD HD'
  subst h1 h2 h3
  ihave %e1 := recCell_agree _ _ _ $$ HTc HTc'
  ihave %e2 := recCell_agree _ _ _ $$ HCc HCc'
  ihave %e3 := recBytes_agree _ _ _ $$ HDc HDc'
  ipureintro; exact ⟨e1, e2, e3⟩

theorem recSize_congr (c1 c2 : RecC) (h : c1.typ = c2.typ ∧ c1.crc = c2.crc ∧ c1.data = c2.data)
    (hu : c1.uf = c2.uf) : recSize c1 = recSize c2 := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold recSize
  rw [h1, h2, h3, hu]

/-- **The invariant a size call uses**: the caller's witness's when it holds one (`fr`), with the flag
set to the size, else the frozen record's own. -/
theorem recFresh_opt (l : Loc) (c : RecC) (fr : Bool) :
    recRoC (GF := GF) l c ⊢ (if fr then recFresh l c else iprop(True)) -∗
      ∃ γ, recCacheInv l c.uf γ ∗
        (if fr then dghostVar γ DFrac.discard (some (recSize c)) else iprop(True)) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold recRoC recPtsCC recHidden
    iintro ⟨%pt, %pc, %ds, -, -, -, -, -, -, -, ⟨%γ, #Hinv⟩, -, -⟩ -
    iexists γ
    iframe Hinv
  · simp only [↓reduceIte]
    unfold recFresh
    iintro - ⟨%γ, #Hinv, #Hg⟩
    iexists γ
    iframe Hinv Hg

/-- **What the flag says of the cache**, to a caller holding the witness: it holds `cacheStore` of the
size, below `2^63`. -/
theorem recCacheSt_opt (l : Loc) (uf : List w8) (γ : GName) (sc : w32) (o : Option Nat) (n : Nat)
    (fr : Bool) :
    recCacheSt (GF := GF) l uf γ sc o ⊢
      (if fr then dghostVar γ DFrac.discard (some n) else iprop(True)) -∗
      recCacheSt l uf γ sc o ∗ ⌜fr = true → sc = cacheStore n ∧ n < 2 ^ 63⌝ := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro Ho -
    iframe Ho
    ipureintro; intro h; cases h
  · simp only [↓reduceIte]
    cases o
    · simp only [recCacheSt]
      iintro Ho #Hg
      ihave %h := dghostVar_agree _ _ _ _ _ $$ Ho Hg
      cases h
    · simp only [recCacheSt]
      iintro ⟨#Ho, %Hsc, #Hc⟩ #Hg
      ihave %h := dghostVar_agree _ _ _ _ _ $$ Ho Hg
      cases h
      icases Hc with ⟨%c', #Hf, %Hc'⟩
      iframe Ho
      isplitr
      · isplitr
        · ipureintro; exact Hsc
        iexists c'
        iframe Hf
        ipureintro; exact Hc'
      ipureintro
      intro _
      exact ⟨Hsc, Hc'.2.2⟩

/-- **A store by a recomputing size call keeps the flag's claim** (every store into a frozen record's
cache, `Record__PbModelSize.lean`): a record holding `c`, whose visible fields are frozen, stores `v`,
which is `cacheStore (recSize c)` when the size fits an `int`. If the flag was set, the frozen fields
agree with those it recorded, so it was set to this size; if not, it is set now (when the size fits). Either
way the flag is then the size (`refreshed`). -/
theorem recCacheSt_store (l : Loc) (uf : List w8) (γ : GName) (sc : w32) (o : Option Nat) (c : RecC)
    (hu : c.uf = uf) (v : w32) (hv : recSize c < 2 ^ 63 → v = cacheStore (recSize c)) :
    recCacheSt (GF := GF) l uf γ sc o ⊢ recFieldsRO l c -∗
      |==> ∃ o', recCacheSt l uf γ v o' ∗
        (⌜recSize c < 2 ^ 63⌝ -∗ dghostVar γ DFrac.discard (some (recSize c))) := by
  cases o
  · simp only [recCacheSt]
    iintro Ho #Hf
    by_cases hs : recSize c < 2 ^ 63
    · imod dghostVar_update (some (recSize c)) γ none $$ Ho with Ho
      imod dghostVar_persist γ 1 _ $$ Ho with #Ho
      imodintro
      iexists some (recSize c)
      isplitl
      · dsimp only
        iframe Ho
        isplitr
        · ipureintro; exact hv hs
        iexists c
        iframe Hf
        ipureintro; exact ⟨hu, rfl, hs⟩
      · iintro _; iexact Ho
    · imodintro
      iexists none
      dsimp only
      iframe Ho
      iintro %h
      exact absurd h hs
  · rename_i n
    simp only [recCacheSt]
    iintro ⟨#Ho, -, ⟨%c', #Hc', %Hc'⟩⟩ #Hf
    ihave %Ha := recFieldsRO_agree _ _ _ $$ Hc' Hf
    obtain ⟨hu', hn, hs⟩ := Hc'
    have he : recSize c = n := by
      rw [← hn]; exact (recSize_congr c' c Ha (by rw [hu', hu])).symm
    imodintro
    iexists some n
    isplitl
    · dsimp only
      iframe Ho
      isplitr
      · ipureintro; rw [← he]; exact hv (by omega)
      iexists c'
      iframe Hc'
      ipureintro; exact ⟨hu', hn, hs⟩
    · iintro _; rw [he]; iexact Ho

/-- Names a size computed by a generated `PbModelSize` (the proofs' `obtain`, before the store). -/
theorem w64_name_lt {a : Int} {N : w64} (_ : a < sint.Z N) : ∃ M : w64, M = N := ⟨N, rfl⟩

theorem w64_name_nlt {a : Int} {N : w64} (_ : ¬ a < sint.Z N) : ∃ M : w64, M = N := ⟨N, rfl⟩

/-- **The value a generated `PbModelSize` stores is `cacheStore` of the size** it computed (`M`, its
`int` sum: 0 past `MaxInt32 - 1`, else `int32(M + 1)`), when that sum is the size. -/
theorem cacheStore_of_sum (M : w64) (n : Nat) (v : w32)
    (hv : v = W32 0 ∧ sint.Z (W64 2147483646) < sint.Z M ∨
      v = W32 (sint.Z (M + W64 1)) ∧ ¬ sint.Z (W64 2147483646) < sint.Z M)
    (hM : sint.Z M = n) : v = cacheStore n := by
  unfold cacheStore
  have e : sint.Z (W64 2147483646) = 2147483646 := by rfl
  rcases hv with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · rw [hM, e] at h
    have hgt : n > 2147483646 := by omega
    simp only [hgt, ↓reduceIte]
  · rw [e] at h
    have hgt : ¬ n > 2147483646 := by omega
    simp only [hgt, ↓reduceIte]
    have h1 : sint.Z (M + W64 1) = sint.Z M + 1 := by word
    rw [h1, hM]
    push_cast
    rfl

/-- **The store of a record** (`Store.lean`): each scalar `nil` if zero, `Data` `nil` if empty. -/
def recTree (r : WalRec) : VTree :=
  .strct walpb.Record.ty
    [(go!"Type", go.GoType.PointerType go.int64), (go!"Crc", go.GoType.PointerType go.uint32),
     (go!"Data", go.GoType.SliceType go.byte)]
    [cellTree go.int64 r.typ, cellTree go.uint32 r.crc, bytesTree go.byte r.data]

/-- **`walpb.Record` at its wire content: the data** (no axiom). -/
def pbRecordM : PbModelC GF where
  ty := walpb.Record.ty
  M := WalRec
  ro l r := iprop(∃ c, recRoC l c ∗ ⌜c.model = r⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire r bs := recDecode bs = some r
  eqv r r' := r = r'
  blank l := iprop(l ↦ (zero_val walpb.Record))
  dec l r := iprop(∃ c, recOwnC l c ∗ ⌜c.model = r⌝)
  C := RecC
  roC := recRoC
  roC_persistent _ _ := inferInstance
  modelOf := RecC.model
  levels c := [(recSchema, c.uf)]
  size := recSize
  tree := recTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := recRoC_uf l c $$ H
    ipureintro
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Hu
  decC l c := recOwnC l c
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`walpb.Record` at its wire content** (the registered instance): the data and the encoder
`recEnc`, whose `enc_ok` is `recEncC_ok` with `recEnc_length`. -/
def pbRecordC : PbTypeC GF where
  data := pbRecordM
  encd := { enc := recEnc
            enc_ok := fun c _ hu hs =>
              ⟨recEncC_ok c (hu _ (List.mem_singleton.2 rfl)) hs, recEnc_length c⟩ }

@[simp] theorem pbEncC_pbRecordC (c : RecC) : pbEncC (pbRecordC (GF := GF)) c = recEnc c := rfl
@[simp] theorem pbRecordC_ty : (pbRecordC (GF := GF)).data.ty = walpb.Record.ty := rfl
@[simp] theorem pbRecordC_roC : (pbRecordC (GF := GF)).data.roC = recRoC := rfl
@[simp] theorem pbRecordC_C : (pbRecordC (GF := GF)).data.C = RecC := rfl
@[simp] theorem pbRecordC_modelOf : (pbRecordC (GF := GF)).data.modelOf = RecC.model := rfl
@[simp] theorem pbRecordC_size : (pbRecordC (GF := GF)).data.size = recSize := rfl
@[simp] theorem pbRecordC_marshals (r : WalRec) : (pbRecordC (GF := GF)).data.marshals r = True :=
  rfl
@[simp] theorem pbRecordC_decC (l : Loc) (c : RecC) :
    (pbRecordC (GF := GF)).data.decC l c = recOwnC l c := rfl
@[simp] theorem pbRecordC_blank (l : Loc) :
    (pbRecordC (GF := GF)).data.blank l = iprop(l ↦ (zero_val walpb.Record)) := rfl
theorem pbRecordC_ufValid (c : RecC) :
    (pbRecordC (GF := GF)).data.ufValid c ↔ ufWire recSchema c.uf := by
  simp [PbModelC.ufValid, pbRecordC, pbRecordM]
theorem pbRecordC_wire (r : WalRec) (bs : List w8) :
    (pbRecordC (GF := GF)).data.wire r bs ↔ recDecode bs = some r := Iff.rfl

end defs

/-- **The registration** of `pbRecordC` (exact shape; pending the user's review). -/
axiom pbRecordC_reg [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics] :
    pbModelOf GF walpb.Record.ty = some (pbRecordC (GF := GF))

/-! ## `Sat` (the model-param gate's rule 7) -/

section sat
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]

/-- A stored cell, frozen, at some presence. -/
theorem recCell_freeze {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] (p : Loc) (x : V) :
    (⌜p = null ∧ x = zero_val V⌝ ∨ p ↦ x : IProp GF) ⊢
      |==> ∃ o : Option V, recCell p o ∗ ⌜o.getD (zero_val V) = x⌝ := by
  iintro (%H | H)
  · imodintro; iexists none
    unfold recCell
    isplitl
    · ipureintro; exact H.1
    · ipureintro; exact H.2.symm
  · imod (typedPointsto_dfractional (GF := GF) p x).dfractional_persist _ $$ H with #H
    imodintro; iexists (some x)
    unfold recCell
    isplitl
    · iexact H
    · ipureintro; rfl

/-- An owned `bytes` field at some nil-ness. -/
theorem recBytesOwn_of (ds : GoSlice) (xs : List w8) (h : xs = [] → ds = slice.nil) :
    (ds ↦* xs : IProp GF) ⊢ ∃ o : Option (List w8), recBytesOwn ds o ∗ ⌜o.getD [] = xs⌝ := by
  iintro H
  by_cases hx : xs = []
  · subst hx
    iexists none
    unfold recBytesOwn
    isplitl
    · ipureintro; exact h rfl
    · ipureintro; rfl
  · ihave %Hlen := ownSlice_len _ _ _ $$ H
    iexists (some xs)
    unfold recBytesOwn
    isplitl
    · isplitr
      · ipureintro
        intro hn; subst hn
        apply hx; apply List.eq_nil_of_length_eq_zero
        rw [Hlen.1]; rfl
      · iexact H
    · ipureintro; rfl

/-- **`pbRecordM`'s decoded model is satisfiable** by the generic store. -/
theorem pbRecordM_sat : (pbRecordM (GF := GF)).Sat := by
  refine ⟨⟨walpb.Record, inferInstance, inferInstance,
    (inferInstance : IntoValTyped walpb.Record walpb.Record.ty), fun l => .rfl⟩, ?_⟩
  intro r l
  simp only [pbRecordM]
  iintro Hl
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := walpb.Record) (ty := walpb.Record.ty) l (zero_val walpb.Record))
  simp only [recTree, treeWp, treeWpL]
  iapply treeWp_cell
  iintro %pt Hpt
  isplitr
  · ipureintro; exact isPanic_intoVal pt
  iapply treeWp_cell
  iintro %pc Hpc
  isplitr
  · ipureintro; exact isPanic_intoVal pc
  iapply treeWp_bytes
  iintro %ds %Hds Hs -
  isplitr
  · ipureintro; exact isPanic_intoVal ds
  simp [litBody, strctKes, kesσ, envσ]
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro Hl
  imod recCell_freeze pt r.typ $$ Hpt with ⟨%o1, #c1, %h1⟩
  imod recCell_freeze pc r.crc $$ Hpc with ⟨%o2, #c2, %h2⟩
  icases recBytesOwn_of ds r.data Hds.2 $$ Hs with ⟨%o3, Hb, %h3⟩
  ihave Hnil := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  imodintro
  iexists ⟨o1, o2, o3, []⟩
  unfold recOwnC
  isplitl
  · iexists _
    iframe Hl c1 c2 Hb
    isplitl
    · iexact Hnil
    · ipureintro; exact ufWire_nil _
  · ipureintro
    rcases r with ⟨t, k, d⟩
    simp only [RecC.model] at h1 h2 h3 ⊢
    rw [← h1, ← h2, ← h3]; rfl

end sat

end EtcdGrove
end Perennial
