/- Restore proposes one AddNode entry at term and index one. Its context
is the JSON-encoded member, hence the proto2 bytes field is present. -/
module

public import Proof.go_etcd_io.raft.v3.PbEntryTypeCore
public import Proof.google_golang_org.protobuf.proto.MarshalBootConfChangeLinked
public import Proof.go_etcd_io.raft.v3.raftpb.ConfChangeType__Enum
public import Proof.go_etcd_io.raft.v3.raftpb.EntryType__Enum

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.restore

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

variable [GooseExts]

def firstEntry (id : w64) (ctx : List w8) : EntryC :=
  ⟨some (W64 1), some (W64 1), some (W32 1), some (ccBootWire id ctx), []⟩

/-- A member context of at most one MiB leaves ample space in the initial
64 MB segment for the WAL framing, header, hard state and snapshot. -/
theorem firstEntry_size (id : w64) (ctx : List w8) (hctx : ctx ≠ []) (hs : ctx.length ≤ 2 ^ 20) :
    0 < entrySize (firstEntry id ctx) ∧ entrySize (firstEntry id ctx) ≤ ctx.length + 41 := by
  have h₁ := models_lab.pbcodec.varintSize_le (uint.nat id) id.isLt
  have h₂ := models_lab.pbcodec.varintSize_le ctx.length (by omega)
  have hbs : (ccBootWire id ctx).length ≤ ctx.length + 24 := by
    unfold varintSize at h₁ h₂
    simp [ccBootWire_bytes, hctx]
    omega
  have h₃ := models_lab.pbcodec.varintSize_le (ccBootWire id ctx).length (by omega)
  have hOne : optVarintSize (some 1) = 2 := by
    simp [optVarintSize, varintSize, Wire.varintEnc_lt128]
  have htag : optVarintSize (some (uint.Z (W64 (sint.Z (W32 1)))).toNat) = 2 := hOne
  have hone : optVarintSize (some (uint.Z (W64 1)).toNat) = 2 := hOne
  simp only [firstEntry, entrySize, Option.map_some, htag, hone, List.length_nil]
  omega

/-- Reading the entry and decoding its payload recovers the same member
identifier and context that the restore loop marshalled. -/
theorem firstEntry_wire (id : w64) (ctx : List w8) (hctx : ctx ≠ []) (hs : ctx.length ≤ 2 ^ 20) :
    entDecode (entryEncC (firstEntry id ctx)) = some (firstEntry id ctx).model ∧
    (entryEncC (firstEntry id ctx)).length ≤ ctx.length + 41 ∧
    ccDecodeV1 (firstEntry id ctx).model.Data' = some ⟨W32 0, id, ctx, W64 0⟩ := by
  have hsz := (firstEntry_size id ctx hctx hs).2
  have h := entryEncC_ok (firstEntry id ctx) (ufWire_nil _) (by omega)
  exact ⟨h.1, by rw [h.2]; exact hsz, ccDecodeV1_bootWire id ctx (by omega)⟩

variable [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.raft.v3.Assumptions]

/-- The restore caller owns freshly allocated cells and has no Raft
storage instance. Package the cells directly for the bootstrap encoder. -/
theorem wp_marshalConfChange (p pt pn : Loc) (cs : GoSlice) (id : w64) (ctx : List w8)
    (hctx : ctx ≠ []) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗
       p ↦ (⟨zero_val _, pt, pn, cs, null, slice.nil, 0⟩ : raftpb.ConfChange) ∗
       pt ↦ W32 0 ∗ pn ↦ id ∗ cs ↦*□ ctx }}
      (App (Val (@! google_golang_org.protobuf.proto.Marshal))
        (Val #(interface.mkOk (go.GoType.PointerType raftpb.ConfChange.ty) #p)))
    {{ (d : GoSlice), RET (PairV #d #interface.nil); d ↦* ccBootWire id ctx ∗ ⌜d ≠ slice.nil⌝ }} := by
  iintro %Φ ⟨#Hpkg, Hp, Ht, Hn, #Hctx⟩ HΦ
  ihave %hp := typedPointsto_not_null $$ Hp
  ihave %ht := typedPointsto_not_null $$ Ht
  ihave %hn := typedPointsto_not_null $$ Hn
  ipersist Ht
  ipersist Hn
  icases typedPointsto_split _ _ _ $$ Hp with Hp
  simp only [TypedPointsto.typedPointstoDef]
  icases Hp with ⟨Hs, HT, HN, HC, HI, Hu, Hsc, -⟩
  ihave Hnil : (slice.nil ↦* ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  imod pbMsg_alloc raftpb.ConfChange p (zero_val _) 0 slice.nil [] ⊤ (ufWire_nil _)
    $$ [$Hs $Hsc $Hu $Hnil] with #Hpb
  wp_apply (proto.wp_MarshalBootConfChange p (.own 1) ⟨W32 0, id, ctx, W64 0⟩ rfl)
    $$ [$Hpkg HT HN HC HI] as %d ⟨-, Hd⟩
  · iunfold bootConfChange
    iexists pt, pn, cs
    iframe HT Ht HN Hn HI HC Hctx Hpb
    ipureintro
    exact ⟨hp, ht, hn, fun h => (hctx h).elim⟩
  iapply HΦ
  ihave %hlen := ownSlice_len _ _ _ $$ Hd
  iframe Hd
  ipureintro
  intro he
  subst d
  have he' : ccBootWire id ctx = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [hlen.1]
    rfl
  simp [ccBootWire_bytes] at he'

omit [go_etcd_io.raft.v3.Assumptions] in
/-- Freeze the newly allocated entry, retaining the exact presence of the
four fields that determine the WAL bytes. -/
theorem firstEntry_ro (p pt pi py : Loc) (d : GoSlice) (id : w64) (ctx : List w8)
    (hd : d ≠ slice.nil) :
    (p ↦ (⟨zero_val _, pt, pi, py, d, slice.nil, 0⟩ : raftpb.Entry) ∗
      pt ↦ W64 1 ∗ pi ↦ W64 1 ∗ py ↦ W32 1 ∗ d ↦* ccBootWire id ctx : IProp GF) ⊢
      |={⊤}=> entRoC p (firstEntry id ctx) := by
  iintro ⟨Hp, Ht, Hi, Hy, Hd⟩
  ihave %hp := typedPointsto_not_null $$ Hp
  icases typedPointsto_split _ _ _ $$ Hp with Hp
  simp only [TypedPointsto.typedPointstoDef]
  icases Hp with ⟨Hs, HT, HI, HY, HD, Hu, Hsc, -⟩
  ihave Hnil : (slice.nil ↦* ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  imod pbMsg_alloc raftpb.Entry p (zero_val _) 0 slice.nil [] ⊤ (ufWire_nil _)
    $$ [$Hs $Hsc $Hu $Hnil] with #Hpb
  ipersist HT
  ipersist HI
  ipersist HY
  ipersist HD
  ipersist Ht
  ipersist Hi
  ipersist Hy
  imod ownSlice_persist $$ Hd with #Hd
  imodintro
  iunfold entRoC
  iexists pt, pi, py, d
  simp only [firstEntry, optCell, bytesC]
  iframe HT HI HY HD Ht Hi Hy Hd Hpb
  ipureintro
  exact ⟨hp, hd⟩

end Perennial.EtcdGrove.restore
