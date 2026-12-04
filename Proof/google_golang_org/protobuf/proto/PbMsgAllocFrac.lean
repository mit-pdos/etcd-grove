/-
**`pbMsg_alloc` from unknown fields held at any fraction** (#37, 2026-12-04, pb37-h-frz): the hidden-field
invariant of a message (`pbMsg`, `InvPbCore.lean`) allocated from its owned `state`, `sizeCache` and
`unknownFields` cells and its unknown fields' bytes at a fraction `dq`, as an owned message (`PbOwned`'s `ownC`)
holds them (`∃ du, v.unknownFields' ↦*{du} c.uf`). `pbMsg` keeps the bytes persistent (`↦*□`), which any
fraction gives (`ownSlice_persist`); the three cells are still consumed whole, so the object gets one
invariant, as with `pbMsg_alloc` (`MsgOut.lean`, `snapUfT`). Used by the freeze laws of the owned messages
(`<t>OwnC_freeze`, `etcdserverpb/PbOwnFreeze.lean`, `mvccpb/PbOwnFreeze.lean`, QuePaxa's `PbOwnFreeze.lean`).
-/
module

public import Proof.go_etcd_io.raft.v3.InvPbCore

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

/-- Unknown fields valid at a schema are valid at the empty one (`pbSchemaOf` of every type but raft's and the
WAL's: the freeze laws' `pbMsg_alloc_frac` premise; as `etcdserverpb`'s `ufWire_nilSchema`, which packages outside
`etcdserverpb` do not import). -/
theorem ufWire_toNil {s : FieldSchema} {uf : List w8} (h : ufWire s uf) : ufWire [] uf := by
  induction h with
  | nil => exact .nil
  | cons num wt tag v rest ht hv _ _ ih =>
    exact .cons num wt tag v rest ht hv (fun p hp => by simp at hp) ih

section frac
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

open Iris.ProofMode in
/-- **The hidden fields' invariant, the unknown fields' bytes at any fraction** (`pbMsg_alloc`'s
`us ↦* uf` weakened to `us ↦*{dq} uf`). -/
theorem pbMsg_alloc_frac (T : Type) [PbGoType T] [PbLevelCells GF T] (l : Loc)
    (st : google_golang_org.protobuf.internal.impl.MessageState)
    (sc : w32) (us : GoSlice) (uf : List w8) (dq : DFrac) (E : CoPset)
    (huf : ufWire (pbSchemaOf (PbGoType.goTy T)) uf) :
    (l.[T, go!"state"] ↦ st ∗ l.[T, go!"sizeCache"] ↦ sc ∗ l.[T, go!"unknownFields"] ↦ us ∗
      us ↦*{dq} uf : IProp GF) ⊢ |={E}=> pbMsg T l uf := by
  iintro ⟨H1, H2, H3, H4⟩
  unfold pbMsg
  imod pbCacheInv_alloc T l uf st sc E $$ H1 H2 with ⟨%γ, #Hi⟩
  iunfold pbCacheInv at Hi
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ H3 with #H3
  imod ownSlice_persist _ _ _ $$ H4 with #H4
  imodintro
  isplitr
  · iexists γ; iexact Hi
  isplitl
  · iexists us
    iframe H3 H4
  · ipureintro; exact huf

end frac

end EtcdGrove
end Perennial
