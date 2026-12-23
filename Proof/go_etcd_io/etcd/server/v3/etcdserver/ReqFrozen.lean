/-
**The KV requests the server's write methods take, in the codec's frozen form** (2026-12-23, #91): `Put`,
`DeleteRange` and `Txn` hand their request to `proto.Marshal` inside an `InternalRaftRequest`, and `Marshal` writes
the request's size cache, so its hidden cells must be in protobuf's invariant: the codec's `putReqRoC`,
`delRangeReqRoC`, `txnReqRoC`, at a content whose model is the operation. The premises of `Put` and `DeleteRange`
say it as the old predicate and what it lacks (`txn.putRequestIsU` with `putReqMarshalOk`, `txn.deleteRangeRequestIsU`
with `delRangeReqMarshalOk`: `putReqFrozen_iff`, `delRangeReqFrozen_iff`), `Txn`'s as `txnReqFrozen`. Each also bounds the
content's encoded size (`reqSizeMax`: `Marshal` allocates it). Until then they were the old
predicates alone: the visible fields and the unknown fields, no hidden cell of a delete or a transaction, and nothing
on which unknown fields.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.IrrModel
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.RequestsIntro
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbInternalRaftRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbOwnFreezeIrr
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.ReqSize

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **The `*pb.PutRequest` `r`, frozen, holds the put `op`.** -/
def putReqFrozen (r : Loc) (op : OpFull) : IProp GF :=
  iprop(∃ c : PutReqC, putReqRoC r c ∗ ⌜(apply.putOfC c = op ∧ apply.keyFits c.key) ∧
    putReqSize c < reqSizeMax⌝)

instance putReqFrozen_persistent (r : Loc) (op : OpFull) : Persistent (putReqFrozen (GF := GF) r op) := by
  unfold putReqFrozen; infer_instance

/-- Its fields, read-only. -/
theorem putReqFrozen_is (r : Loc) (op : OpFull) : putReqFrozen (GF := GF) r op ⊢ txn.putRequestIs r op := by
  unfold putReqFrozen
  iintro ⟨%c, #H, %hc⟩
  obtain ⟨⟨rfl, hk⟩, -⟩ := hc
  rw [show apply.putOfC c = txn.putOpOf c.key c.value c.lease c.prevKv c.ignoreValue c.ignoreLease from rfl]
  iapply txn.putRequestIs_of_roC r c (by unfold apply.keyFits at hk; omega) $$ H

/-- **The `*pb.DeleteRangeRequest` `r`, frozen, holds the delete `op`** (`txn.deleteRangeRequestIs` besides: its
range end is `nil` when empty, which `DeleteRange` reads and the frozen content does not say). -/
def delRangeReqFrozen (r : Loc) (op : OpFull) : IProp GF :=
  iprop(txn.deleteRangeRequestIs r op ∗
    ∃ c : DelRangeReqC, delRangeReqRoC r c ∗ ⌜(apply.delOfC c = op ∧ apply.keyFits c.key) ∧
      delRangeReqSize c < reqSizeMax⌝)

instance delRangeReqFrozen_persistent (r : Loc) (op : OpFull) :
    Persistent (delRangeReqFrozen (GF := GF) r op) := by
  unfold delRangeReqFrozen; infer_instance

/-- **The content `c` of a `TxnRequest` holds the transaction `t`**: every operation has its request, every key fits,
its puts' lease flags are ones `checkPutRequest` accepts, and its model is `t`. -/
def txnCOk (c : TxnReqC) (t : TxnModel) : Prop :=
  apply.txnReqCOk c ∧ (apply.txnOfC c).toModel = t ∧ (apply.txnOfC c).wireOk

/-- **The `*pb.TxnRequest` `r`, frozen, holds the transaction `t`**: `txn.txnRequestIsU`, what `Txn` took until
2026-12-23, and the codec's frozen message at every level (the hidden cells in protobuf's invariant, the unknown
fields valid) at a content whose model is `t` and whose encoded size is below `reqSizeMax` (a real restriction:
`reqSizeMax`'s docstring). -/
def txnReqFrozen (r : Loc) (t : TxnModel) : IProp GF :=
  iprop(txn.txnRequestIsU r t ∗ ∃ c : TxnReqC, txnReqRoC r c ∗
    ⌜txnCOk c t ∧ txnReqSize c < reqSizeMax⌝)

instance txnReqFrozen_persistent (r : Loc) (t : TxnModel) : Persistent (txnReqFrozen (GF := GF) r t) := by
  unfold txnReqFrozen; infer_instance

/-! ## The specs' premises: the predicate of before, and what `proto.Marshal` adds -/

/-- **The unknown fields of the message at `l` are what the decoder leaves** at the schema `S` (`ufWire`: no field
the message declares, at a wire type its decoder takes, is among them; else `proto.Marshal`'s bytes would decode to
another message). -/
def pbUfValid (T : Type) (S : FieldSchema) (l : Loc) : IProp GF :=
  iprop(∃ uf : List w8, pbUfRo T l uf ∗ ⌜ufWire S uf⌝)

/-- **The hidden cells of the message at `l` are in protobuf's invariant** (`pbMsg`: `proto.Marshal` writes the size
cache), its unknown fields valid at `S` (`pbUfValid`). -/
def pbHiddenOk (T : Type) [PbGoType T] [PbLevelCells GF T] (S : FieldSchema) (l : Loc) : IProp GF :=
  iprop(∃ uf : List w8, pbMsg T l uf ∗ ⌜ufWire S uf⌝)

instance pbUfValid_persistent (T : Type) (S : FieldSchema) (l : Loc) : Persistent (pbUfValid (GF := GF) T S l) := by
  unfold pbUfValid; infer_instance

instance pbHiddenOk_persistent (T : Type) [PbGoType T] [PbLevelCells GF T] (S : FieldSchema) (l : Loc) :
    Persistent (pbHiddenOk (GF := GF) T S l) := by
  unfold pbHiddenOk; infer_instance

/-- The content of the put `op`'s request with the unknown fields `uf` (`apply.putOfC`'s inverse). -/
def putCOf (op : OpFull) (uf : List w8) : PutReqC :=
  ⟨op.key, op.val, op.leaseID, op.base.prevKV, op.ignoreValue, op.ignoreLease, uf⟩

theorem putCOf_putOfC (c : PutReqC) : putCOf (apply.putOfC c) c.uf = c := rfl

/-- The content of the delete `op`'s request with the unknown fields `uf` (`apply.delOfC`'s inverse). -/
def delCOf (op : OpFull) (uf : List w8) : DelRangeReqC := ⟨op.key, op.base.rangeEnd, op.base.prevKV, uf⟩

theorem delCOf_delOfC (c : DelRangeReqC) : delCOf (apply.delOfC c) c.uf = c := rfl

/-- **What `proto.Marshal` needs of the `*pb.PutRequest` `l` holding `op`, beyond `txn.putRequestIsU`**: its unknown
fields are what the decoder leaves (`pbUfValid`), and its encoded size is below `reqSizeMax` (2026-12-23, #91; a real
restriction, not a vacuous one: `reqSizeMax`'s docstring). -/
def putReqMarshalOk (l : Loc) (op : OpFull) : IProp GF :=
  iprop(∃ uf : List w8, pbUfRo etcdserverpb.PutRequest l uf ∗
    ⌜ufWire putReqSchema uf ∧ putReqSize (putCOf op uf) < reqSizeMax⌝)

/-- **What `proto.Marshal` needs of the `*pb.DeleteRangeRequest` `l` holding `op`, beyond `txn.deleteRangeRequestIsU`**: its
hidden cells are in protobuf's invariant, its unknown fields what the decoder leaves (`pbHiddenOk`), and its encoded size
is below `reqSizeMax` (2026-12-23, #91; a real restriction, not a vacuous one: `reqSizeMax`'s docstring). -/
def delRangeReqMarshalOk (l : Loc) (op : OpFull) : IProp GF :=
  iprop(∃ uf : List w8, pbMsg etcdserverpb.DeleteRangeRequest l uf ∗
    ⌜ufWire delRangeReqSchema uf ∧ delRangeReqSize (delCOf op uf) < reqSizeMax⌝)

instance putReqMarshalOk_persistent (l : Loc) (op : OpFull) : Persistent (putReqMarshalOk (GF := GF) l op) := by
  unfold putReqMarshalOk; infer_instance

instance delRangeReqMarshalOk_persistent (l : Loc) (op : OpFull) :
    Persistent (delRangeReqMarshalOk (GF := GF) l op) := by
  unfold delRangeReqMarshalOk; infer_instance

/-- A frozen put request of bounded size has it. -/
theorem putReqMarshalOk_of_roC (l : Loc) (c : PutReqC) (h : putReqSize c < reqSizeMax) :
    putReqRoC (GF := GF) l c ⊢ putReqMarshalOk l (apply.putOfC c) := by
  unfold putReqRoC putReqMarshalOk pbMsg pbUfRo
  iintro ⟨-, -, ⟨-, #HU, -⟩, %hu⟩
  iexists c.uf
  isplitr
  · iexact HU
  ipureintro; exact ⟨hu, h⟩

/-- A frozen delete request of bounded size has it. -/
theorem delRangeReqMarshalOk_of_roC (l : Loc) (c : DelRangeReqC) (h : delRangeReqSize c < reqSizeMax) :
    delRangeReqRoC (GF := GF) l c ⊢ delRangeReqMarshalOk l (apply.delOfC c) := by
  unfold delRangeReqRoC delRangeReqMarshalOk
  iintro ⟨-, -, #HM, %hu⟩
  iexists c.uf
  isplitr
  · iexact HM
  ipureintro; exact ⟨hu, h⟩

/-- Two read-only views of a message's unknown fields agree. -/
theorem pbUfRo_agree (T : Type) (l : Loc) (u1 u2 : List w8) :
    pbUfRo (GF := GF) T l u1 ⊢ pbUfRo T l u2 -∗ ⌜u1 = u2⌝ := by
  unfold pbUfRo
  iintro ⟨%s1, #A1, #A2⟩ ⟨%s2, #B1, #B2⟩
  ihave %h := typedPointsto_agree_wand _ _ _ _ _ $$ A1 B1
  subst h
  ihave %e := ownSlice_agree _ _ _ _ _ $$ A2 B2
  ipureintro; exact e

/-- **`Put`'s premise is the frozen request.** -/
theorem putReqFrozen_iff (r : Loc) (op : OpFull) :
    putReqFrozen (GF := GF) r op ⊣⊢ txn.putRequestIsU r op ∗ putReqMarshalOk r op := by
  constructor
  · iintro #H
    ihave #H1 := putReqFrozen_is r op $$ H
    unfold putReqFrozen putReqRoC pbMsg txn.putRequestIsU putReqMarshalOk pbUfRo
    icases H with ⟨%c, ⟨-, -, ⟨-, #HU, -⟩, %hu⟩, %hc⟩
    obtain ⟨⟨rfl, -⟩, hs⟩ := hc
    isplitr
    · isplitr
      · iexact H1
      iexists c.uf
      iexact HU
    iexists c.uf
    isplitr
    · iexact HU
    ipureintro; exact ⟨hu, hs⟩
  · unfold txn.putRequestIsU txn.putRequestIs putReqFrozen putReqRoC putReqCells putReqFields putReqMarshalOk
    iintro ⟨⟨⟨%Hnn, %ks, %vs, %k, %v, %lease, %pk, %iv, %il, #H1, #Hk, #H2, #Hv, #H3, #H4, #H5, #H6,
      ⟨%uf, #Hinv, #HU⟩, %Hop, %Hkl⟩, -⟩, ⟨%uf', #HU', %hu, %hs⟩⟩
    ihave %he := pbUfRo_agree _ _ _ _ $$ HU HU'
    subst he
    ihave %Hl := ownSlice_len _ _ _ $$ Hk
    iexists (⟨k, v, lease, pk, iv, il, uf⟩ : PutReqC)
    isplitl
    · isplitr
      · ipureintro; exact Hnn
      isplitr
      · iexists ks, vs
        iframe H1 H2 H3 H4 H5 H6 Hk Hv
      isplitr
      · unfold pbMsg pbCacheInv pbUfRo
        iframe Hinv HU
        ipureintro
        show ufWire (pbSchemaOf etcdserverpb.PutRequest.ty) uf
        rw [pbSchemaOf_putReq]; exact ufWire_nilSchema hu
      ipureintro; exact hu
    ipureintro
    subst Hop
    refine ⟨⟨rfl, ?_⟩, hs⟩
    unfold apply.keyFits
    have h1 := Hl.1
    have h2 := Hl.2
    have e : sint.nat ks.len = (sint.Z ks.len).toNat := rfl
    show k.length < _
    omega

/-- **`DeleteRange`'s premise is the frozen request.** -/
theorem delRangeReqFrozen_iff (r : Loc) (op : OpFull) :
    delRangeReqFrozen (GF := GF) r op ⊣⊢
      txn.deleteRangeRequestIsU r op ∗ delRangeReqMarshalOk r op := by
  constructor
  · unfold delRangeReqFrozen delRangeReqRoC txn.deleteRangeRequestIsU delRangeReqMarshalOk
    iintro ⟨#H, %c, ⟨-, -, #HM, %hu⟩, %hc⟩
    obtain ⟨⟨rfl, -⟩, hs⟩ := hc
    isplitr
    · isplitr
      · iexact H
      iexists c.uf
      iunfold pbMsg at HM
      icases HM with ⟨-, #HU, -⟩
      unfold pbUfRo
      iexact HU
    iexists c.uf
    isplitr
    · iexact HM
    ipureintro; exact ⟨hu, hs⟩
  · unfold delRangeReqFrozen delRangeReqRoC delRangeReqCells delRangeReqFields txn.deleteRangeRequestIsU delRangeReqMarshalOk
    iintro ⟨⟨#H, -⟩, ⟨%uf, #HM, %hu, %hs⟩⟩
    isplitr
    · iexact H
    iunfold txn.deleteRangeRequestIs at H
    icases H with ⟨%Hnn, %ks, %es, %k, %e, %pk, #H1, #Hk, #H2, #He, #H3, %Hop, %Hkl, %Hne⟩
    ihave %Hl := ownSlice_len _ _ _ $$ Hk
    ihave %Hle := ownSlice_len _ _ _ $$ He
    iexists (⟨k, e, pk, uf⟩ : DelRangeReqC)
    isplitl
    · isplitr
      · ipureintro; exact Hnn
      isplitr
      · iexists ks, es
        iframe H1 H2 H3 Hk He
      isplitr
      · iexact HM
      ipureintro; exact hu
    ipureintro
    rw [txn.rangeEndOf_ok es e Hle.1 Hne] at Hop
    subst Hop
    refine ⟨⟨rfl, ?_⟩, hs⟩
    unfold apply.keyFits
    have h1 := Hl.1
    have h2 := Hl.2
    have e : sint.nat ks.len = (sint.Z ks.len).toNat := rfl
    show k.length < _
    omega

end defs

end EtcdGrove
end Perennial
