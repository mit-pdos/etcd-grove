/-
The proof of `Spec/google_golang_org/protobuf/proto/UnmarshalWalRecord.lean`, over the protobuf model's
code (#37 stage S3c2; until 2026-12-02 from the trust-boundary `proto.UnmarshalPb.spec` at the
registered `walpb.Record`): `Unmarshal` calls `modelUnmarshal` with the default options
(`proto.modelUnmarshalRecord`, through `modelOf` to `PbModelUnmarshal`). A success decodes the bytes
to the record (`recDecodeC`, whose model is `recDecode`'s: `recDecodeRaw_eq`), the decoded object owned
whole (`recOwnC`) is an `ownRec`; a failure means the bytes are no record's encoding: the encoder's
records (`recOf`) have no unknown fields, so they decode back (`recEncC_ok`, their size below `2^63`
as the input's length is).
-/
module

public import Spec.google_golang_org.protobuf.proto.UnmarshalWalRecord
public import Spec.google_golang_org.protobuf.proto.modelUnmarshalRecord

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open WalEnc WalFs

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

theorem recCell_optPtsTo {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] (p : Loc)
    (o : Option V) : recCell (GF := GF) p o ⊢ optPtsTo p (o.getD (zero_val V)) := by
  cases o <;> simp only [recCell, optPtsTo, Option.getD]
  · iintro %h; ileft; ipureintro; exact ⟨h, trivial⟩
  · iintro #H; iright; iexact H

theorem recBytesOwn_own (ds : GoSlice) (o : Option (List w8)) :
    recBytesOwn (GF := GF) ds o ⊢ ds ↦* (o.getD []) := by
  cases o <;> simp only [recBytesOwn, Option.getD]
  · iintro %h; subst h; iapply ownSlice_nil
  · iintro ⟨-, H⟩; iexact H

/-- The decoded record, owned whole, is an `ownRec` of its model. -/
theorem recOwnC_ownRec (l : Loc) (c : RecC) : recOwnC (GF := GF) l c ⊢ ownRec l c.model := by
  unfold recOwnC ownRec
  iintro ⟨%v, Hl, Ht, Hc, Hd, -, -⟩
  iexists v
  iframe Hl
  have e1 : c.model.typ = c.typ.getD (zero_val w64) := rfl
  have e2 : c.model.crc = c.crc.getD (zero_val w32) := rfl
  have e3 : c.model.data = c.data.getD [] := rfl
  rw [e1, e2, e3]
  isplitl [Ht]
  · iapply recCell_optPtsTo v.Type' c.typ; iexact Ht
  isplitl [Hc]
  · iapply recCell_optPtsTo v.Crc' c.crc; iexact Hc
  iapply recBytesOwn_own v.Data' c.data; iexact Hd

end lemmas

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [google_golang_org.protobuf.proto.Assumptions]
variable [go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]

/-- A failed decode: no WAL record encodes to `bs` (whose length is a slice's). -/
theorem recDecodeC_none_uFail (bs : List w8) (hlen : bs.length < 2 ^ 63)
    (h : recDecodeC bs = none) : UFail walCodec bs := by
  intro r hr
  have he : walCodec.encRec r = recEnc (recOf r) := rfl
  rw [he] at hr
  have hs : recSize (recOf r) < 2 ^ 63 := by rw [← recEnc_length, ← hr]; exact hlen
  have hok := recEncC_ok (recOf r) (by rw [recOf_uf]; exact ufWire.nil) hs
  rw [← hr] at hok
  unfold recDecode at hok
  rw [recDecodeRaw_eq, h] at hok
  cases hok

theorem proto.UnmarshalWalRecord.wp_proof
    (wp_mu : proto.modelUnmarshalRecord.spec (GF := GF) (hG := hG)) :
    proto.UnmarshalWalRecord.spec (GF := GF) (hG := hG) := by
  intro b bs dq l
  simp only [pbRecordC_blank]
  wp_start as ⟨Hb, Hl⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  wp_auto
  wp_apply (wp_mu _ l _ b dq bs rfl rfl rfl rfl rfl (Or.inr rfl)) $$ [$Hl $Hb] as %err ⟨Hb, Hr⟩
  iapply HΦ
  iframe Hb
  cases hc : recDecodeC bs with
  | none =>
    icases Hr with %Herr
    iright
    ipureintro
    refine ⟨Herr, recDecodeC_none_uFail bs ?_ hc⟩
    have := Hlen.1; word
  | some c =>
    icases Hr with ⟨%Herr, Hm⟩
    ileft
    iexists c.model
    isplitr
    · ipureintro
      refine ⟨Herr, ?_⟩
      show recDecode bs = some c.model
      unfold recDecode; rw [recDecodeRaw_eq, hc]; rfl
    iapply recOwnC_ownRec l c
    iexact Hm

end proof

end EtcdGrove
end Perennial
