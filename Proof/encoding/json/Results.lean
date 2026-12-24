/-
The results of the encoding/json model's translated part (`models/encoding/json`, the main tree's
`Code/encoding/json`; mit-pdos/etcd-grove#24, J2/J3): each proved spec with its callees' proofs
plugged in (Perennial's `sync.Mutex`), restated, with `#print axioms` of each.

* the codec registry: `SetCodec`, `getCodec`, registered `decoderCodec` (`Registry.lean`: `codecInv`, `codecUnset`,
  `codecSetWith`);
* validity: `isSpace`, `skipSpace`, `valid` (over the registered codec's `Scan`, `scanOk F`);
* the stream decoder's pieces: `endsInNumber`, and `NewDecoder` at the model's decoder
  `decRepModel` (`DecoderModel.lean`);
* the per-type dispatch and the entry points: `marshalAny`, `Marshal` (`marshalVia J F v`), and
  `Unmarshal` (`unmarshalVia J F ptr`);
* the marshal element dispatch (#85 M1, 2026-12-04): `marshalElems`, a slice of `*T` with the
  generated `JSONModelMarshalPtr` (`MarshalElemsDefs.lean`), over Perennial's `reflect` model;
  `marshalAny` (so `Marshal`) now takes it, hence `reflectExt`; its nesting bound `nesting` (a copy of
  `jsoncodec.Nesting`);
* the element dispatch (2026-12-04, `notes/json-model.md`), over Perennial's `reflect` model:
  `elemCodec`, `ptrCodec`, `validBy`, `isNull`, `unmarshalPtr`, and `unmarshalElems` where it takes
  no route (`elemsNone`) and on its pointer route (a `**T`, `Elems.lean`'s `ptrDec`), which
  `Unmarshal` covers too.

Proved elsewhere: `NewEncoder` and `Encoder.Encode` on a connection, at the model's encoder
`encRepModel` (`Codec/NewEncoder.lean`, `Codec/Encoder__Encode_conn.lean`: linked by their user,
vr's `Link.lean`, since `Encode`'s spec is over `net`), `Encoder.Encode` on an HTTP response writer
(`Codec/Encoder__Encode_resp.lean`, #85: to be linked by etcd's peer members handler), and so
`Decoder.fetch` on a connection
(`Codec/Decoder__fetch_conn.lean`); `Decoder.Decode` is proved by its user at its stream (vr's
`events.Decoder.Decode_frame`).
-/
module

public import Proof.encoding.json.Codec.getCodec
public import Proof.encoding.json.Codec.SetCodec
public import Proof.encoding.json.Codec.isSpace
public import Proof.encoding.json.Codec.skipSpace
public import Proof.encoding.json.Codec.valid
public import Proof.encoding.json.Codec.validBy
public import Proof.encoding.json.Codec.nesting
public import Proof.encoding.json.Codec.marshalElems
public import Proof.encoding.json.Codec.marshalAny
public import Proof.encoding.json.Codec.Marshal
public import Proof.encoding.json.Codec.Unmarshal
public import Proof.encoding.json.Codec.endsInNumber
public import Proof.encoding.json.Codec.NewDecoder
public import Proof.encoding.json.Codec.elemCodec
public import Proof.encoding.json.Codec.ptrCodec
public import Proof.encoding.json.Codec.unmarshalElems
public import Proof.encoding.json.Codec.isNull
public import Proof.encoding.json.Codec.unmarshalPtr
public import Proof.encoding.json.Codec.unmarshalSlice
public import Proof.encoding.json.Codec.jsonKind
public import Perennial.Proof.sync.Link
public import Perennial.Proof.reflect.Link

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI

namespace encoding.json

section results
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [encoding.json.Assumptions] [sync.Assumptions] [reflect.Assumptions]

theorem getCodec.wp : getCodec.spec (GF := GF) (hG := hG) :=
  getCodec.wp_proof sync.Mutex.wp_Lock sync.Mutex.wp_Unlock

theorem decoderCodec.wp : decoderCodec.spec (GF := GF) (hG := hG) :=
  decoderCodec.wp_proof sync.Mutex.wp_Lock sync.Mutex.wp_Unlock

theorem SetCodec.wp : SetCodec.spec (GF := GF) (hG := hG) :=
  SetCodec.wp_proof sync.Mutex.wp_Lock sync.Mutex.wp_Unlock

theorem isSpace.wp : isSpace.spec (GF := GF) (hG := hG) := isSpace.wp_proof

theorem skipSpace.wp : skipSpace.spec (GF := GF) (hG := hG) := skipSpace.wp_proof isSpace.wp

theorem valid.wp : valid.spec (GF := GF) (hG := hG) := valid.wp_proof skipSpace.wp

theorem validBy.wp : validBy.spec (GF := GF) (hG := hG) := validBy.wp_proof skipSpace.wp

theorem nesting.wp : nesting.spec (GF := GF) (hG := hG) := nesting.wp_proof

theorem marshalElems.wp [HasExt reflectExt] : marshalElems.spec (GF := GF) (hG := hG) :=
  marshalElems.wp_proof nesting.wp

theorem marshalAny.wp [HasExt reflectExt] : marshalAny.spec (GF := GF) (hG := hG) :=
  marshalAny.wp_proof getCodec.wp marshalElems.wp

theorem Marshal.wp [HasExt reflectExt] : Marshal.spec (GF := GF) (hG := hG) :=
  Marshal.wp_proof marshalAny.wp

theorem elemCodec.wp [HasExt reflectExt] : elemCodec.spec (GF := GF) (hG := hG) :=
  elemCodec.wp_proof reflect.wp_New reflect.Value.wp_Interface

theorem ptrCodec.wp [HasExt reflectExt] : ptrCodec.spec (GF := GF) (hG := hG) :=
  ptrCodec.wp_proof reflect.wp_Zero reflect.Value.wp_Interface reflect.rtype.wp_Kind
    reflect.rtype.wp_Elem elemCodec.wp

theorem isNull.wp : isNull.spec (GF := GF) (hG := hG) := isNull.wp_proof skipSpace.wp

theorem unmarshalPtr.wp [HasExt reflectExt] : unmarshalPtr.spec (GF := GF) (hG := hG) :=
  unmarshalPtr.wp_proof isNull.wp

theorem jsonKind.wp : jsonKind.spec (GF := GF) (hG := hG) := jsonKind.wp_proof

theorem unmarshalSlice.wp [HasExt reflectExt] : unmarshalSlice.spec (GF := GF) (hG := hG) :=
  unmarshalSlice.wp_proof skipSpace.wp jsonKind.wp unmarshalPtr.wp

theorem unmarshalElems.wp [HasExt reflectExt] : unmarshalElems.spec (GF := GF) (hG := hG) :=
  unmarshalElems.wp_proof reflect.wp_ValueOf reflect.Value.wp_Kind reflect.Value.wp_Type
    reflect.rtype.wp_Kind reflect.rtype.wp_Elem ptrCodec.wp validBy.wp unmarshalPtr.wp
    unmarshalSlice.wp

theorem Unmarshal.wp [HasExt reflectExt] : Unmarshal.spec (GF := GF) (hG := hG) :=
  Unmarshal.wp_proof getCodec.wp valid.wp unmarshalElems.wp

theorem endsInNumber.wp : endsInNumber.spec (GF := GF) (hG := hG) := endsInNumber.wp_proof

end results

end encoding.json
end Perennial

#print axioms Perennial.encoding.json.getCodec.wp
#print axioms Perennial.encoding.json.decoderCodec.wp
#print axioms Perennial.encoding.json.SetCodec.wp
#print axioms Perennial.encoding.json.isSpace.wp
#print axioms Perennial.encoding.json.skipSpace.wp
#print axioms Perennial.encoding.json.validBy.wp
#print axioms Perennial.encoding.json.valid.wp
#print axioms Perennial.encoding.json.nesting.wp
#print axioms Perennial.encoding.json.marshalElems.wp
#print axioms Perennial.encoding.json.marshalAny.wp
#print axioms Perennial.encoding.json.Marshal.wp
#print axioms Perennial.encoding.json.elemCodec.wp
#print axioms Perennial.encoding.json.ptrCodec.wp
#print axioms Perennial.encoding.json.isNull.wp
#print axioms Perennial.encoding.json.unmarshalPtr.wp
#print axioms Perennial.encoding.json.jsonKind.wp
#print axioms Perennial.encoding.json.unmarshalSlice.wp
#print axioms Perennial.encoding.json.unmarshalElems.wp
#print axioms Perennial.encoding.json.Unmarshal.wp
#print axioms Perennial.encoding.json.endsInNumber.wp
#print axioms Perennial.encoding.json.NewDecoder.wp_proof
