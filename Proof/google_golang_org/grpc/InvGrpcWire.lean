/-
**grpc's wire: the model's bytes, the service table and the address facts** (phase 7; S2's
core, `notes/phase7-plan.md`, "S2 draft signatures", and SW1, `notes/phase7-endstate.md` §1.2): what
the grpc model (`models/grpc`) writes on a connection, as Lean functions of its Go code's bytes, the
service table an address serves, and what an address serving it is. Definitions and their laws; no
axiom (two opaques, `grpcCliPI`/`grpcSrvPI`, below). The connection's protocols over these bytes,
`grpcCliP`/`grpcSrvP`, are the call library's (`InvGrpcCallLib.lean`, S3.1), which replaced the
per-data-frame unary slot of S2's §0a that was here.

**The model's bytes** (`models/grpc/model_wire.go`; one stream per connection). A frame is a kind
byte and a body. `be32 n` is `binary.BigEndian.AppendUint32(nil, uint32(n))`; `headerBlock kind fs`
is `appendHeaderBlock(nil, kind, fs)` (its length and count as `uint32`s, then each field as two
length-prefixed strings); `grpcMsgHdr bs` the 5-byte gRPC message header of an uncompressed
message (`msgHeader`: flag `0`, the length); `dataFrame bs` `appendData(nil, grpcMsgHdr bs, bs)`.
The client writes `clientPrefaceBytes` (`clientPreface`), then `headFrame fs`
(`newClientTransportStream`, one write), then `dataFrame bs ++ closeFrame` (`csAttempt.sendMsg` of
a unary call: `Write(hdr, payld, Last: true)`, one write), and maybe `cancelFrame` (a `Close` with
an error). The server writes `settingsBytes` (`handleRawConn`), then header, data, trailer and reset
frames (`SrvFrame`).

**Header fields.** `pathOf fs`: the method (`operateHeaders`' last `:path`); `fieldLast fs k`, the
last value of `k`; `fieldVals fs k`, all of `k`'s values in order. `grpcFieldsMd fs md`: the
incoming metadata `md` the server's `operateHeaders` makes of `fs`, on every key grpc does not set
itself (`grpcReservedKey`), as `grpcAttemptMd` states it on the client's side: the values of the
key's fields, base64-decoded for a `-bin` key as the server decodes them (`grpcHdr.binHdrDec`; grpc's
client writes the raw standard encodings `b64Raw`, which it decodes back, `binHdrDec_b64Raw`); and no
key with no values. `grpcMsgDecode` is `decodeGrpcMessage` (the
`grpc-message` field's percent-decoding, `model_http_util.go`).

**Addresses.** `grpcAddrAt a Svc` (persistent): `a`'s protocols are grpc's for `Svc` as the S2
interface states them, the **opaque** `grpcCliPI Svc`/`grpcSrvPI Svc` (trusted text; `grpcCliPI` has two laws,
`InvGrpcDialOk.lean`, `grpcSrvPI` none; `notes/audit.md`; their intended reading is `grpcCliP Svc`/`grpcSrvP Svc`, which take their place
once S2 and S3 prove `ClientConn.Invoke`, `NewStream` and `Server.Serve` over the model: over the defined protocols,
a raw Go program could dial or listen on a grpc address and write or read the model's frames, a
head with no data frame or a reader expecting `settingsBytes` of real HTTP/2, so an axiom over
`grpcAddrAt` would be unsound), and the slot map exists; until then `grpcCliP`/`grpcSrvP` and their
parse laws are a library no address uses; set once from `addrUnset a` (`grpc_addr_set`). `grpcSvcAt a name Wq Wp Spec`
(persistent, heap-free): the table `a` serves has an entry for `name` at the wire parts `Wq`, `Wp`,
and a caller of `Spec` meets it after an update (`grpcSvcAt_of_addr`, `grpcSvcAt_mono_upd`);
`grpcSvcNRAt a name`: that entry is flagged as never refusing (`GrpcEntry.nr`, `grpcSvcNRAt_of_addr`).

**Wildcards** (D21; quepaxa-plain plan §9 axiom 10, 2026-12-01). `grpcLisAt la Svc` (persistent):
every valid address a listener at `la` takes (`lisAccepts`: every address with its port, for a
wildcard) serves `Svc`, and the right to listen at `la` is in an invariant; set once from `lisUnset la`
(`grpc_lis_set`); each address it takes serves `Svc` (`grpcLisAt_addr`). What `grpcServeTok`'s
wildcard form holds.

**Sealed** (`@[no_expose]`, decision A of `notes/phase7-endstate.md`): `grpcAddrAt`, `grpcLisAt`, `grpcSvcAt`,
`grpcSvcNRAt` and `grpcStreamSvcAt`; outside this module they are used through their laws only (`grpc_addr_set`,
`grpc_addr_set_tok`, `grpcAddrAt_regCtx`, `grpcAddrAt_slots`, `grpc_listen_au`, `grpc_lis_set`,
`grpcLisAt_addr`, `grpcLisAt_ok`, `grpcLisAt_slots`, `grpc_listen_lis_au`, `grpcSvcAt_of_addr`,
`grpcSvcAt_mono_upd`, `grpcSvcNRAt_of_addr`, `grpcStreamSvcAt_of_addr`, `grpcStreamSvcAt_mono`).

**Parsing.** A well-formed head (`headOk`: its block's length fits its `uint32`; the model's
check before it writes a block, `headerListOk`, gives it: `headOk_of_listOk`, F1 of §0a) and a data
frame of a message below `2 ^ 32` bytes are determined by their bytes (`head_prefix_inj`,
`dataFrame_prefix_inj`); the parse laws of whole frame sequences are the call library's.
-/
module

public import GooseLang.Ext.Net.Slot
public import Proof.google_golang_org.grpc.InvGrpcBase
public import Proof.google_golang_org.grpc.InvGrpcCall
public import Proof.encoding.base64.Base

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

/-! ## The model's bytes -/

/-- `binary.BigEndian.AppendUint32(nil, uint32(n))`. -/
def be32 (n : Nat) : List w8 :=
  [BitVec.ofNat 8 (n / 2 ^ 24), BitVec.ofNat 8 (n / 2 ^ 16), BitVec.ofNat 8 (n / 2 ^ 8),
    BitVec.ofNat 8 n]

@[simp] theorem be32_length (n : Nat) : (be32 n).length = 4 := rfl

/-- `be32` is the reverse of the little-endian encoding (what `binary.BigEndian.AppendUint32`
appends: `Spec/encoding/binary/bigEndian__AppendUint32.lean`). -/
theorem u32Le_reverse (v : w32) : (u32Le v).reverse = be32 (uint.nat v) := by
  simp only [u32Le, u32LeDef, LittleEndian.split, be32, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, Nat.div_div_eq_div_mul]

/-- `be32` sees its argument modulo `2 ^ 32`. -/
theorem be32_mod (n : Nat) : be32 (n % 2 ^ 32) = be32 n := by
  simp only [be32, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;> simp only [BitVec.toNat_ofNat] <;>
    omega

/-- HTTP/2's client connection preface (`clientPreface`). -/
def clientPrefaceBytes : List w8 := go!"PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n"

/-- The frame kinds (`model_wire.go`). -/
def frameHead : w8 := 1
def frameData : w8 := 2
def frameClose : w8 := 3
def frameCancel : w8 := 4
def frameHeader : w8 := 5
def frameTrailer : w8 := 6
def frameReset : w8 := 7
def frameSettings : w8 := 8

/-- The server's preface (`handleRawConn`: `rawConn.Write([]byte{frameSettings})`). -/
def settingsBytes : List w8 := [frameSettings]

/-- One header field's encoding in a header block. -/
def fieldBytes (f : GoString × GoString) : List w8 :=
  be32 f.1.length ++ f.1 ++ be32 f.2.length ++ f.2

/-- `appendHeaderBlock(nil, kind, fs)`. -/
def headerBlock (kind : w8) (fs : List (GoString × GoString)) : List w8 :=
  kind :: be32 (4 + (fs.map fun f => 8 + f.1.length + f.2.length).sum) ++ be32 fs.length ++
    (fs.map fieldBytes).flatten

/-- The client's head frame. -/
def headFrame (fs : List (GoString × GoString)) : List w8 := headerBlock frameHead fs

/-- The 5-byte header of an uncompressed gRPC message (`msgHeader`). -/
def grpcMsgHdr (bs : List w8) : List w8 := 0 :: be32 bs.length

/-- A data frame of the message `bs` (`appendData`). -/
def dataFrame (bs : List w8) : List w8 := frameData :: grpcMsgHdr bs ++ bs

def closeFrame : List w8 := [frameClose]
def cancelFrame : List w8 := [frameCancel]

/-- HTTP/2's `REFUSED_STREAM` error code (`errCodeRefusedStream`). -/
def errCodeRefusedStream : Nat := 7

/-- `maxHeaderBlock`: the receivers' limit on a header list (16 MiB). -/
def maxHeaderBlock : Nat := 16 * 2 ^ 20

/-- **A header list within the receiver's limit** (`¬ headerListTooLarge(fs)`, the model's check
before it writes a block: `model_wire.go`, F1 of `notes/phase7-plan.md` §0a), counted as HTTP/2
does: name, value and 32 per field. -/
def headerListOk (fs : List (GoString × GoString)) : Prop :=
  (fs.map fun f => 32 + f.1.length + f.2.length).sum ≤ maxHeaderBlock

/-- The fields of a slice of the model's `headerField`s. -/
def hfPairs [GooseExts] (hs : List google_golang_org.grpc.headerField) : List (GoString × GoString) :=
  hs.map fun h => (h.Name', h.Value')

/-- A frame the server writes. -/
inductive SrvFrame where
  | header (fs : List (GoString × GoString))
  | data (bs : List w8)
  | trailer (fs : List (GoString × GoString))
  | reset (code : Nat)
  /-- The marker of a header (`kind = frameHeader`) or trailer block over the client's limit, which
  the server did not send (`appendOversizedBlock`). -/
  | oversized (kind : w8)

/-- A server frame's bytes (`writeHeaderBlock`, `Write`, `WriteStatus`/`writeEarlyAbort`,
`appendReset`). -/
def srvFrameBytes : SrvFrame → List w8
  | .header fs => headerBlock frameHeader fs
  | .data bs => dataFrame bs
  | .trailer fs => headerBlock frameTrailer fs
  | .reset c => frameReset :: be32 c
  | .oversized k => k :: be32 (maxHeaderBlock + 1)

/-! ## Header fields -/

/-- All the values of the key `k`, in order. -/
def fieldVals (fs : List (GoString × GoString)) (k : GoString) : List GoString :=
  (fs.filter fun f => f.1 = k).map (·.2)

/-- The last value of the key `k`. -/
def fieldLast (fs : List (GoString × GoString)) (k : GoString) : Option GoString :=
  (fieldVals fs k).getLast?

/-- The method a head names (`operateHeaders`: the last `:path`). -/
def pathOf (fs : List (GoString × GoString)) : Option GoString := fieldLast fs go!":path"

/-- `base64.RawStdEncoding.EncodeToString` (no padding): base64's `rawStdEnc`, the definition
base64's package fact gives `RawStdEncoding.EncodeToString`. -/
abbrev b64Raw (d : List w8) : List w8 := _root_.Perennial.encoding.base64.rawStdEnc d

namespace grpcHdr

/-- **`decodeBinHeader(v)`** (#81 group S, 2026-12-03): a `-bin` header's value decoded as base64, by
`StdEncoding` when its length is a multiple of four (padded, or needing none), else by
`RawStdEncoding` (without padding); newlines skipped (`dropNL`); `none` (an error) when it is not
base64 text. (In `HeaderFields.lean` until 2026-12-04.) -/
def binHdrDec (v : GoString) : Option (List w8) :=
  if v.length % 4 = 0 then _root_.Perennial.encoding.base64.stdDec v
  else _root_.Perennial.encoding.base64.rawStdDec v

end grpcHdr

/-- **The incoming metadata `md` the server makes of the head `fs`** (`operateHeaders`), on every key
grpc does not set itself (see the file header): a `-bin` key's values those of its fields, each
decoded as the server decodes it (`grpcHdr.binHdrDec`; 2026-12-04, H2: stated through the encoder,
`b64Raw`, until then, which a padded value does not meet); any other key's, its fields'. -/
def grpcFieldsMd (fs : List (GoString × GoString)) (md : GrpcMd) : Prop :=
  (∀ k, ¬ grpcReservedKey k →
    if go!"-bin" <:+ k then (fieldVals fs k).map grpcHdr.binHdrDec = (metadata.mdVals md k).map some
    else metadata.mdVals md k = fieldVals fs k) ∧
  ∀ k, mdGet md k ≠ some []

/-- A hexadecimal digit's value (`strconv.ParseUint(_, 16, 8)` on one digit). -/
def hexVal (c : w8) : Option Nat :=
  if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then some (c.toNat - 48)
  else if 97 ≤ c.toNat ∧ c.toNat ≤ 102 then some (c.toNat - 87)
  else if 65 ≤ c.toNat ∧ c.toNat ≤ 70 then some (c.toNat - 55)
  else none

/-- `decodeGrpcMessage` (`model_http_util.go`): each `%` followed by two hexadecimal digits is the
byte they denote; everything else is kept. -/
def grpcMsgDecode : List w8 → List w8
  | c :: a :: b :: rest =>
    if c = 37 then
      match hexVal a, hexVal b with
      | some x, some y => BitVec.ofNat 8 (16 * x + y) :: grpcMsgDecode rest
      | _, _ => c :: grpcMsgDecode (a :: b :: rest)
    else c :: grpcMsgDecode (a :: b :: rest)
  | l => l
termination_by l => l.length

/-! ## Parsing: a well-formed head is determined by its bytes -/

/-- **A head grpc frames faithfully**: its block's length fits the `uint32` it is written as
(`appendHeaderBlock` truncates it otherwise: `notes/phase7-plan.md`, §0a, finding F1). -/
def headOk (fs : List (GoString × GoString)) : Prop :=
  4 + (fs.map fun f => 8 + f.1.length + f.2.length).sum < 2 ^ 32

/-- **A head whose field names are lower case** (#81 S2, 2026-12-02): every name an ASCII word with no
upper-case letter (`metadata.rawKeyLower`). grpc's client writes only such heads (its names are
literals, the credentials' keys and the outgoing metadata's, all lower case:
`grpcHdr.headKeysLower_of_fields`); HTTP/2 refuses any other (x/net/http2's `validWireHeaderFieldName`),
so grpc-go's server never sees one. What the server's `MD` keys rest on (`metadata.transportMDRaw`).
The model's server does not check the names' case itself (`readHeaderBlock` takes any bytes; x/net
would refuse them): a future proof of `Serve` must keep this client-head fact (from `grpcCliP`), or add
a server-side check mirroring x/net's `validWireHeaderFieldName` to the model (r7 review,
`notes/axiom-review/grpc-s1-review.md`, caveat 3). -/
def headKeysLower (fs : List (GoString × GoString)) : Prop :=
  ∀ f ∈ fs, metadata.rawKeyLower f.1

theorem be32_inj {n m : Nat} (hn : n < 2 ^ 32) (hm : m < 2 ^ 32) (h : be32 n = be32 m) :
    n = m := by
  simp only [be32, List.cons.injEq, and_true] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e1 := congrArg BitVec.toNat h1
  have e2 := congrArg BitVec.toNat h2
  have e3 := congrArg BitVec.toNat h3
  have e4 := congrArg BitVec.toNat h4
  simp only [BitVec.toNat_ofNat] at e1 e2 e3 e4
  omega

theorem be32_append_inj {n m : Nat} {x y : List w8} (hn : n < 2 ^ 32) (hm : m < 2 ^ 32)
    (h : be32 n ++ x = be32 m ++ y) : n = m ∧ x = y := by
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
  exact ⟨be32_inj hn hm h1, h2⟩

theorem fieldBytes_append_inj {f f' : GoString × GoString} {x y : List w8}
    (h1 : f.1.length < 2 ^ 32) (h2 : f.2.length < 2 ^ 32) (h1' : f'.1.length < 2 ^ 32)
    (h2' : f'.2.length < 2 ^ 32) (h : fieldBytes f ++ x = fieldBytes f' ++ y) :
    f = f' ∧ x = y := by
  simp only [fieldBytes, List.append_assoc] at h
  obtain ⟨hl1, h⟩ := be32_append_inj h1 h1' h
  obtain ⟨hn, h⟩ := List.append_inj h hl1
  obtain ⟨hl2, h⟩ := be32_append_inj h2 h2' h
  obtain ⟨hv, h⟩ := List.append_inj h hl2
  exact ⟨Prod.ext hn hv, h⟩

/-- Each field of a well-formed head fits a `uint32`. -/
theorem headOk_field {fs : List (GoString × GoString)} (h : headOk fs) :
    ∀ f ∈ fs, f.1.length < 2 ^ 32 ∧ f.2.length < 2 ^ 32 := by
  intro f hf
  have hle : ∀ (l : List (GoString × GoString)), f ∈ l →
      8 + f.1.length + f.2.length ≤ (l.map fun f => 8 + f.1.length + f.2.length).sum := by
    intro l hl
    induction l with
    | nil => simp at hl
    | cons g l ih =>
      simp only [List.mem_cons] at hl
      simp only [List.map_cons, List.sum_cons]
      rcases hl with rfl | hl
      · omega
      · have := ih hl; omega
  have := hle fs hf
  unfold headOk at h
  omega

theorem fieldsBytes_append_inj : ∀ {fs fs' : List (GoString × GoString)} {x y : List w8},
    fs.length = fs'.length →
    (∀ f ∈ fs, f.1.length < 2 ^ 32 ∧ f.2.length < 2 ^ 32) →
    (∀ f ∈ fs', f.1.length < 2 ^ 32 ∧ f.2.length < 2 ^ 32) →
    (fs.map fieldBytes).flatten ++ x = (fs'.map fieldBytes).flatten ++ y → fs = fs' ∧ x = y
  | [], [], _, _, _, _, _, h => by simpa using h
  | f :: fs, f' :: fs', x, y, hl, hb, hb', h => by
    simp only [List.map_cons, List.flatten_cons, List.append_assoc] at h
    have ⟨b1, b2⟩ := hb f (by simp)
    have ⟨b1', b2'⟩ := hb' f' (by simp)
    obtain ⟨rfl, h2⟩ := fieldBytes_append_inj b1 b2 b1' b2' h
    obtain ⟨rfl, rfl⟩ := fieldsBytes_append_inj (by simpa using hl)
      (fun g hg => hb g (by simp [hg])) (fun g hg => hb' g (by simp [hg])) h2
    exact ⟨rfl, rfl⟩

/-- **The model's check makes a head well formed**: a list within the limit has a block whose
length fits its `uint32` (F1). -/
theorem headOk_of_listOk {fs : List (GoString × GoString)} (h : headerListOk fs) : headOk fs := by
  unfold headerListOk maxHeaderBlock at h
  unfold headOk
  have : (fs.map fun f => 8 + f.1.length + f.2.length).sum ≤
      (fs.map fun f => 32 + f.1.length + f.2.length).sum := by
    clear h
    induction fs with
    | nil => simp
    | cons f fs ih => simp only [List.map_cons, List.sum_cons]; omega
  omega

theorem headOk_length {fs : List (GoString × GoString)} (h : headOk fs) : fs.length < 2 ^ 32 := by
  unfold headOk at h
  have : 8 * fs.length ≤ (fs.map fun f => 8 + f.1.length + f.2.length).sum := by
    clear h
    induction fs with
    | nil => simp
    | cons f fs ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
  omega

/-- **A header block is determined by its bytes**: two well-formed blocks of a kind, followed by
`x` and by `y`, with the same bytes, are the same block, followed by the same bytes. -/
theorem headerBlock_append_inj {k : w8} {fs fs' : List (GoString × GoString)} {x y : List w8}
    (hok : headOk fs) (hok' : headOk fs') (h : headerBlock k fs ++ x = headerBlock k fs' ++ y) :
    fs = fs' ∧ x = y := by
  simp only [headerBlock, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
  obtain ⟨-, h⟩ := be32_append_inj hok hok' h
  obtain ⟨hc, h⟩ := be32_append_inj (headOk_length hok) (headOk_length hok') h
  exact fieldsBytes_append_inj hc (headOk_field hok) (headOk_field hok') h

/-- The same, for a block that is a prefix of another followed by `y`. -/
theorem headerBlock_prefix_inj {k : w8} {fs fs' : List (GoString × GoString)} {y : List w8}
    (hok : headOk fs) (hok' : headOk fs') (h : headerBlock k fs <+: headerBlock k fs' ++ y) :
    fs = fs' := by
  obtain ⟨z, hz⟩ := h
  exact (headerBlock_append_inj hok hok' hz).1

/-- **A client's head is determined by its bytes**: a well-formed head after the preface, a prefix
of another well-formed head after the preface followed by anything, is that head. -/
theorem head_prefix_inj {fs fs' : List (GoString × GoString)} {y : List w8}
    (hok : headOk fs) (hok' : headOk fs')
    (h : clientPrefaceBytes ++ headFrame fs <+: clientPrefaceBytes ++ headFrame fs' ++ y) :
    fs = fs' := by
  rw [List.append_assoc, List.prefix_append_right_inj] at h
  exact headerBlock_prefix_inj hok hok' h

/-- **A data frame is determined by its bytes** (a message below `2 ^ 32` bytes). -/
theorem dataFrame_prefix_inj {bs bs' : List w8} {y : List w8} (h : bs.length < 2 ^ 32)
    (h' : bs'.length < 2 ^ 32) (hp : dataFrame bs <+: dataFrame bs' ++ y) : bs = bs' := by
  obtain ⟨z, hz⟩ := hp
  simp only [dataFrame, grpcMsgHdr, List.cons_append, List.cons.injEq, true_and,
    List.append_assoc] at hz
  obtain ⟨hl, hz⟩ := be32_append_inj h h' hz
  exact (List.append_inj hz hl).1

/-- What `appendData` appends, with the header of the message `bs` and `bs` itself, is
`dataFrame bs`. -/
theorem appendData_dataFrame (vs bs : List w8) :
    vs ++ frameData :: (grpcMsgHdr bs ++ bs) = vs ++ dataFrame bs := by
  simp [dataFrame]

theorem dataFrame_length (bs : List w8) : (dataFrame bs).length = 6 + bs.length := by
  simp [dataFrame, grpcMsgHdr]; omega

/-! ### What `appendHeaderBlock`'s loops build (its proof's invariants) -/

/-- The block length's sum over the first `n` fields. -/
def hbLenPre (fs : List (GoString × GoString)) (n : Nat) : Nat :=
  ((fs.take n).map fun f => 8 + f.1.length + f.2.length).sum

/-- The bytes of the first `n` fields. -/
def hbBytesPre (fs : List (GoString × GoString)) (n : Nat) : List w8 :=
  ((fs.take n).map fieldBytes).flatten

theorem hbLenPre_succ (fs : List (GoString × GoString)) (n : Nat) (h : n < fs.length) :
    hbLenPre fs (n + 1) = hbLenPre fs n + (8 + fs[n].1.length + fs[n].2.length) := by
  unfold hbLenPre
  rw [List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some, List.map_append]
  simp

theorem hbBytesPre_succ (fs : List (GoString × GoString)) (n : Nat) (h : n < fs.length) :
    hbBytesPre fs (n + 1) = hbBytesPre fs n ++ fieldBytes fs[n] := by
  unfold hbBytesPre
  rw [List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some, List.map_append]
  simp

/-- The sum of `8 + …` is at most the list's size (`32 + …`). -/
theorem hbLenPre_le (fs : List (GoString × GoString)) (n : Nat) :
    hbLenPre fs n ≤ (fs.map fun f => 32 + f.1.length + f.2.length).sum := by
  unfold hbLenPre
  induction fs generalizing n with
  | nil => simp
  | cons a fs ih =>
    cases n with
    | zero => simp
    | succ n =>
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
      have := ih n; omega

theorem hbLen_full (fs : List (GoString × GoString)) :
    hbLenPre fs fs.length = (fs.map fun f => 8 + f.1.length + f.2.length).sum := by
  simp [hbLenPre]

theorem hbBytes_full (fs : List (GoString × GoString)) :
    hbBytesPre fs fs.length = (fs.map fieldBytes).flatten := by
  simp [hbBytesPre]

/-- A list within the limit has at most `maxHeaderBlock / 32` fields. -/
theorem listOk_length (fs : List (GoString × GoString)) (h : headerListOk fs) :
    32 * fs.length ≤ maxHeaderBlock := by
  unfold headerListOk at h
  have : 32 * fs.length ≤ (fs.map fun f => 32 + f.1.length + f.2.length).sum := by
    clear h
    induction fs with
    | nil => simp
    | cons a fs ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
  omega

/-- Each field of a list within the limit is within it. -/
theorem listOk_field (fs : List (GoString × GoString)) (h : headerListOk fs) (n : Nat)
    (hn : n < fs.length) : 32 + fs[n].1.length + fs[n].2.length ≤ maxHeaderBlock := by
  unfold headerListOk at h
  have : 32 + fs[n].1.length + fs[n].2.length ≤
      (fs.map fun f => 32 + f.1.length + f.2.length).sum := by
    clear h
    induction fs generalizing n with
    | nil => simp at hn
    | cons a fs ih =>
      cases n with
      | zero => simp
      | succ n =>
        simp only [List.map_cons, List.sum_cons, List.getElem_cons_succ]
        have := ih n (by simpa using hn); omega
  omega

/-! ## The service table -/

section svc
variable [GooseExts]
variable {GF : BundledGFunctors}

/-- **A message type's wire part** (no heap): its Go type, its model (countable: a call's queues are ghost lists of models), and its stored form (the tree `storeInto ty` writes for a
message of model `m`; its bytes are any `protoEncodes ty (tree m)` relates it to, O7). -/
structure ProtoWire where
  ty : go.GoType
  M : Type
  tree : M → VTree
  cnt : Pos.Countable M := by infer_instance
  /-- The model's encodings, if stated (`ProtoMsg.enc`). -/
  enc : Option (M → List w8 → Prop) := none

attribute [instance] ProtoWire.cnt

/-- **A message type's wire part** (no heap: its Go type, its model, its stored form, its encodings). -/
abbrev ProtoMsg.wire {GF : BundledGFunctors} (T : ProtoMsg GF) : ProtoWire :=
  ⟨T.ty, T.M, T.tree, T.cnt, T.enc⟩

/-- **A unary method of a service**: its messages' wire parts, its spec (no heap), and whether it
never refuses (`nr`): every run of a flagged entry's handler, through the server's interceptors,
returns `nil` or an error whose description is none of `refusalDescs` (`grpcServesEnt`), and a
client of addresses whose entries are all flagged gets no refusal (`grpcInvokerOk`). -/
structure GrpcEntry (GF : BundledGFunctors) [GooseExts] where
  Wq : ProtoWire
  Wp : ProtoWire
  spec : GrpcMd → Wq.M → (Wp.M → IProp GF) → (GoString → IProp GF) → IProp GF
  nr : Bool

/-- **A streaming method of a service** (no heap): its messages' wire
parts, the client's content `up i m` of its `i`-th request, the server's content `dn md γ j m` of its
`j`-th response at the metadata `md` the stream `γ` was dispatched with, and what a client learns of a
stream (`spec md γ Dn`, persistent where it is held). -/
structure GrpcStreamEntry (GF : BundledGFunctors) [GooseExts] where
  Wq : ProtoWire
  Wp : ProtoWire
  up : Nat → Wq.M → IProp GF
  dn : GrpcMd → StreamNames → Nat → Wp.M → IProp GF
  spec : GrpcMd → StreamNames → (Nat → Wp.M → IProp GF) → IProp GF

/-- **An entry of a service table**: a unary method or a streaming one (`notes/phase7-endstate.md`
§1.5 item 6: `GrpcMethod` is the start's list element). -/
inductive GrpcSvcEntry (GF : BundledGFunctors) [GooseExts] where
  | unary (e : GrpcEntry GF)
  | stream (e : GrpcStreamEntry GF)
  /-- Opt-in server streaming. The whole intercepted run certifies the
  response list when it commits to an OK status. -/
  | streamEnd (e : GrpcStreamEntry GF) (finish : StreamNames → List e.Wp.M → IProp GF)

/-- **A service table**: the methods by full name (`"/etcdserverpb.KV/Put"`), unary and streaming
(since phase 7, SW1). -/
abbrev GrpcSvc (GF : BundledGFunctors) [GooseExts] := GoString → Option (GrpcSvcEntry GF)

/-- **What a dialer writes on a connection to an address serving `Svc`, as the S2 interface states
it** (opaque until S2 proves `ClientConn.Invoke` and `Server.Serve` over the model; then `grpcCliP
Svc` takes its place): the bytes grpc's own transport writes. Opaque so that no program but grpc's
transport writes a call on such a connection. Trusted text, with two laws (`InvGrpcDialOk.lean`):
`grpcCliPI_preface` (it admits HTTP/2's client preface, so any program may write a prefix of it) and
`grpcCliPI_first` (all it admits is a prefix of the preface or starts with it) (`notes/audit.md`). -/
opaque grpcCliPI (Svc : GrpcSvc GF) : Net.Proto GF := fun _ _ => iprop(True)

/-- **What an acceptor writes** (opaque, as `grpcCliPI`; intended reading `grpcSrvP Svc`). Trusted
text, with no law. -/
opaque grpcSrvPI (Svc : GrpcSvc GF) : Net.Proto GF := fun _ _ => iprop(True)

end svc

/-! ## The protocols -/

section protos
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [Gg : GooseGlobalGS hlc GF]

include Gg

attribute [local instance] GooseGlobalGS.gooseInvGS

variable [π : NetProtoGS] [σ : NetSlotGS]

/-- **The address `a` serves `Svc`** (persistent): its protocols are grpc's for `Svc`, as the S2
interface states them (the opaque `grpcCliPI`/`grpcSrvPI`, so that a program other than grpc's
transport cannot use the address's protocols: a raw dialer writing a head and no data frame, a raw
reader expecting `settingsBytes` of real HTTP/2), and the slot map exists. -/
@[no_expose] def grpcAddrAt (a : GoString) (Svc : GrpcSvc GF) : IProp GF :=
  iprop(addrProto (Gg := Gg) a (grpcCliPI Svc) (grpcSrvPI Svc) ∗ depSlotsCtx (Gg := Gg))

/-- **The method `name` at `a` meets `Spec`** (persistent, no heap): the table `a` serves has an
entry for `name` at the wire parts `Wq`, `Wp`, and a caller of `Spec` meets that entry's spec after an
update. -/
@[no_expose] def grpcSvcAt (a name : GoString) (Wq Wp : ProtoWire)
    (Spec : GrpcMd → Wq.M → (Wp.M → IProp GF) → (GoString → IProp GF) → IProp GF) : IProp GF :=
  iprop(∃ (Svc : GrpcSvc GF) (Spec₀ : GrpcMd → Wq.M → (Wp.M → IProp GF) →
      (GoString → IProp GF) → IProp GF) (nr : Bool),
    grpcAddrAt (Gg := Gg) a Svc ∗ ⌜Svc name = some (.unary ⟨Wq, Wp, Spec₀, nr⟩)⌝ ∗
    □ ∀ md m Φ Ψe, Spec md m Φ Ψe ==∗ Spec₀ md m Φ Ψe)

/-- **The unary method `name` at `a` never refuses** (persistent, no heap): the table `a` serves has
a unary entry for `name` that is flagged (`GrpcEntry.nr`). -/
@[no_expose] def grpcSvcNRAt (a name : GoString) : IProp GF :=
  iprop(∃ (Svc : GrpcSvc GF) (e : GrpcEntry GF),
    grpcAddrAt (Gg := Gg) a Svc ∗ ⌜Svc name = some (.unary e) ∧ e.nr = true⌝)

/-- **The streaming method `name` at `a` meets `Up` and `Spec`** (persistent, no heap): the table `a`
serves has a stream entry for `name` at the wire parts `Wq`, `Wp`, whose
specification holds of every stream at its own content (`spec₀ md γ (dn₀ md γ)`), whose request
content a client of `Up` meets after an update, and whose specification gives `Spec`. -/
@[no_expose] def grpcStreamSvcAt (a name : GoString) (Wq Wp : ProtoWire) (Up : Nat → Wq.M → IProp GF)
    (Spec : GrpcMd → StreamNames → (Nat → Wp.M → IProp GF) → IProp GF) : IProp GF :=
  iprop(∃ (Svc : GrpcSvc GF) (up₀ : Nat → Wq.M → IProp GF)
      (dn₀ : GrpcMd → StreamNames → Nat → Wp.M → IProp GF)
      (spec₀ : GrpcMd → StreamNames → (Nat → Wp.M → IProp GF) → IProp GF),
    grpcAddrAt (Gg := Gg) a Svc ∗ ⌜Svc name = some (.stream ⟨Wq, Wp, up₀, dn₀, spec₀⟩)⌝ ∗
    (□ ∀ md γ, spec₀ md γ (dn₀ md γ)) ∗
    (□ ∀ i m, Up i m ==∗ up₀ i m) ∗ (□ ∀ md γ Dn, spec₀ md γ Dn -∗ Spec md γ Dn))

/-- The completion is part of the table entry. Ordinary streams cannot
satisfy this registration by weakening their message specification. -/
@[no_expose] def grpcStreamEndSvcAt (a name : GoString) (Wq Wp : ProtoWire) (Up : Nat → Wq.M → IProp GF)
    (Spec : GrpcMd → StreamNames → (Nat → Wp.M → IProp GF) → IProp GF)
    (finish : StreamNames → List Wp.M → IProp GF) : IProp GF :=
  iprop(∃ (Svc : GrpcSvc GF) (up₀ : Nat → Wq.M → IProp GF)
      (dn₀ : GrpcMd → StreamNames → Nat → Wp.M → IProp GF)
      (spec₀ : GrpcMd → StreamNames → (Nat → Wp.M → IProp GF) → IProp GF),
    grpcAddrAt (Gg := Gg) a Svc ∗ ⌜Svc name = some (.streamEnd ⟨Wq, Wp, up₀, dn₀, spec₀⟩ finish)⌝ ∗
    (□ ∀ md γ, spec₀ md γ (dn₀ md γ)) ∗
    (□ ∀ i m, Up i m ==∗ up₀ i m) ∗ (□ ∀ md γ Dn, spec₀ md γ Dn -∗ Spec md γ Dn))

/-- **Every address a listener at `la` takes serves `Svc`** (persistent; D21, the wildcard form of
`grpcAddrAt`, quepaxa-plain plan §9 axiom 10, 2026-12-01): the protocols of every valid address `la`
takes (`lisAccepts`: `la` itself if it is valid, every valid address with its port if it is a
wildcard `":p"`, `"0.0.0.0:p"`, `"[::]:p"`) are grpc's for `Svc` (`lisProto`), the right to listen at
`la` is in an invariant, and the slot map exists. What a server listening at a wildcard serves
(`grpcServeTok`'s wildcard form); each address it takes serves `Svc` as `grpcAddrAt` says
(`grpcLisAt_addr`), so its dialers are those of a specific address. -/
@[no_expose] def grpcLisAt (la : GoString) (Svc : GrpcSvc GF) : IProp GF :=
  iprop(lisProto (Gg := Gg) la (grpcCliPI Svc) (grpcSrvPI Svc) ∗ depSlotsCtx (Gg := Gg))

instance grpcAddrAt_persistent a Svc : Persistent (grpcAddrAt (Gg := Gg) a Svc) := by
  unfold grpcAddrAt; infer_instance
instance grpcLisAt_persistent la Svc : Persistent (grpcLisAt (Gg := Gg) la Svc) := by
  unfold grpcLisAt; infer_instance
instance grpcSvcAt_persistent a name Wq Wp Spec :
    Persistent (grpcSvcAt (Gg := Gg) a name Wq Wp Spec) := by
  unfold grpcSvcAt; infer_instance
instance grpcSvcNRAt_persistent a name : Persistent (grpcSvcNRAt (Gg := Gg) a name) := by
  unfold grpcSvcNRAt; infer_instance
instance grpcStreamSvcAt_persistent a name Wq Wp Up Spec :
    Persistent (grpcStreamSvcAt (Gg := Gg) a name Wq Wp Up Spec) := by
  unfold grpcStreamSvcAt; infer_instance

instance grpcStreamEndSvcAt_persistent a name Wq Wp Up Spec finish :
    Persistent (grpcStreamEndSvcAt (Gg := Gg) a name Wq Wp Up Spec finish) := by
  unfold grpcStreamEndSvcAt; infer_instance

end protos

/-! ## The laws -/

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF]

include Gg

attribute [local instance] GooseGlobalGS.gooseInvGS

variable [π : NetProtoGS] [σ : NetSlotGS]

/-- **The start law**: an unset address is set to serve `Svc` (`addr_set_proto`). -/
theorem grpc_addr_set (E : CoPset) (a : GoString) (Svc : GrpcSvc GF) :
    ⊢ regCtx (Gg := Gg) -∗ depSlotsCtx (Gg := Gg) -∗ addrUnset (Gg := Gg) a ={E}=∗
      grpcAddrAt (Gg := Gg) a Svc := by
  iintro #Hreg #Hs Hu
  imod addr_set_proto E a (grpcCliPI Svc) (grpcSrvPI Svc) $$ Hreg Hu with #Hp
  imodintro
  unfold grpcAddrAt
  iframe Hp Hs

/-- **The start law, from the listening token's invariant**: an address whose pending set is empty
and whose listening token is in an invariant (`lisTokInv`: what `net.Listen` left, `netAddrLeft`) is
set to serve `Svc` (`addr_set_proto_tok`). -/
theorem grpc_addr_set_tok (E : CoPset) (a : GoString) (Svc : GrpcSvc GF) :
    ⊢ regCtx (Gg := Gg) -∗ depSlotsCtx (Gg := Gg) -∗ netPend NG a ∅ -∗ addrTok a -∗ lisTokInv a ={E}=∗
      grpcAddrAt (Gg := Gg) a Svc := by
  iintro #Hreg #Hs Hp #Ht #Htok
  imod addr_set_proto_tok E a (grpcCliPI Svc) (grpcSrvPI Svc) $$ Hreg Hp Ht Htok with #Hpr
  imodintro
  unfold grpcAddrAt
  iframe Hpr Hs

/-- **The start law at a wildcard** (D21): the addresses a listener at `la` (a valid address or a
wildcard) takes, unset, are set to serve `Svc`, all of them (`lis_set_proto`). -/
theorem grpc_lis_set (E : CoPset) (la : GoString) (Svc : GrpcSvc GF) (h : listenOk la = true) :
    ⊢ regCtx (Gg := Gg) -∗ depSlotsCtx (Gg := Gg) -∗ lisUnset (Gg := Gg) la ={E}=∗
      grpcLisAt (Gg := Gg) la Svc := by
  iintro #Hreg #Hs Hu
  imod lis_set_proto E la (grpcCliPI Svc) (grpcSrvPI Svc) h $$ Hreg Hu with #Hp
  imodintro
  unfold grpcLisAt
  iframe Hp Hs

/-- An address a listener at `la` takes serves what `la` serves (`lisProto_addr`). -/
theorem grpcLisAt_addr (la a : GoString) (Svc : GrpcSvc GF) (hok : addrOk a = true)
    (hacc : lisAccepts la a) : grpcLisAt (Gg := Gg) la Svc ⊢ grpcAddrAt (Gg := Gg) a Svc := by
  unfold grpcLisAt grpcAddrAt
  iintro ⟨#Hp, #Hs⟩
  iframe Hs
  iapply lisProto_addr la a _ _ hok hacc $$ Hp

/-- `la` is a valid address or a wildcard (`listenOk`), from what it serves. -/
theorem grpcLisAt_ok (la : GoString) (Svc : GrpcSvc GF) :
    grpcLisAt (Gg := Gg) la Svc ⊢ ⌜listenOk la = true⌝ := by
  unfold grpcLisAt
  iintro ⟨#Hp, -⟩
  iapply lisProto_ok $$ Hp

/-- The slot map, from a wildcard serving a table. -/
theorem grpcLisAt_slots (la : GoString) (Svc : GrpcSvc GF) :
    grpcLisAt (Gg := Gg) la Svc ⊢ depSlotsCtx (Gg := Gg) := by
  unfold grpcLisAt
  iintro ⟨-, $⟩

/-- `Listen` at a wildcard serving a table (`net.Listen.spec` of the part `Net/`, its update): the
right to listen at `la`, given at the step and put back (`listen_lis_au`). -/
theorem grpc_listen_lis_au (la : GoString) (Svc : GrpcSvc GF) :
    grpcLisAt (Gg := Gg) la Svc ⊢
      |={⊤,∅}=> lisToks NG la ∗ (lisToks NG la ={∅,⊤}=∗ True) := by
  unfold grpcLisAt
  iintro ⟨#Hp, -⟩
  iapply Net.listen_lis_au $$ Hp

/-- The net library's registry, from an address serving a table. -/
theorem grpcAddrAt_regCtx (a : GoString) (Svc : GrpcSvc GF) :
    grpcAddrAt (Gg := Gg) a Svc ⊢ regCtx (Gg := Gg) := by
  unfold grpcAddrAt
  iintro ⟨#Hp, -⟩
  iapply addrProto_regCtx $$ Hp

/-- The slot map, from an address serving a table. -/
theorem grpcAddrAt_slots (a : GoString) (Svc : GrpcSvc GF) :
    grpcAddrAt (Gg := Gg) a Svc ⊢ depSlotsCtx (Gg := Gg) := by
  unfold grpcAddrAt
  iintro ⟨-, $⟩

/-- **An address serving a table has its net protocols set** (persistent), at protocols left unnamed: a
server's own `net.Listen` at its address (`net.Listen.specProto`; `etcdstart.Serve.specAt`, #84 part 2 step C).
Existential so that grpc's opaque `grpcCliPI`/`grpcSrvPI` stay unnamed outside this module: what a holder can do
with the protocols is only what `addrProto` at unknown protocols allows (listen, with the token lent and
returned). -/
theorem grpcAddrAt_proto (a : GoString) (Svc : GrpcSvc GF) :
    grpcAddrAt (Gg := Gg) a Svc ⊢ ∃ P P' : Net.Proto GF, addrProto (Gg := Gg) a P P' := by
  unfold grpcAddrAt
  iintro ⟨#Hp, -⟩
  iexists grpcCliPI Svc, grpcSrvPI Svc
  iexact Hp

/-- `Listen` of an address serving a table (a member's own `net.Listen`, `net.Listen.spec`'s
update): its listening token, given at the step and put back (`listen_au`). -/
theorem grpc_listen_au (a : GoString) (Svc : GrpcSvc GF) :
    grpcAddrAt (Gg := Gg) a Svc ⊢ |={⊤,∅}=> netLisTok NG a ∗ (netLisTok NG a ={∅,⊤}=∗ True) := by
  unfold grpcAddrAt
  iintro ⟨#Hp, -⟩
  iapply Net.listen_au $$ Hp

/-- An entry of the table `a` serves is a registration of its method. -/
theorem grpcSvcAt_of_addr (a name : GoString) (Svc : GrpcSvc GF) (e : GrpcEntry GF)
    (h : Svc name = some (.unary e)) :
    grpcAddrAt (Gg := Gg) a Svc ⊢ grpcSvcAt (Gg := Gg) a name e.Wq e.Wp e.spec := by
  iintro #Ha
  unfold grpcSvcAt
  iexists Svc, e.spec, e.nr
  iframe Ha
  isplitl []
  · ipureintro; rw [h]
  · imodintro
    iintro %md %m %Φ %Ψe HS
    imodintro
    iexact HS

/-- A flagged unary entry of the table `a` serves is a no-refusal registration of its method. -/
theorem grpcSvcNRAt_of_addr (a name : GoString) (Svc : GrpcSvc GF) (e : GrpcEntry GF)
    (h : Svc name = some (.unary e)) (hnr : e.nr = true) :
    grpcAddrAt (Gg := Gg) a Svc ⊢ grpcSvcNRAt (Gg := Gg) a name := by
  iintro #Ha
  unfold grpcSvcNRAt
  iexists Svc, e
  iframe Ha
  ipureintro; exact ⟨h, hnr⟩

/-- A registration holds of any spec whose callers meet it after an update. -/
theorem grpcSvcAt_mono_upd (a name : GoString) (Wq Wp : ProtoWire)
    (Spec Spec' : GrpcMd → Wq.M → (Wp.M → IProp GF) → (GoString → IProp GF) → IProp GF) :
    ⊢ (□ ∀ md m Φ Ψe, Spec' md m Φ Ψe ==∗ Spec md m Φ Ψe) -∗
      grpcSvcAt (Gg := Gg) a name Wq Wp Spec -∗ grpcSvcAt (Gg := Gg) a name Wq Wp Spec' := by
  iintro #Hw #Ha
  unfold grpcSvcAt
  icases Ha with ⟨%Svc, %Spec₀, %nr, #Haddr, %hS, #H0⟩
  iexists Svc, Spec₀, nr
  iframe Haddr
  isplitl []
  · ipureintro; exact hS
  · imodintro
    iintro %md %m %Φ %Ψe HS
    imod Hw $$ HS with HS
    iapply H0 $$ HS

/-- A stream entry of the table `a` serves, whose specification holds of every stream at its own
content, is a registration of its method. -/
theorem grpcStreamSvcAt_of_addr (a name : GoString) (Svc : GrpcSvc GF) (Wq Wp : ProtoWire)
    (up : Nat → Wq.M → IProp GF) (dn : GrpcMd → StreamNames → Nat → Wp.M → IProp GF)
    (spec : GrpcMd → StreamNames → (Nat → Wp.M → IProp GF) → IProp GF)
    (h : Svc name = some (.stream ⟨Wq, Wp, up, dn, spec⟩)) :
    grpcAddrAt (Gg := Gg) a Svc ∗ (□ ∀ md γ, spec md γ (dn md γ)) ⊢
      grpcStreamSvcAt (Gg := Gg) a name Wq Wp up spec := by
  iintro ⟨#Ha, #Hs⟩
  unfold grpcStreamSvcAt
  iexists Svc, up, dn, spec
  iframe Ha Hs
  isplitl []
  · ipureintro; exact h
  isplitl []
  · imodintro
    iintro %i %m HU
    imodintro
    iexact HU
  · imodintro
    iintro %md %γ %Dn HS
    iexact HS

theorem grpcStreamEndSvcAt_of_addr (a name : GoString) (Svc : GrpcSvc GF) (Wq Wp : ProtoWire)
    (up : Nat → Wq.M → IProp GF) (dn : GrpcMd → StreamNames → Nat → Wp.M → IProp GF)
    (spec : GrpcMd → StreamNames → (Nat → Wp.M → IProp GF) → IProp GF)
    (finish : StreamNames → List Wp.M → IProp GF)
    (h : Svc name = some (.streamEnd ⟨Wq, Wp, up, dn, spec⟩ finish)) :
    grpcAddrAt (Gg := Gg) a Svc ∗ (□ ∀ md γ, spec md γ (dn md γ)) ⊢
      grpcStreamEndSvcAt (Gg := Gg) a name Wq Wp up spec finish := by
  iintro ⟨#Ha, #Hs⟩
  unfold grpcStreamEndSvcAt
  iexists Svc, up, dn, spec
  iframe Ha Hs
  isplitl []
  · ipureintro; exact h
  isplitl []
  · imodintro
    iintro %i %m HU
    imodintro
    iexact HU
  · imodintro
    iintro %md %γ %Dn HS
    iexact HS

/-- A stream registration holds of any content whose clients meet it after an update, and of any
weaker specification. -/
theorem grpcStreamSvcAt_mono (a name : GoString) (Wq Wp : ProtoWire)
    (Up Up' : Nat → Wq.M → IProp GF)
    (Spec Spec' : GrpcMd → StreamNames → (Nat → Wp.M → IProp GF) → IProp GF) :
    ⊢ (□ ∀ i m, Up' i m ==∗ Up i m) -∗ (□ ∀ md γ Dn, Spec md γ Dn -∗ Spec' md γ Dn) -∗
      grpcStreamSvcAt (Gg := Gg) a name Wq Wp Up Spec -∗
      grpcStreamSvcAt (Gg := Gg) a name Wq Wp Up' Spec' := by
  iintro #Hu #Hw #Ha
  unfold grpcStreamSvcAt
  icases Ha with ⟨%Svc, %up₀, %dn₀, %spec₀, #Haddr, %hS, #Hs, #Hu0, #Hw0⟩
  iexists Svc, up₀, dn₀, spec₀
  iframe Haddr Hs
  isplitl []
  · ipureintro; exact hS
  isplitl []
  · imodintro
    iintro %i %m HU
    imod Hu $$ HU with HU
    iapply Hu0 $$ HU
  · imodintro
    iintro %md %γ %Dn HS
    iapply Hw $$ [HS]
    iapply Hw0 $$ HS

end laws

end EtcdGrove
end Perennial
