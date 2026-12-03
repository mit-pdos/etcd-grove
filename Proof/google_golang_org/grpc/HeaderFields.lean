/-
**The pure vocabulary of `createHeaderFields`' callees** (phase 7 S2 core, 2026-11-23,
`notes/phase7-plan.md` §0a): what the grpc model's `isReservedHeader`, grpc's `grpcutil.ContentType`,
`internal/metadata.ValidatePair` and `internal/status.IsRestrictedControlPlaneCode` compute, as pure
functions of their arguments. Lean-first.
-/
module

public import Proof.google_golang_org.grpc.InvGrpcWire
public import Perennial.Proof.internal.strconv.FormatBasics
public import Perennial.Proof.internal.strconv.ParseUintBasics
public import Perennial.Proof.fmt.Base
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace grpcHdr

/-- The keys `isReservedHeader` lists (`model_http_util.go`, grpc-go's `http_util.go`). -/
def reservedHdrs : List GoString :=
  [go!"content-type", go!"user-agent", go!"grpc-message-type", go!"grpc-encoding",
    go!"grpc-message", go!"grpc-status", go!"grpc-timeout", go!"te"]

/-- **`isReservedHeader(h)`**: a pseudo-header (first byte `:`) or one of `reservedHdrs`. -/
def reservedHdr (h : GoString) : Prop := h.head? = some (W8 58) ∨ h ∈ reservedHdrs

instance (h : GoString) : Decidable (reservedHdr h) := by unfold reservedHdr; infer_instance

/-- **`grpcutil.ContentType(sub)`**: `application/grpc`, with `+sub` for a non-empty subtype. -/
def contentTypeOf (sub : GoString) : GoString :=
  if sub = [] then go!"application/grpc" else go!"application/grpc" ++ go!"+" ++ sub

/-- A key byte `ValidateKey` accepts: `[0-9a-z_.-]`. -/
def keyByteOk (b : w8) : Prop :=
  (W8 97 ≤ b ∧ b ≤ W8 122) ∨ (W8 48 ≤ b ∧ b ≤ W8 57) ∨ b = W8 46 ∨ b = W8 45 ∨ b = W8 95

instance (b : w8) : Decidable (keyByteOk b) := by unfold keyByteOk; infer_instance

/-- **`ValidateKey(k)` returns `nil`**: a non-empty key that is a pseudo-header (first byte `:`, not
checked further) or whose bytes are all `keyByteOk`. -/
def keyOk (k : GoString) : Prop :=
  k ≠ [] ∧ (k.head? = some (W8 58) ∨ ∀ b ∈ k, keyByteOk b)

/-- A printable ASCII byte (`hasNotPrintable`'s complement): `0x20`-`0x7E`. -/
def printable (b : w8) : Prop := W8 32 ≤ b ∧ b ≤ W8 126

instance (b : w8) : Decidable (printable b) := by unfold printable; infer_instance

/-- `keyByteOk` on the byte's value. -/
theorem keyByteOk_iff (b : w8) : keyByteOk b ↔
    (97 ≤ uint.Z b ∧ uint.Z b ≤ 122) ∨ (48 ≤ uint.Z b ∧ uint.Z b ≤ 57) ∨ uint.Z b = 46 ∨
      uint.Z b = 45 ∨ uint.Z b = 95 := by
  unfold keyByteOk
  simp only [BitVec.le_def]
  constructor <;> intro h <;> word

/-- `printable` on the byte's value. -/
theorem printable_iff (b : w8) : printable b ↔ 32 ≤ uint.Z b ∧ uint.Z b ≤ 126 := by
  unfold printable
  simp only [BitVec.le_def]
  constructor <;> intro h <;> word

/-- **`ValidatePair(k, vs...)` returns `nil`**: the key is `keyOk`, and it ends in `-bin` or every
value's bytes are printable. -/
def pairOk (k : GoString) (vs : List GoString) : Prop :=
  keyOk k ∧ (go!"-bin" <:+ k ∨ ∀ v ∈ vs, ∀ b ∈ v, printable b)

/-- The codes gRFC A54 restricts to the control plane (`IsRestrictedControlPlaneCode`):
`InvalidArgument`, `NotFound`, `AlreadyExists`, `FailedPrecondition`, `Aborted`, `OutOfRange`,
`DataLoss`. -/
def restrictedCodes : List w32 := [W32 3, W32 5, W32 6, W32 9, W32 10, W32 11, W32 15]

/-- **The model's `encodeMetadataHeader(k, v)`**: a `-bin` key's value base64-encoded without
padding (`b64Raw`), any other value as it is. -/
def encMdHdr (k v : GoString) : GoString := if go!"-bin" <:+ k then b64Raw v else v

/-- **`grpcutil.div(d, r)`**: `d / r` rounded up when the remainder is positive (Go's truncating
`/` and `%` on `int64`, `BitVec.sdiv`/`srem`). -/
def durDiv (d r : w64) : w64 :=
  if 0 < sint.Z (BitVec.srem d r) then BitVec.sdiv d r + W64 1 else BitVec.sdiv d r

/-- The `grpc-timeout` value in one unit: `strconv.FormatInt(div(t, r), 10)` and the unit's letter. -/
def encDurUnit (t r : w64) (u : GoString) : GoString :=
  _root_.Perennial.internal.strconv.fmtInt (durDiv t r) (W64 10) ++ u

/-- `grpcutil.EncodeDuration`'s bound on the number (`maxTimeoutValue`, eight digits). -/
def maxTimeoutValue : Int := 99999999

/-- **`grpcutil.EncodeDuration(t)`**: `0n` for a non-positive duration, else the duration in the
finest unit (`n`, `u`, `m`, `S`, `M`, then `H`) whose rounded-up count is at most
`maxTimeoutValue` (hours unconditionally). -/
def encodeDurationOf (t : w64) : GoString :=
  if sint.Z t ≤ 0 then go!"0n"
  else if sint.Z (durDiv t (W64 1)) ≤ maxTimeoutValue then encDurUnit t (W64 1) go!"n"
  else if sint.Z (durDiv t (W64 1000)) ≤ maxTimeoutValue then encDurUnit t (W64 1000) go!"u"
  else if sint.Z (durDiv t (W64 1000000)) ≤ maxTimeoutValue then
    encDurUnit t (W64 1000000) go!"m"
  else if sint.Z (durDiv t (W64 1000000000)) ≤ maxTimeoutValue then
    encDurUnit t (W64 1000000000) go!"S"
  else if sint.Z (durDiv t (W64 60000000000)) ≤ maxTimeoutValue then
    encDurUnit t (W64 60000000000) go!"M"
  else encDurUnit t (W64 3600000000000) go!"H"

/-! ### The server's reading of a head (`operateHeaders`' callees, #81 group S, 2026-12-03) -/

/-- The reserved keys `isWhitelistedHeader` lets into the server's metadata. -/
def whitelistedHdrs : List GoString := [go!":authority", go!"user-agent"]

/-- **`timeoutUnitToDuration(u)`**: the duration, in nanoseconds, of a `grpc-timeout` unit byte
(`H` hour, `M` minute, `S` second, `m` millisecond, `u` microsecond, `n` nanosecond); `none` for
any other byte. -/
def timeoutUnitDur (u : w8) : Option w64 :=
  if u = W8 72 then some (W64 3600000000000)
  else if u = W8 77 then some (W64 60000000000)
  else if u = W8 83 then some (W64 1000000000)
  else if u = W8 109 then some (W64 1000000)
  else if u = W8 117 then some (W64 1000)
  else if u = W8 110 then some (W64 1)
  else none

/-- **`decodeTimeout(s)`**: a `grpc-timeout` value of 2 to 9 bytes, decimal digits (`ParseUint`'s,
base 10) followed by a unit byte, as a `time.Duration`: the number times the unit (Go's `int64`
product), clamped to `math.MaxInt64` for more than `MaxInt64 / time.Hour` hours; `none` (an error)
otherwise. -/
def timeoutOf (s : GoString) : Option w64 :=
  if s.length < 2 ∨ 9 < s.length then none
  else
    match timeoutUnitDur (s.getLastD (W8 0)), internal.strconv.parseUint (s.take (s.length - 1)) 10 64 with
    | some d, .ok t =>
      some (if d = W64 3600000000000 ∧ 2562047 < t then W64 9223372036854775807 else d * W64 t)
    | _, _ => none

/-- **`decodeBinHeader(v)`** (#81 group S, 2026-12-03): a `-bin` header's value decoded as base64, by
`StdEncoding` when its length is a multiple of four (padded, or needing none), else by
`RawStdEncoding` (without padding); newlines skipped (`dropNL`); `none` (an error) when it is not
base64 text. -/
def binHdrDec (v : GoString) : Option (List w8) :=
  if v.length % 4 = 0 then _root_.Perennial.encoding.base64.stdDec v
  else _root_.Perennial.encoding.base64.rawStdDec v

/-- **`decodeMetadataHeader(k, v)`** (#81 group S, 2026-12-03): a `-bin` key's value decoded
(`binHdrDec`), any other value as it is; `none` (an error) when a `-bin` value does not decode. -/
def mdHdrDec (k v : GoString) : Option GoString := if go!"-bin" <:+ k then binHdrDec v else some v

/-- A byte `encodeGrpcMessage` writes as it is: printable ASCII (`' '` to `'~'`) other than `%`. -/
def msgByteOk (b : w8) : Prop := printable b ∧ b ≠ W8 37

instance (b : w8) : Decidable (msgByteOk b) := by unfold msgByteOk printable; infer_instance

/-- **One byte of a `grpc-message` value** (#81 group S, 2026-12-03): a `msgByteOk` byte as it is,
any other `%` and its two upper-case hexadecimal digits (`fmt.Fprintf(&sb, "%%%02X", b)`). -/
def pctByte (b : w8) : GoString :=
  if msgByteOk b then [b] else W8 37 :: _root_.Perennial.fmt.bytesHex true [b]

/-- The runes of `s` as `utf8.DecodeRuneInString` reads them one after the other (`go.decodeRune`:
an invalid byte is U+FFFD, of width 1), each encoded back in UTF-8 (`string(r)`, `go.runeString`):
`s` with each byte that starts no valid UTF-8 sequence replaced by U+FFFD's three bytes. `fuel`
bounds the runes read (`s.length` is enough: `utf8Fix`). -/
def utf8FixN : Nat → GoString → GoString
  | 0, _ => []
  | n + 1, s => if s = [] then [] else
      go.runeString (sint.Z (go.decodeRune s 0).1) ++ utf8FixN n (s.drop (go.decodeRune s 0).2)

/-- `s` with its invalid UTF-8 replaced by U+FFFD (`utf8FixN`, with enough fuel). -/
def utf8Fix (s : GoString) : GoString := utf8FixN s.length s

/-- **`encodeGrpcMessage(msg)`** (#81 group S, 2026-12-03; grpc-go's `http_util.go`): the
`grpc-message` value of a status message: `msg` with its invalid UTF-8 replaced by U+FFFD
(`utf8Fix`), then each byte percent-encoded (`%XX`, upper-case) unless printable ASCII other than
`%` (`pctByte`). A `msg` all of whose bytes are kept comes back as it is (the fast path). -/
def grpcMsgEnc (msg : GoString) : GoString := (utf8Fix msg).flatMap pctByte

end grpcHdr
end EtcdGrove
end Perennial
