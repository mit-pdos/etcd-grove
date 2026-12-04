/-
Lean-first (no Rocq counterpart).

The package initialization instance of the standard library's `encoding/base64` (Perennial does
not translate it; the k8s-apiserver project's `Code/encoding/base64.toml` translates the types and,
with their bodies, what the initializer and `EncodeToString` run), and the one thing the proofs read of it: `StdEncoding`
(`base64.go`, `NewEncoding(encodeStd)`) holds a fixed `*Encoding` whose `EncodeToString` returns
the standard base64 encoding `stdEnc` of its argument's bytes (the auth plan's E2x, 2026-10-26:
`EtcdServer.UserAdd` and `UserChangePassword` put a password's hash in their request
`base64.StdEncoding.EncodeToString`-encoded). Stated as the method call's own WP on the loaded
pointer. Until 2026-11-20 the fact was the trust-boundary axiom `StdEncoding_init` and `stdEnc` was
opaque; now the package's initializer and `EncodeToString` are translated with their bodies
(`Code/encoding/base64.toml`) and proved (`Proof/encoding/base64/`), and `stdEnc` is base64
(`b64Enc`) over the standard alphabet. Until 2026-10-26 the instance (fact `True`) was in
`k8s_io/apiserver/pkg/storage/etcd3/Base.lean`. Restated in stage 7e-2 (`notes/k8s-7e-2-draft.md`
§5.4, attacked T15): also `RawURLEncoding` (`storage.EncodeContinue`'s continue token), whose
`EncodeToString` returns `rawUrlEnc` of its argument's bytes; the fact is the two parts,
`stdEncInit` and `rawUrlEncInit`.
-/
module

public import GeneratedProof.encoding.base64
public import Perennial.Proof.internal.byteorder.Base
public import Perennial.Proof.strconv.Base
public import Spec.fmt.ErrorOk

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace encoding.base64

open Iris Iris.BI

/-- **Base64** (RFC 4648 §4) of a byte string over the 64-symbol alphabet `alpha`: each 3-byte
group becomes the 4 symbols of its four 6-bit pieces, most significant first; a final group of 1
or 2 bytes becomes 2 or 3 symbols (its bits padded with zeros on the right), followed by 2 or 1
copies of the padding byte `pad` when there is one (`none`: no padding, `NoPadding`). -/
def b64Enc (alpha : List w8) (pad : Option w8) : List w8 → List w8
  | b0 :: b1 :: b2 :: rest =>
    alpha.getD (b0 >>> 2).toNat 0 :: alpha.getD (((b0 &&& 3) <<< 4) ||| (b1 >>> 4)).toNat 0 ::
      alpha.getD (((b1 &&& 15) <<< 2) ||| (b2 >>> 6)).toNat 0 :: alpha.getD (b2 &&& 63).toNat 0 ::
      b64Enc alpha pad rest
  | [b0, b1] =>
    [alpha.getD (b0 >>> 2).toNat 0, alpha.getD (((b0 &&& 3) <<< 4) ||| (b1 >>> 4)).toNat 0,
      alpha.getD ((b1 &&& 15) <<< 2).toNat 0] ++ pad.toList
  | [b0] => [alpha.getD (b0 >>> 2).toNat 0, alpha.getD ((b0 &&& 3) <<< 4).toNat 0] ++ pad.toList ++ pad.toList
  | [] => []

/-- `StdEncoding`'s alphabet (`base64.go`'s `NewEncoding` argument). -/
def stdAlphabet : GoString := go!"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"

/-- `URLEncoding`'s alphabet. -/
def urlAlphabet : GoString := go!"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_"

/-- **base64's standard encoding** (`StdEncoding.EncodeToString`, RFC 4648 with padding `=`) of a
byte string. (Opaque until 2026-11-20, when the package's initializer and `EncodeToString` were
proved over the real code, `Proof/encoding/base64/`.) -/
def stdEnc (d : List w8) : GoString := b64Enc stdAlphabet (some 61) d

/-- **base64's URL encoding without padding** (`RawURLEncoding.EncodeToString`) of a byte
string. -/
def rawUrlEnc (d : List w8) : GoString := b64Enc urlAlphabet none d

/-- **base64's standard encoding without padding** (`RawStdEncoding.EncodeToString`) of a byte
string (phase 7 S2 core, 2026-11-23: grpc's `encodeBinHeader`). -/
def rawStdEnc (d : List w8) : GoString := b64Enc stdAlphabet none d

end encoding.base64

namespace EtcdGrove.base64

/-- **Padded base64 text over the alphabet `α`** (RFC 4648 §4, as `StdEncoding` emits it): groups of
four symbols of `α`, the last of which may end in one or two `=` (61) after at least two symbols. -/
def b64Ok (α : List w8) : List w8 → Prop
  | [] => True
  | [a, b, c, d] => a ∈ α ∧ b ∈ α ∧ ((c ∈ α ∧ (d ∈ α ∨ d = 61)) ∨ (c = 61 ∧ d = 61))
  | a :: b :: c :: d :: e :: rest => a ∈ α ∧ b ∈ α ∧ c ∈ α ∧ d ∈ α ∧ b64Ok α (e :: rest)
  | _ => False

/-- `NewEncoding`'s `decodeMap` after `i` rounds of its loop over the alphabet `s`: the inverse
of `s`'s first `i` symbols, `0xff` elsewhere. (In `Defs.lean` until 2026-12-03.) -/
def dmAfter (s : List w8) (i : Nat) : List w8 :=
  (List.range i).foldl (fun m j => m.set (s.getD j 0).toNat (W8 (j : Int))) (List.replicate 256 (W8 255))

/-- **The 6-bit value of the symbol `x`** of the alphabet `α`: its entry in `NewEncoding(α)`'s decode
map (`dmAfter`; its index in `α`, for an alphabet without repeats). -/
def symVal (α : List w8) (x : w8) : w8 := (dmAfter α 64).getD x.toNat 0

/-- **The three bytes of a quantum** of the four 6-bit values `v0`..`v3` (`decodeQuantum`: `val :=
v0<<18 | v1<<12 | v2<<6 | v3`, then `byte(val>>16)`, `byte(val>>8)`, `byte(val)`). -/
def grpBytes (v0 v1 v2 v3 : w8) : List w8 :=
  [BitVec.ofNat 8 ((v0.toNat * 2 ^ 18 + v1.toNat * 2 ^ 12 + v2.toNat * 2 ^ 6 + v3.toNat) / 2 ^ 16),
   BitVec.ofNat 8 ((v0.toNat * 2 ^ 18 + v1.toNat * 2 ^ 12 + v2.toNat * 2 ^ 6 + v3.toNat) / 2 ^ 8),
   BitVec.ofNat 8 (v0.toNat * 2 ^ 18 + v1.toNat * 2 ^ 12 + v2.toNat * 2 ^ 6 + v3.toNat)]

/-- **Base64 decoding** (#81 group S, 2026-12-03), as a not strict `Encoding` of the alphabet `α`
decodes a text without newlines: groups of four symbols give three bytes each (`grpBytes` of their
values, `symVal`); the last group may be shorter: with padding (`padded`, `=`), two symbols and `==`
give one byte, three symbols and `=` two; without, two symbols give one byte and three two. The bits
of a short group's last symbol that no byte holds are not checked (not strict). Anything else (another
byte, a lone symbol, a missing or misplaced `=`, anything after the padding) is not decodable: `none`. -/
def b64Dec (α : List w8) (padded : Bool) : List w8 → Option (List w8)
  | a :: b :: c :: d :: rest =>
    if a ∈ α ∧ b ∈ α ∧ c ∈ α ∧ d ∈ α then
      (fun r => grpBytes (symVal α a) (symVal α b) (symVal α c) (symVal α d) ++ r) <$>
        b64Dec α padded rest
    else if padded = true ∧ a ∈ α ∧ b ∈ α ∧ c ∈ α ∧ d = 61 ∧ rest = [] then
      some ((grpBytes (symVal α a) (symVal α b) (symVal α c) 0).take 2)
    else if padded = true ∧ a ∈ α ∧ b ∈ α ∧ c = 61 ∧ d = 61 ∧ rest = [] then
      some ((grpBytes (symVal α a) (symVal α b) 0 0).take 1)
    else none
  | [a, b, c] =>
    if padded = false ∧ a ∈ α ∧ b ∈ α ∧ c ∈ α then
      some ((grpBytes (symVal α a) (symVal α b) (symVal α c) 0).take 2)
    else none
  | [a, b] =>
    if padded = false ∧ a ∈ α ∧ b ∈ α then some ((grpBytes (symVal α a) (symVal α b) 0 0).take 1)
    else none
  | [_] => none
  | [] => some []

end EtcdGrove.base64

namespace encoding.base64

open Iris Iris.BI

/-- The bytes of `s` without its newlines (`'\n'`, 10, and `'\r'`, 13), which the decoder skips
wherever they are (`decodeQuantum`: "New line characters (\r and \n) are ignored"). -/
def dropNL (s : List w8) : List w8 := s.filter fun c => !((c == W8 10) || (c == W8 13))

/-- **What `StdEncoding.DecodeString` accepts** (go1.27.3 `base64.go`, `StdEncoding` not strict): `s`
without its newlines is padded base64 text over the standard alphabet (`b64Ok`: groups of four
symbols, the last of which may end in `==` after two symbols or `=` after three; the unused bits of the
last symbol are not checked). Every other text gives a `CorruptInputError`. -/
def stdDecOk (s : GoString) : Prop := EtcdGrove.base64.b64Ok stdAlphabet (dropNL s)

/-- **What `StdEncoding.DecodeString(s)` returns** (#81 group S, 2026-12-03): `s` without its newlines
decoded as padded base64 over the standard alphabet (`b64Dec`); `none` (a `CorruptInputError`) when it
is not base64 text. -/
def stdDec (s : GoString) : Option (List w8) := EtcdGrove.base64.b64Dec stdAlphabet true (dropNL s)

/-- **What `RawStdEncoding.DecodeString(s)` returns** (#81 group S, 2026-12-03: grpc's
`decodeBinHeader`): `s` without its newlines decoded as unpadded base64 over the standard alphabet
(`b64Dec`; no `=` accepted); `none` (a `CorruptInputError`) when it is not. -/
def rawStdDec (s : GoString) : Option (List w8) := EtcdGrove.base64.b64Dec stdAlphabet false (dropNL s)

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **`encoding/base64`'s fact, `StdEncoding`'s part**: `StdEncoding` holds a fixed pointer `e` (Go
never writes the variable after initialization), on which `EncodeToString(src)` returns `stdEnc` of
`src`'s bytes, reading and keeping the slice (`(*Encoding).EncodeToString`:
`make([]byte, enc.EncodedLen(len(src)))`, `enc.Encode(buf, src)`, `string(buf)`; no panic, no write
to `src`). -/
abbrev stdEncInit : IProp GF :=
  iprop(∃ e : Loc, globalAddr StdEncoding ↦□ e ∗
    □ ∀ (sl : GoSlice) (dq : DFrac) (d : List w8) (Φ : val → IProp GF),
      sl ↦*{dq} d -∗ ▷ (sl ↦*{dq} d -∗ Φ #(stdEnc d)) -∗
      WP (App (Val #(methods (go.GoType.PointerType Encoding.ty) go!"EncodeToString" #e)) (Val #sl))
        {{ Φ }})

/-- **`encoding/base64`'s fact, `RawURLEncoding`'s part** (stage 7e-2): `RawURLEncoding =
URLEncoding.WithPadding(NoPadding)` holds a fixed pointer, on which `EncodeToString(src)` returns
`rawUrlEnc` of `src`'s bytes, reading and keeping the slice. -/
abbrev rawUrlEncInit : IProp GF :=
  iprop(∃ e : Loc, globalAddr RawURLEncoding ↦□ e ∗
    □ ∀ (sl : GoSlice) (dq : DFrac) (d : List w8) (Φ : val → IProp GF),
      sl ↦*{dq} d -∗ ▷ (sl ↦*{dq} d -∗ Φ #(rawUrlEnc d)) -∗
      WP (App (Val #(methods (go.GoType.PointerType Encoding.ty) go!"EncodeToString" #e)) (Val #sl))
        {{ Φ }})

/-- **`encoding/base64`'s fact, `RawStdEncoding`'s part** (phase 7 S2 core, 2026-11-23: grpc's
`encodeBinHeader`): `RawStdEncoding = StdEncoding.WithPadding(NoPadding)` holds a fixed pointer, on
which `EncodeToString(src)` returns `rawStdEnc` of `src`'s bytes, reading and keeping the slice. -/
abbrev rawStdEncInit : IProp GF :=
  iprop(∃ e : Loc, globalAddr RawStdEncoding ↦□ e ∗
    □ ∀ (sl : GoSlice) (dq : DFrac) (d : List w8) (Φ : val → IProp GF),
      sl ↦*{dq} d -∗ ▷ (sl ↦*{dq} d -∗ Φ #(rawStdEnc d)) -∗
      WP (App (Val #(methods (go.GoType.PointerType Encoding.ty) go!"EncodeToString" #e)) (Val #sl))
        {{ Φ }})

/-- **`encoding/base64`'s fact, `StdEncoding`'s decoder** (prove-authcrypto, 2026-11-21; the auth
store's `selectPassword`): on `StdEncoding`'s fixed pointer, `DecodeString(s)` returns a fresh slice
and an error, the error `nil` exactly when `stdDecOk s` (`(*Encoding).DecodeString`:
`make([]byte, enc.DecodedLen(len(s)))`, `enc.Decode(dbuf, []byte(s))`, `dbuf[:n]`; no panic on any
input). (D3 follow-up (a), 2026-11-28: until then only "the standard encoding of some bytes decodes
without an error".) -/
abbrev stdDecInit : IProp GF :=
  iprop(∃ e : Loc, globalAddr StdEncoding ↦□ e ∗
    □ ∀ (s : GoString) (Φ : val → IProp GF),
      ▷ (∀ (b : GoSlice) (err : GoInterface) (bs : List w8), b ↦* bs -∗
          ⌜err = GoInterface.nil ↔ stdDecOk s⌝ -∗ Φ (PairV #b #err)) -∗
      WP (App (Val #(methods (go.GoType.PointerType Encoding.ty) go!"DecodeString" #e)) (Val #s))
        {{ Φ }})

/-- **`encoding/base64`'s fact, `StdEncoding`'s decoder with its bytes** (#81 group S, 2026-12-03:
grpc's `decodeBinHeader`): on `StdEncoding`'s fixed pointer, `DecodeString(s)` returns a fresh slice and
an error, the error `nil` exactly when `s` decodes (`stdDec s` is some bytes), and then the slice holds
those bytes; (#81 stage A7, 2026-12-04, ledger) the error is `nil` or one `fmt` formats by its `Error()`
(`fmtErrorOkOrNil`: a `CorruptInputError`). -/
abbrev stdDecBInit : IProp GF :=
  iprop(∃ e : Loc, globalAddr StdEncoding ↦□ e ∗
    □ ∀ (s : GoString) (Φ : val → IProp GF),
      ▷ (∀ (b : GoSlice) (err : GoInterface) (bs : List w8), b ↦* bs -∗
          ⌜(err = GoInterface.nil ↔ (stdDec s).isSome) ∧ ∀ out, stdDec s = some out → bs = out⌝ -∗
          EtcdGrove.fmtErrorOkOrNil err -∗ Φ (PairV #b #err)) -∗
      WP (App (Val #(methods (go.GoType.PointerType Encoding.ty) go!"DecodeString" #e)) (Val #s))
        {{ Φ }})

/-- **`encoding/base64`'s fact, `RawStdEncoding`'s decoder** (#81 group S, 2026-12-03: grpc's
`decodeBinHeader`): on `RawStdEncoding`'s fixed pointer, `DecodeString(s)` returns a fresh slice and
an error, the error `nil` exactly when `s` decodes without padding (`rawStdDec s` is some bytes), and
then the slice holds those bytes; (#81 stage A7, 2026-12-04, ledger) the error is `nil` or one `fmt` formats
by its `Error()` (`fmtErrorOkOrNil`: a `CorruptInputError`). -/
abbrev rawStdDecInit : IProp GF :=
  iprop(∃ e : Loc, globalAddr RawStdEncoding ↦□ e ∗
    □ ∀ (s : GoString) (Φ : val → IProp GF),
      ▷ (∀ (b : GoSlice) (err : GoInterface) (bs : List w8), b ↦* bs -∗
          ⌜(err = GoInterface.nil ↔ (rawStdDec s).isSome) ∧ ∀ out, rawStdDec s = some out → bs = out⌝ -∗
          EtcdGrove.fmtErrorOkOrNil err -∗ Φ (PairV #b #err)) -∗
      WP (App (Val #(methods (go.GoType.PointerType Encoding.ty) go!"DecodeString" #e)) (Val #s))
        {{ Φ }})

/-- **`encoding/base64`'s fact**: the four parts, and (#81 group S, 2026-12-03) the two decoders with
their bytes. -/
abbrev base64Init : IProp GF :=
  iprop(stdEncInit ∗ rawUrlEncInit ∗ stdDecInit ∗ rawStdEncInit ∗ stdDecBInit ∗ rawStdDecInit)

instance encoding_base64_is_pkg_init_inst :
    IsPkgInit (IProp GF) pkg_id.encoding.base64 :=
  define_is_pkg_init base64Init
instance encoding_base64_get_is_pkg_init_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.encoding.base64 :=
  build_get_is_pkg_init_wf

/-- The fact, from the package's `isPkgInit`. -/
theorem base64Init_access :
    isPkgInit (PROP := IProp GF) pkg_id.encoding.base64 ⊢ base64Init (GF := GF) := by
  with_unfolding_all exact isPkgInit_access (PROP := IProp GF) pkg_id.encoding.base64

theorem stdEncInit_access :
    isPkgInit (PROP := IProp GF) pkg_id.encoding.base64 ⊢ stdEncInit (GF := GF) := by
  iintro #H
  ihave ⟨#H1, -⟩ := base64Init_access $$ H
  iexact H1

theorem rawUrlEncInit_access :
    isPkgInit (PROP := IProp GF) pkg_id.encoding.base64 ⊢ rawUrlEncInit (GF := GF) := by
  iintro #H
  ihave ⟨-, #H2, -⟩ := base64Init_access $$ H
  iexact H2

theorem stdDecInit_access :
    isPkgInit (PROP := IProp GF) pkg_id.encoding.base64 ⊢ stdDecInit (GF := GF) := by
  iintro #H
  ihave ⟨-, -, #H3, -⟩ := base64Init_access $$ H
  iexact H3

theorem rawStdEncInit_access :
    isPkgInit (PROP := IProp GF) pkg_id.encoding.base64 ⊢ rawStdEncInit (GF := GF) := by
  iintro #H
  ihave ⟨-, -, -, #H4, -⟩ := base64Init_access $$ H
  iexact H4

theorem stdDecBInit_access :
    isPkgInit (PROP := IProp GF) pkg_id.encoding.base64 ⊢ stdDecBInit (GF := GF) := by
  iintro #H
  ihave ⟨-, -, -, -, #H5, -⟩ := base64Init_access $$ H
  iexact H5

theorem rawStdDecInit_access :
    isPkgInit (PROP := IProp GF) pkg_id.encoding.base64 ⊢ rawStdDecInit (GF := GF) := by
  iintro #H
  ihave ⟨-, -, -, -, -, #H6⟩ := base64Init_access $$ H
  iexact H6

end init

end encoding.base64
end Perennial
