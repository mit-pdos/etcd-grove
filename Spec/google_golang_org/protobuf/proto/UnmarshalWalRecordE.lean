/-
`proto.Unmarshal(b, rec)` into a blank `*walpb.Record` as `proto.UnmarshalWalRecord.spec` (a failure's bytes
`UFail` and `walCodec.decRec bs = none`, the latter since 2026-12-10, F12 (D1)), and of a
failure's error, that it is not `io.EOF` and `errors.Is(err, io.EOF)` answers `false` (`errIsNot`).
Proved (2026-12-03, #37 7361624251; `Proof/google_golang_org/protobuf/proto/UnmarshalWalRecordE.lean`)
over the protobuf model's code, as `UnmarshalWalRecord`: a failure's error is the model's fresh
`*pbcodec.Error` (`Record.PbModelUnmarshal.spec`), a leaf error (no `Unwrap`, no `Is`), and `io.EOF` an
`*errors.errorString`, distinct by type. A trust-boundary axiom from 2026-11-14 to 2026-12-03.
**Premise `isPkgInit io`** (since 2026-12-03, ledger 2026-12-02, "`proto.UnmarshalWalRecordE.spec` is not
provable as stated"): without it `t` was any value (`proto`'s init does not reach `io`), and neither
`err ≠ t` nor `errors.Is(err, t)` returning followed; with it, `t` is `io.EOF`'s `*errorString`.
Why it holds of the real protobuf-go (v1.36, `proto/decode.go`, `internal/impl/decode.go`,
`encoding/protowire/wire.go`), which the model stands for: `Unmarshal` of a byte slice fails with
`internal/errors`' errors (`*prefixError`, `*wrapError` wrapping another of these, which unwrap to
`errors.Error`, "protobuf error"), `protowire.ParseError`'s (`io.ErrUnexpectedEOF`, `errors.New` values of
`internal/errors`), or `errors.RequiredNotSet`: none is `io.EOF` or wraps it, since nothing reads an
`io.Reader`. And `errors.Is(err, u)` returns for every pointer target `u` (`errIsTerm`; since 2026-11-14,
`wal-vsnap3`; ledger, "no `errors.Is(_, io.ErrUnexpectedEOF)` termination"): these errors' `Is` methods
compare and their `Unwrap` chains are finite.
**And a tree at `io.ErrUnexpectedEOF`'s value `u` with no `u` and no `Is` answering `true`** (`errTreeNot err u`, since
2026-12-10, F12 (D1); ledger, "the WAL reader's soft-stop hole"): the decoder's non-torn `proto` failure is a hard
stop, its error not `io.ErrUnexpectedEOF` for `errors.Is`. The model's error is a fresh `*pbcodec.Error`, `u` an
`*errors.errorString`: distinct by type. Of the real protobuf-go: `Unmarshal` of a byte slice fails with
`internal/errors`' values (`errDecode`, `*prefixError` unwrapping to `errors.Error`, `*wrapError` whose `Is` matches
only `errors.Error`); nothing in `proto` or `internal/impl` returns `io.ErrUnexpectedEOF` (v1.36.6: neither calls
`protowire.ParseError` nor names `io.ErrUnexpectedEOF`).
W3a of `notes/wal-fsext-plan.md` (ledger 2026-11-14, "the error's identity"); Lean-first.
-/
module

public import Spec.errors.ErrReadable
public import Spec.google_golang_org.protobuf.proto.UnmarshalWalRecord
public import Spec.fmt.ErrorfErrsNot

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open WalEnc WalFs

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev proto.UnmarshalWalRecordE.spec : Prop :=
  ∀ (b : GoSlice) (bs : List w8) (dq : DFrac) (l : Loc) (t u : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗
      isPkgInit (PROP := IProp GF) pkg_id.io ∗ b ↦*{dq} bs ∗
      (pbRecordC (GF := GF)).data.blank l ∗ globalAddr _root_.Perennial.io.EOF ↦□ t ∗
      globalAddr _root_.Perennial.io.ErrUnexpectedEOF ↦□ u }}
    (App (App (Val (@! google_golang_org.protobuf.proto.Unmarshal)) (Val #b))
      (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty) #l)))
  {{ (err : GoInterface), RET #err; b ↦*{dq} bs ∗
      ((∃ r, ⌜err = GoInterface.nil ∧ walCodec.decRec bs = some r⌝ ∗ ownRec l r) ∨
       ⌜err ≠ GoInterface.nil ∧ UFail walCodec bs ∧ walCodec.decRec bs = none⌝ ∗ errIsNot err t ∗ errIsTerm err ∗ errTreeNot err u) }}

/-- `spec`, and a program can read the error (`errReadable`; p2-su-err, 2026-12-24). -/
abbrev proto.UnmarshalWalRecordE.specErr : Prop :=
  ∀ (b : GoSlice) (bs : List w8) (dq : DFrac) (l : Loc) (t u : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗
      isPkgInit (PROP := IProp GF) pkg_id.io ∗ b ↦*{dq} bs ∗
      (pbRecordC (GF := GF)).data.blank l ∗ globalAddr _root_.Perennial.io.EOF ↦□ t ∗
      globalAddr _root_.Perennial.io.ErrUnexpectedEOF ↦□ u }}
    (App (App (Val (@! google_golang_org.protobuf.proto.Unmarshal)) (Val #b))
      (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty) #l)))
  {{ (err : GoInterface), RET #err; b ↦*{dq} bs ∗
      ((∃ r, ⌜err = GoInterface.nil ∧ walCodec.decRec bs = some r⌝ ∗ ownRec l r) ∨
       ⌜err ≠ GoInterface.nil ∧ UFail walCodec bs ∧ walCodec.decRec bs = none⌝ ∗ errIsNot err t ∗ errIsTerm err ∗ errTreeNot err u ∗ errReadable err) }}

end spec

end EtcdGrove
end Perennial
