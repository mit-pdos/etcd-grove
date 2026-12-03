/-
`readHeaderBlock(c)` (the grpc model's `model_wire.go`; `HandleStreams` reads the head with it, the
client's reader the header and trailer blocks): a header block's body after its kind, read by
`readFull` (`Spec/google_golang_org/grpc/readFull.lean`) through the reader predicate `P` and its
accessor: its length `n` (4 bytes, big-endian), refused over `maxHeaderBlock` before anything is
allocated, then its `n` bytes `q`, parsed by `cutString` (`parseBlock`,
`Proof/google_golang_org/grpc/InvGrpcRead.lean`). It returns
- `nil` and the fields `hs` (a fresh slice; `hfPairs hs` the parse) with `P (be32 n ++ q)`;
- `errHeaderListTooLarge`'s value `el` with `P` of a length over `maxHeaderBlock`;
- `errMalformedFrame`'s value `em` with `P` of a length under 4, or of a block that does not parse;
- or a failed read's error (`wireReadErr`, not `nil`) with `P` of what was read and the accessor's `F`.
-/
module

public import Proof.google_golang_org.grpc.InvGrpcRead

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Net

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev grpc.readHeaderBlock.spec : Prop :=
  ∀ (t : Loc) (cn : Nat) (s : Bool) (a : GoString) (la ra : GoInterface)
    (P : List w8 → IProp GF) (F : IProp GF) (eof ueof ed em el : GoInterface),
  {{ net.connAt (GF := GF) t cn s a la ra ∗ isPkgInit (PROP := IProp GF) pkg_id.io ∗
      isPkgInit (PROP := IProp GF) pkg_id.encoding.binary ∗
      globalAddr io.EOF ↦□ eof ∗ globalAddr io.ErrUnexpectedEOF ↦□ ueof ∗
      globalAddr internal.poll.ErrDeadlineExceeded ↦□ ed ∗
      globalAddr google_golang_org.grpc.errMalformedFrame ↦□ em ∗
      globalAddr google_golang_org.grpc.errHeaderListTooLarge ↦□ el ∗ P [] ∗ wireReadAcc cn s P F }}
    (App (Val (@! google_golang_org.grpc.readHeaderBlock))
      (Val #(interface.mkOk (go.GoType.PointerType net.TCPConn.ty) #t)))
  {{ (fields : GoSlice) (err : GoInterface), RET (PairV #fields #err);
      (∃ (q : List w8) (hs : List google_golang_org.grpc.headerField),
        ⌜err = interface.nil ∧ 4 ≤ q.length ∧ q.length ≤ maxHeaderBlock ∧
          parseBlock q = some (hfPairs hs)⌝ ∗ P (be32 q.length ++ q) ∗ fields ↦* hs) ∨
      (∃ lb : List w8, ⌜err = el ∧ lb.length = 4 ∧ maxHeaderBlock < be32v lb⌝ ∗ P lb) ∨
      (∃ got : List w8, ⌜err = em ∧ ((got.length = 4 ∧ be32v got < 4) ∨
          ∃ q, got = be32 q.length ++ q ∧ 4 ≤ q.length ∧ q.length ≤ maxHeaderBlock ∧
            parseBlock q = none)⌝ ∗ P got) ∨
      (∃ got : List w8, ⌜err ≠ interface.nil⌝ ∗ P got ∗ wireReadErr la ra eof ueof ed err ∗ F) }}

end spec

end EtcdGrove
end Perennial
