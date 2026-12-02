/-
`readData(c, max)` (the grpc model's `model_wire.go`; the readers of both ends call it after a data
frame's kind): a data frame's body, read by `readFull` (`Spec/google_golang_org/grpc/readFull.lean`)
through the reader predicate `P` and its accessor: the message's 5-byte header `m.hdr`, then its
payload `bs`, of the length the header's last four bytes give (big-endian). It returns `nil` and the
message `m` (`m.err` nil) with `P (hdr ++ bs)`; the payload in `m.data` when it is at most `max` long,
else read and dropped (`m.data` nil: the receiver's parser fails on the length). Or a failed read's
error (`wireReadErr`, not `nil`) with `P` of what was read and the accessor's `F`.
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
abbrev grpc.readData.spec : Prop :=
  ∀ (t : Loc) (cn : Nat) (s : Bool) (a : GoString) (la ra : GoInterface) (mx : w64)
    (P : List w8 → IProp GF) (F : IProp GF) (eof ueof ed : GoInterface),
  {{ net.connAt (GF := GF) t cn s a la ra ∗ isPkgInit (PROP := IProp GF) pkg_id.io ∗
      isPkgInit (PROP := IProp GF) pkg_id.encoding.binary ∗
      globalAddr io.EOF ↦□ eof ∗ globalAddr io.ErrUnexpectedEOF ↦□ ueof ∗
      globalAddr internal.poll.ErrDeadlineExceeded ↦□ ed ∗ P [] ∗ wireReadAcc cn s P F }}
    (App (App (Val (@! google_golang_org.grpc.readData))
      (Val #(interface.mkOk (go.GoType.PointerType net.TCPConn.ty) #t))) (Val #mx))
  {{ (m : google_golang_org.grpc.recvMsg) (err : GoInterface), RET (PairV #m #err);
      (∃ bs : List w8, ⌜err = interface.nil ∧ m.err' = interface.nil ∧ m.hdr'.arr.length = 5 ∧
          be32v (m.hdr'.arr.drop 1) = bs.length⌝ ∗ P (m.hdr'.arr ++ bs) ∗
        ((⌜(bs.length : Int) ≤ sint.Z mx⌝ ∗ m.data' ↦* bs) ∨
          ⌜sint.Z mx < bs.length ∧ m.data' = slice.nil⌝)) ∨
      (∃ got : List w8, ⌜err ≠ interface.nil⌝ ∗ P got ∗ wireReadErr la ra eof ueof ed err ∗ F) }}

end spec

end EtcdGrove
end Perennial
