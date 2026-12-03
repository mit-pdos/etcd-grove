/-
`readPreface(c)` (the grpc model's `model_wire.go`; the server's `handleRawConn` reads it first):
HTTP/2's 24-byte client preface, read by `readFull` (`Spec/google_golang_org/grpc/readFull.lean`)
through the reader predicate `P` and its accessor. It returns `nil` with `P clientPrefaceBytes`;
`errMalformedFrame`'s value `em` with `P` of 24 other bytes; or a failed read's error
(`wireReadErr`, not `nil`) with `P` of what was read and the accessor's `F`.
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
abbrev grpc.readPreface.spec : Prop :=
  ∀ (t : Loc) (cn : Nat) (s : Bool) (a : GoString) (la ra : GoInterface)
    (P : List w8 → IProp GF) (F : IProp GF) (eof ueof ed em : GoInterface),
  {{ net.connAt (GF := GF) t cn s a la ra ∗ isPkgInit (PROP := IProp GF) pkg_id.io ∗
      globalAddr io.EOF ↦□ eof ∗ globalAddr io.ErrUnexpectedEOF ↦□ ueof ∗
      globalAddr internal.poll.ErrDeadlineExceeded ↦□ ed ∗
      globalAddr google_golang_org.grpc.errMalformedFrame ↦□ em ∗ P [] ∗ wireReadAcc cn s P F }}
    (App (Val (@! google_golang_org.grpc.readPreface))
      (Val #(interface.mkOk (go.GoType.PointerType net.TCPConn.ty) #t)))
  {{ (err : GoInterface), RET #err;
      (⌜err = interface.nil⌝ ∗ P clientPrefaceBytes) ∨
        (∃ got, ⌜err = em ∧ got.length = 24 ∧ got ≠ clientPrefaceBytes⌝ ∗ P got) ∨
        (∃ got, ⌜err ≠ interface.nil⌝ ∗ P got ∗ wireReadErr la ra eof ueof ed err ∗ F) }}

end spec

end EtcdGrove
end Perennial
