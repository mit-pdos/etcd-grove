/-
`readFrameKind(c)` (the grpc model's `model_wire.go`): a frame's kind, one byte, read by `readFull`
(`Spec/google_golang_org/grpc/readFull.lean`) through the reader predicate `P` and its accessor. It
returns the byte `k` and `nil` with `P [k]`, or, with nothing read (`P []`), a failed read's error
(`wireReadErr`, not `nil`) and the accessor's `F`.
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
abbrev grpc.readFrameKind.spec : Prop :=
  ∀ (t : Loc) (cn : Nat) (s : Bool) (a : GoString) (la ra : GoInterface)
    (P : List w8 → IProp GF) (F : IProp GF) (eof ueof ed : GoInterface),
  {{ net.connAt (GF := GF) t cn s a la ra ∗ isPkgInit (PROP := IProp GF) pkg_id.io ∗
      globalAddr io.EOF ↦□ eof ∗ globalAddr io.ErrUnexpectedEOF ↦□ ueof ∗
      globalAddr internal.poll.ErrDeadlineExceeded ↦□ ed ∗ P [] ∗ wireReadAcc cn s P F }}
    (App (Val (@! google_golang_org.grpc.readFrameKind))
      (Val #(interface.mkOk (go.GoType.PointerType net.TCPConn.ty) #t)))
  {{ (k : w8) (err : GoInterface), RET (PairV #k #err);
      (⌜err = interface.nil⌝ ∗ P [k]) ∨
        (⌜err ≠ interface.nil⌝ ∗ P [] ∗ wireReadErr la ra eof ueof ed err ∗ F) }}

end spec

end EtcdGrove
end Perennial
