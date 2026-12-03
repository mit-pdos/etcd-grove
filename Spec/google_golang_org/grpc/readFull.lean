/-
`readFull(c, b)` (the grpc model's `model_wire.go`) on a connection `c`, a `*TCPConn` holding the end
`s` of the connection `cn` (`connAt`, its addresses `la`, `ra`): `c.Read`s into the rest of `b` until it
is full or a read fails. As `net/rpc`'s `readFull` (`Net/Spec/net/rpc/readFull.lean`), the caller
makes the reads through a reader predicate `P got` (`got`: the bytes read so far, the start of `b`)
and an accessor used once per `Read` (`wireReadAcc`, `Proof/google_golang_org/grpc/InvGrpcRead.lean`).

It returns `nil` exactly when `b` is full of the bytes read (an empty `b` reads nothing). Otherwise
`got` is not all of `b`, the error is `io.EOF`, `io.ErrUnexpectedEOF` or the `Read`'s `*OpError`
(`wireReadErr`), and the caller has `F`, which the accessor gives from a `Read` that failed.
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
abbrev grpc.readFull.spec : Prop :=
  ∀ (t : Loc) (cn : Nat) (s : Bool) (a : GoString) (la ra : GoInterface) (b : GoSlice)
    (bs0 : List w8) (P : List w8 → IProp GF) (F : IProp GF) (eof ueof ed : GoInterface),
  {{ net.connAt (GF := GF) t cn s a la ra ∗ b ↦* bs0 ∗ isPkgInit (PROP := IProp GF) pkg_id.io ∗
      globalAddr io.EOF ↦□ eof ∗ globalAddr io.ErrUnexpectedEOF ↦□ ueof ∗
      globalAddr internal.poll.ErrDeadlineExceeded ↦□ ed ∗ P [] ∗ wireReadAcc cn s P F }}
    (App (App (Val (@! google_golang_org.grpc.readFull))
      (Val #(interface.mkOk (go.GoType.PointerType net.TCPConn.ty) #t))) (Val #b))
  {{ (err : GoInterface), RET #err; ∃ (got bs' : List w8), P got ∗ b ↦* bs' ∗
      ⌜bs'.length = bs0.length ∧ got <+: bs'⌝ ∗
      (⌜err = interface.nil ∧ got = bs'⌝ ∨
        ⌜got ≠ bs'⌝ ∗ wireReadErr la ra eof ueof ed err ∗ F) }}

end spec

end EtcdGrove
end Perennial
