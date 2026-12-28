/-
**`io.Closer`s whose `Close` returns**: `rcCloseOk r` (persistent; sweep repairs 1, S1): `r`'s `Close`
returns, `nil` (F2b-1, 2026-12-05: `(*PipeReader).Close` is `CloseWithError(nil)`, which returns `nil`,
Go `io/pipe.go`). The pipe's ends have it (`io.PipeExact.ends`, `PipeEnds.lean`); `snap.NewMessage` takes it
of its reader. (Until 2026-12-28 this file also held the vocabulary of `io.Pipe`'s trust-boundary specs,
`pipeW` and its errors: replaced by the proved measured pipe, `notes/axiom-review/pipe-close-eof.md`.)
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvSnapshot
public import Proof.errors.ErrStr
public import Proof.errors.ErrorStringOk
public import Perennial.Proof.io

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace io

open Iris Iris.BI

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **The `io.Closer` `r`'s `Close` returns** (persistent; sweep repairs 1, S1, 2026-11-08,
`notes/axiom-review/snap-stream.md`): `r` is a non-nil interface whose `Close()` returns (some
error), from any goroutine, any number of times, concurrently with a `Read`. `io.Pipe`'s reader
has it once the reader has deposited what its writer takes back (`io.PipeExact.ends`): closing the reader
end lets the writer's `Write` return. What
`snap.NewMessage` takes of its reader (the message's `CloseWithError` and its wrapper's `Close`
close it). -/
def rcCloseOk (r : GoInterface) : IProp GF :=
  iprop(∃ ri : GoInterfaceOk, ⌜r = GoInterface.ok ri⌝ ∗
    □ {{ (True : IProp GF) }} (App (Val #(methods ri.ty go!"Close" ri.v)) (Val #()))
      {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ }})

instance rcCloseOk_persistent (r : GoInterface) : Persistent (rcCloseOk (GF := GF) r) := by
  unfold rcCloseOk; infer_instance

end defs

end io
end EtcdGrove
end Perennial
