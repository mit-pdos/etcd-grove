/-
**The `Read`s of a reader of complete streams** (pr-nocrash/etcd-22953, 2026-11-28): a trust-boundary
law of `backend.readerStreams` (opaque; `Proof/go_etcd_io/etcd/server/v3/storage/backend/InvSnapshot.lean`),
which until then only `io.MultiReader`'s axiom took. rafthttp's snapshot digest (etcd-io/etcd#22953)
reads the merged snapshot's reader itself. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvSnapshot
public import Proof.net.http.Trailer

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace backend

open Iris Iris.BI

section axioms
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **Trust boundary: a reader of complete streams in `Φ` reads by `strongReaderOk`** from some state
`Src`, its prefixes unconstrained, `EOF` only at a complete stream. `readerStreams` is made only by
`io.Pipe`'s axiom (the pipe's reader end, with `Φ` the promise of its writer's `CloseWithError(nil)`)
and passed on by `snap.Message.fields`' wrapper (`snap.NewMessage`'s `ReadCloser`, whose `Read` is the
pipe reader's): go1.27.3 `io/pipe.go`'s `PipeReader.Read` returns `0 ≤ n ≤ len(p)` bytes the writer
wrote, in order (written into the front of `p`, the rest unchanged: it copies into `p`), and an error
only once the writer closed (the writer's error, `EOF` for `nil`: then every byte written has been
read) or the reader was closed (`ErrClosedPipe`), the same error from then on; so `EOF` comes only
after a complete stream, which the writer's close promised to be in `Φ`. Errors are Go values
(`io.ptrTyped`: a pointer-typed one holds a pointer). -/
axiom readerStreams_strong (rd : GoInterface) (Φ : List w8 → Prop) :
    readerStreams (GF := GF) rd Φ ⊢ ∃ Src : List w8 → IProp GF,
      Src [] ∗ ∀ e : GoInterface, http.strongReaderOk rd Src (fun _ => True) Φ e

end axioms

end backend
end EtcdGrove
end Perennial
