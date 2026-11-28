/-
Trust boundary: `io.MultiReader` (an axiom; see `Spec/io/MultiReader.lean`). rafthttp stage 7d, 2026-10-24, D42.
-/
module

public import Spec.io.MultiReader

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **Trust boundary**: `io.MultiReader(buf, rc)` (names only in Perennial) reads `buf` to its end, then `rd` to its end, returning `EOF` only after `rd`'s, each of its `Read`s one call of the current reader's (`F` passed through): the stream contract of `Spec/io/MultiReader.lean` (pr-nocrash/etcd-22953: over any stream reader with a framed `F`, until then the merged message's `readerStreams`). What would discharge it: Perennial's `io.MultiReader` proof (translated since), with a state that keeps a finished reader's. -/
axiom io.MultiReader.wp_proof : io.MultiReader.spec (GF := GF) (hG := hG)

end proof

end EtcdGrove
end Perennial
