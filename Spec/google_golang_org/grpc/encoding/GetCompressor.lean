/-
`encoding.GetCompressor(name)` (grpc's `encoding/encoding.go:97-100`, `return registeredCompressor[name]`,
with its body; grpc-s0, 2026-12-03, #81 group S stage 0: the server's `processRPC` looks up the
request's `grpc-encoding`). Proved in `Proof/google_golang_org/grpc/encoding/GetCompressor.lean`.

Its precondition is the registry it reads, the package variable `registeredCompressor` and its map
(any fractions, given back). The package's initialization fact (`encodingInit`, `cache/v3/Base.lean`)
says nothing of that variable yet, so no caller can discharge it today: the registry fact (no
compressor registered in the program: only `RegisterCompressor` writes the map, and only
`encoding/gzip`'s `init` and the testing hook `RegisterCompressorForTesting` call it) is a later step
(S32-DESIGN.md §4.4 H1).
-/
module

public import Perennial.Golang.Theory
public import GeneratedProof.google_golang_org.grpc.encoding

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `GetCompressor(name)`, with `registeredCompressor` holding the map `mp` of contents `M`, returns
`M`'s compressor at `name`, or `nil` if there is none. -/
abbrev encoding.GetCompressor.spec : Prop :=
  ∀ (name : GoString) (mp : Loc) (M : GMap GoString GoInterface) (dq dq' : DFrac),
  {{ (globalAddr google_golang_org.grpc.encoding.registeredCompressor ↦{dq} mp : IProp GF) ∗
      mp ↦${dq'} M }}
    (App (Val (@! google_golang_org.grpc.encoding.GetCompressor)) (Val #name))
  {{ RET #((M !! name).getD GoInterface.nil);
      globalAddr google_golang_org.grpc.encoding.registeredCompressor ↦{dq} mp ∗ mp ↦${dq'} M }}

end spec

end EtcdGrove
end Perennial
