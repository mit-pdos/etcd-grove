/-
`e.Done()` (grpc's `internal/grpcsync/event.go:45-47`, `return e.c`, with its body; grpc-s0,
2026-12-03, #81 group S stage 0: the server's `Serve` selects on `s.quit.Done()`). Proved in
`Proof/google_golang_org/grpc/internal/grpcsync/Event__Done.lean`.
-/
module

public import GeneratedProof.google_golang_org.grpc.internal.grpcsync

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

/-- `e.Done()` returns the channel `ch` `e`'s field `c` holds (read with any fraction of it,
given back): the event's channel, which `Fire` closes. -/
abbrev grpcsync.Event.Done.spec : Prop :=
  ∀ (e : Loc) (ch : GoChan) (dq : DFrac),
  {{ structFieldRef google_golang_org.grpc.internal.grpcsync.Event go!"c" e ↦{dq} ch }}
    (App (Val (e @!! go.GoType.PointerType google_golang_org.grpc.internal.grpcsync.Event.ty @!!
      go!"Done")) (Val #()))
  {{ RET #ch; (structFieldRef google_golang_org.grpc.internal.grpcsync.Event go!"c" e ↦{dq} ch : IProp GF) }}

end spec

end EtcdGrove
end Perennial
