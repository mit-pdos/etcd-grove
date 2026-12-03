/-
`e.HasFired()` (grpc's `internal/grpcsync/event.go:50-52`, `return e.fired.Load()`, with its body;
grpc-s0, 2026-12-03, #81 group S stage 0: the server's `Serve` and `handleRawConn` read `s.quit`).
Proved in `Proof/google_golang_org/grpc/internal/grpcsync/Event__HasFired.lean`.
-/
module

public import Perennial.Proof.sync.atomic.Base
public import Proof.go_etcd_io.etcd.cache.v3.Base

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

/-- `e.HasFired()` is an atomic read of `e`'s `fired` flag (`atomic.Bool.Load` on the field), stated
as `atomic.Bool.Load`'s spec is: at its linearization point it reads some `b` from the field's
`ownBool` (of any fraction, which it gives back) and returns it (given the package's initialization,
from which `sync/atomic`'s follows). A frozen event (`fired` never
written: `DFrac.discard`) answers its value; one shared with a firer answers through an invariant. -/
abbrev grpcsync.Event.HasFired.spec : Prop :=
  ∀ (e : Loc) (dq : DFrac),
  ⊢ ∀ Φ : val → IProp GF, isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.internal.grpcsync -∗
    (|={⊤,∅}=> ▷ ∃ b : Bool,
      sync.atomic.ownBool (structFieldRef google_golang_org.grpc.internal.grpcsync.Event go!"fired" e) dq b ∗
      (sync.atomic.ownBool (structFieldRef google_golang_org.grpc.internal.grpcsync.Event go!"fired" e) dq b
        ={∅,⊤}=∗ Φ #b)) -∗
    WP (App (Val (e @!! go.GoType.PointerType google_golang_org.grpc.internal.grpcsync.Event.ty @!!
      go!"HasFired")) (Val #())) {{ Φ }}

end spec

end EtcdGrove
end Perennial
