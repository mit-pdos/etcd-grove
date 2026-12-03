/-
`parseTarget(target)` (the grpc model's `clientconn.go:740-747`, grpc-go v1.84.0's): `url.Parse(target)`,
its URL in a `resolver.Target`, or its error. Lean-first (no Rocq counterpart).
-/
module

public import Proof.google_golang_org.grpc.InvDial
public import Proof.net.url.ParseDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`parseTarget(target)`** (#81 nc, 2026-12-03), for a target `url.Parse`'s model does not exclude
(`parseOk`): the target of `url.Parse`'s URL (`parseURL target`'s fields, its user some `*Userinfo`) and
no error, or an error when `url.Parse` fails. -/
abbrev grpc.parseTarget.spec : Prop :=
  ∀ (target : GoString), net.url.parseOk target →
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc }}
    (App (Val (@! google_golang_org.grpc.parseTarget)) (Val #target))
  {{ (pt : google_golang_org.grpc.resolver.Target) (err : GoInterface), RET (PairV #pt #err);
      match net.url.parseURL target with
      | .ok r => ⌜err = GoInterface.nil ∧
          ∃ ul : Loc, pt = google_golang_org.grpc.resolver.Target.mk (r.val ul)⌝
      | _ => ⌜err ≠ GoInterface.nil⌝ }}

end spec

end EtcdGrove
end Perennial
