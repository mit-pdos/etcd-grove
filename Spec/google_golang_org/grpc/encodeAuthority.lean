/-
`encodeAuthority(authority)` (the grpc model's `clientconn.go:751-806`, grpc-go v1.84.0's): the
authority `initAuthority` stores, escaped. Lean-first (no Rocq counterpart).
-/
module

public import Proof.google_golang_org.grpc.InvDial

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

/-- **`encodeAuthority(s)`** (#81 nc2, 2026-12-03) returns, for any string: it counts the bytes RFC 3986
does not allow in an authority, and writes each as `%XX` into a buffer of `len(s) + 2*count` bytes (no
overflow: a string is at most `maxAddr` bytes). What it returns nobody's spec reads (`grpcConnCore`'s
`authority` is any string). -/
abbrev grpc.encodeAuthority.spec : Prop :=
  ∀ (s : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc }}
    (App (Val (@! google_golang_org.grpc.encodeAuthority)) (Val #s))
  {{ (r : GoString), RET #r; True }}

end spec

end EtcdGrove
end Perennial
