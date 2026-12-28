/-
`metadata.FromOutgoingContext` (grpc, `metadata/metadata.go`): the trust boundary (grpc's
`metadata` is types and names only). Lean-first (no Rocq counterpart; item 1, the client lease:
`client/v3`'s `lessor.closeRequireLeader` reads a keep-alive context's outgoing metadata with it).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvLease
public import Perennial.Proof.context

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI google_golang_org.grpc

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : context.Assumptions]

/-- `metadata.FromOutgoingContext(ctx)` on a context whose `Value(mdOutgoingKey{})` returns `v`, holding
the outgoing metadata `md` (`metadata.outgoingHeld`: no `rawMD` and `none`, or a `rawMD` grpc made with
the view `f` and `some f`): `(out, ok)`. With no `rawMD`, `ok` is `false` (grpc's `, ok` assertion fails).
With one, `ok` is `true` and `out` is a fresh map `m` whose values are fresh slices of strings, `V k` at
the key `k`, such that `f k = (m !! k).map (fun _ => V k)` (grpc merges the map's values, `copyOf`, then
the `added` rows', `out[key] = append(out[key], ...)`, grpc v1.84.0 `metadata/metadata.go:331-361`, the
view `rawView`), every key lower case (`rawKeyLower`: grpc lower-cases each key, which `rawOk` says it
already is). Its panic on an odd-length row is unreachable (`rawOk`).
(premise fixes 8, approved by etcd-grove-81) `Value(mdOutgoingKey{})` returns, the same value each call,
one grpc's `metadata` stored or not a `rawMD`. (pinEb, 2026-12-16, ledger) The metadata in the post: until
then `isContext ctx cd ∗ metadata.outgoingCtxOkC ctx` in the precondition (`outgoingCtxOkC` is this
precondition's `∃ v md`; `isContext` was unused) and only "some fresh map" in the post, which
`withVersion` and `WithRequireLeader`, proved over their bodies since, cannot use. -/
abbrev metadata.FromOutgoingContext.spec : Prop :=
  ∀ (ctx : GoInterfaceOk) (v : GoInterface) (md : Option (GoString → Option (List GoString))),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.metadata ∗
      context.valueAt ctx metadata.mdOutgoingKeyAny (· = v) ∗ metadata.outgoingHeld v md }}
    (App (Val (@! google_golang_org.grpc.metadata.FromOutgoingContext)) (Val #(GoInterface.ok ctx)))
  {{ (out : GoMap) (ok : Bool), RET (PairV #out #ok);
      ⌜ok = false ∧ md = none⌝ ∨
      ∃ (m : GMap GoString GoSlice) (V : GoString → List GoString),
        ⌜ok = true ∧ md = some (fun k => (m !! k).map fun _ => V k) ∧
          ∀ k, (m !! k).isSome → metadata.rawKeyLower k⌝ ∗
        out ↦$ m ∗ [∗map] k ↦ sl ∈ m, sl ↦* V k }}

end spec

end EtcdGrove
end Perennial
