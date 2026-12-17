/-
`metadata.Pairs` (grpc, `metadata/metadata.go:82`): proved over grpc's translated body (pinEb, 2026-12-16;
until then names-only). Its caller is etcd's client (`withVersion`, `WithRequireLeader`: one pair). Lean-first.
-/
module

public import Proof.google_golang_org.grpc.metadata.Outgoing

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

/-- `metadata.Pairs(k, v)` (one pair, `kv` the slice `[k, v]` read; a key with no upper-case letter,
which grpc's `strings.ToLower` leaves unchanged): a fresh map `md` with the one key `k`, whose value is a
fresh slice `s` holding `[v]` (grpc: `md[key] = append(md[key], kv[i+1])` over an empty `MD`). Its panic
on an odd number of arguments is unreachable (two). -/
abbrev metadata.Pairs.spec : Prop :=
  ∀ (sl : GoSlice) (dq : DFrac) (k v : GoString),
  metadata.lowerKey k →
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.metadata ∗ sl ↦*{dq} [k, v] }}
    (App (Val (@! google_golang_org.grpc.metadata.Pairs)) (Val #sl))
  {{ (md : GoMap), RET #md; ∃ s : GoSlice, sl ↦*{dq} [k, v] ∗
      md ↦$ (<[k := s]> (∅ : GMap GoString GoSlice)) ∗ s ↦* [v] ∗
      ownSliceCap GoString s (DFrac.own 1) }}

end spec

end EtcdGrove
end Perennial
