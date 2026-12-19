/-
`NewHashStorage` (`hash.go`). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_uber_org.zap.Defs
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.HashDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage.mvcc

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `NewHashStorage(lg, s)` returns the store's hash storage (a `HashStorage` interface value of
a fresh `*hashStorage`, for the compaction's hashes: its `Store` is an axiom with no effect), with
the logger given (`hashStorageOk`, for a zap logger: `Store` logs through it; audit B4b,
2026-10-18; premise fixes 6: `zapLoggerOk`, until then a non-nil logger) and its `store` field `s`
(read-only; #85 hashkv3, 2026-12-05: what `HashByRev` falls back on); it takes no resource of the
store `s`. The caller selects the API names once after allocating them. -/
abbrev mvcc.NewHashStorage.spec : Prop :=
  ∀ (lg s : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗ zapLoggerOk lg }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.mvcc.NewHashStorage)) (Val #lg)) (Val #s))
  {{ (h : Loc), RET #(interface.mkOk (go.GoType.PointerType hashStorage.ty) #h);
      (∀ a : mvcc.api.AbsNames, |={⊤}=> mvcc.hashStorageOk h a) ∗ h.[hashStorage, go!"store"] ↦□ s }}

end spec

end EtcdGrove
end Perennial
