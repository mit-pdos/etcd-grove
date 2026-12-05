/-
`(*hashStorage).HashByRev(rev)` (`hash.go:140-155`): a hash stored for `rev` (with the store's current
revision, read under `s.store.revMu`), else `s.store.hashByRev(rev)`. Lean-first (no Rocq
counterpart); #85 (2026-12-04), for the peer handler `/members/hashkv`.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.store__hashByRev
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.HashDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage.mvcc

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- `hp.HashByRev(rev)` of the hash storage `hp` (`hashStorageOk`) of the store `s` (its `store`
field), with a reader slot of `hp.hashMu` (over what it guards, `hashesR`) and the store's reader
(`storeReaderC`), both given back: it returns (some hash, some revision, some error). The values are
not stated (the peer handler only marshals them); the error is `nil`, `ErrCompacted` or `ErrFutureRev`
(`hashErrOk`, #85 hashkv3, ledger). -/
abbrev mvcc.hashStorage.HashByRev.spec : Prop :=
  ∀ (hp s : Loc) (γ : mvcc.StoreNames) (rev : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      mvcc.hashStorageOk hp ∗ hp.[hashStorage, go!"store"] ↦□ s ∗ mvcc.isStore s γ ∗
      sync.ownRWMutex (structFieldRef hashStorage go!"hashMu" hp) (mvcc.hashesR hp) ∗
      mvcc.storeReaderC s γ }}
    (App (Val (hp @!! go.GoType.PointerType hashStorage.ty @!! go!"HashByRev")) (Val #rev))
  {{ (h : KeyValueHash) (cur : w64) (err : GoInterface), RET (PairV (PairV #h #cur) #err);
      sync.ownRWMutex (structFieldRef hashStorage go!"hashMu" hp) (mvcc.hashesR hp) ∗
      mvcc.storeReaderC s γ ∗ mvcc.hashErrOk err }}

end spec

end EtcdGrove
end Perennial
