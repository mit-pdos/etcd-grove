/-
`(*hashStorage).HashByRev(rev)` (`hash.go:140-156`): for `rev ≠ 0`, a hash stored for `rev` (with the store's current
revision, read under `s.store.revMu`), else `s.store.hashByRev(rev)`. Lean-first (no Rocq
counterpart); #85 (2026-12-04), for the peer handler `/members/hashkv`.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.store__hashByRev
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.HashDefs
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.HashByRevLemmas
public import Perennial.ProgramLogic.Bounds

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
field), under the thread bound `hp.hashMu`'s reader counter needs, with a level-0 token (for a reader
slot of `hp.hashMu`, from the hash storage's pool, `hashStorageOk`) and a store reader on loan for
`T` (`readerLoan`), both given back: it returns (some hash, some revision, some error). The values
are not stated (the peer handler only marshals them); the error is `nil`, `ErrCompacted` or
`ErrFutureRev` (`hashErrOk`, #85 hashkv3, ledger). (#85 hashkv3, 2026-12-05, ledger: until then
with the slot of `hashMu` and the store's reader themselves, which mvcc's API, holding only a
reader token, cannot hand over without a step.) -/
abbrev mvcc.hashStorage.HashByRev.spec : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 30)] (hp s : Loc) (γ : mvcc.StoreNames) (rev : w64) (T : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      mvcc.hashStorageOk hp γ.api ∗ hp.[hashStorage, go!"store"] ↦□ s ∗ mvcc.isStore s γ ∗
      levelTok 0 ∗ T ∗ mvcc.readerLoan s γ T }}
    (App (Val (hp @!! go.GoType.PointerType hashStorage.ty @!! go!"HashByRev")) (Val #rev))
  {{ (h : KeyValueHash) (cur : w64) (err : GoInterface), RET (PairV (PairV #h #cur) #err);
      levelTok 0 ∗ T ∗ mvcc.hashErrOk err }}

end spec

end EtcdGrove
end Perennial
