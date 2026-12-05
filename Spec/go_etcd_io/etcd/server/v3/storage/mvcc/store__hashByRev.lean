/-
`(*store).hashByRev(rev)` (`kvstore.go:167-195`): the hash of the store's `Key` bucket up to `rev`.
Lean-first (no Rocq counterpart); #85 (2026-12-04), for the peer handler `/members/hashkv`
(`hashStorage.HashByRev`'s callee). Not proved: assumed by the interim axiom
`mvcc.store.hashByRev.wp_proof` (`Proof/.../mvcc/store__hashByRev.lean`, #85 S6 (B), approved #85
7431609045). What a proof lacks is the read side: the store's read transactions have no walk of the
`Key` bucket (`keyForEach`) yielding the store's view, and `treeIndex.Keep`'s spec no negative revision.
(The store's view does pin every `Key`-bucket key to a well-formed revision key:
`notes/axiom-review/peer-routes-s6.md`, A1.)
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.InvStore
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

/-- `s.hashByRev(rev)`, with the store's reader (`storeReaderC`: slots of `s.mu` and `s.revMu` and a
ticket of the readers' pool, whose slot holds a reader's token of the backend; given back), at any
`rev` (a peer's request carries any `int64`): it returns (some hash, some revision, some error). The
values are not stated (the peer handler only marshals them); the error is `nil`, `ErrCompacted` or
`ErrFutureRev` (`hashErrOk`, #85 hashkv3, ledger). -/
abbrev mvcc.store.hashByRev.spec : Prop :=
  ∀ (s : Loc) (γ : mvcc.StoreNames) (rev : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      mvcc.isStore s γ ∗ mvcc.storeReaderC s γ }}
    (App (Val (s @!! go.GoType.PointerType store.ty @!! go!"hashByRev")) (Val #rev))
  {{ (h : KeyValueHash) (cur : w64) (err : GoInterface), RET (PairV (PairV #h #cur) #err);
      mvcc.storeReaderC s γ ∗ mvcc.hashErrOk err }}

end spec

end EtcdGrove
end Perennial
