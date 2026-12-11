/-
`storeTxnRead__End` (kvstore_txn.go). Lean-first (no Rocq counterpart); see `InvStore.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.InvStore
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.TxnBare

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

/-- `tr.End()` ends the read transaction at `tr` (the `RUnlock` of its reader and of `s.mu`, held
at the compaction revision `crev` the transaction observed): the transaction's tokens are the
caller's again (`storeReaderC`, its reader's token gone), with the reader's tag `Z` (2026-10-13,
unit 6a). The readers' statement (`crev = -1`, `Z = crevFrozen γ`: `storeReader`) is `specR`,
a corollary (`spec_R`, `ReaderSpecs.lean`). -/
abbrev mvcc.storeTxnRead.End.spec : Prop :=
  ∀ (tr s trace ti : Loc) (rt : GoInterfaceOk) (γ : mvcc.StoreNames) (log : mvcc.Log) (rev : w64)
    (crev : Int) (Z : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      mvcc.isStore s γ ∗ mvcc.storeTxnReadIs tr s rt trace γ log rev crev Z ∗ mvcc.txReader γ rt log ∗
      mvcc.muHeld s γ crev ti ∗
      sync.ownRWMutex (mvcc.revMuAddr s) (mvcc.revMuInv s γ) ∗ mvcc.idxReader ti γ.idx }}
    (App (Val (tr @!! go.GoType.PointerType storeTxnRead.ty @!! go!"End")) (Val #()))
  {{ RET #(); mvcc.storeReaderC s γ ∗ □ Z }}

/-- **`End()` of a lock-only read transaction** (M6b-1, 2026-12-10; `TxnBare.lean`): the read
transaction's lock held (`H`) is unlocked by its `RUnlock`, back to the level-`0` token, and `s.mu`'s
part, with the writer's deposit ghost's part whole (no slot of the readers' pool was out), goes back
to `s.mu`; its slot is returned. -/
abbrev mvcc.storeTxnRead.End.specBare : Prop :=
  ∀ (tr s trace ti : Loc) (rt : GoInterfaceOk) (γ : mvcc.StoreNames) (log : mvcc.Log) (rev : w64)
    (crev : Int) (H : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      mvcc.storeTxnReadIs tr s rt trace γ log rev crev iprop(True) ∗ H ∗
      mvcc.bareUnlock rt H ∗
      mvcc.muHeld s γ crev ti ∗ ghostVar γ.wr sync.rfrac () }}
    (App (Val (tr @!! go.GoType.PointerType storeTxnRead.ty @!! go!"End")) (Val #()))
  {{ RET #(); sync.ownRWMutex (mvcc.muAddr s) (mvcc.muInv s γ) ∗ levelTok 0 }}

end spec

end EtcdGrove
end Perennial
