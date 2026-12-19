/-
`(*hashStorage).Hashes()` (`hash.go`): a copy of the stored hashes, made under `hashMu`'s read lock.
Lean-first (no Rocq counterpart); #99 (2026-12-19), for the corruption checker's `CompactHashCheck`
(`hasherAdapter.Hashes`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.HashDefs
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

/-- `hp.Hashes()` of the hash storage `hp` (`hashStorageOk`), under the thread bound `hp.hashMu`'s
reader counter needs, with a level-0 token (for a reader slot of `hp.hashMu`, from the hash storage's
pool, as `HashByRev`), given back: it returns a fresh slice (owned, with its elements) of hashes each
certified by a compaction (`hashCache a`: every entry a `storedHash`, a digest of a notified prefix,
at a revision already compacted). -/
abbrev mvcc.hashStorage.Hashes.spec : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 30)] (hp : Loc) (a : mvcc.api.AbsNames),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      mvcc.hashStorageOk hp a ∗ levelTok 0 }}
    (App (Val (hp @!! go.GoType.PointerType hashStorage.ty @!! go!"Hashes")) (Val #()))
  {{ (sl : GoSlice), RET #sl;
      levelTok 0 ∗ ∃ xs : List KeyValueHash, sl ↦* xs ∗ mvcc.api.hashCache a xs }}

end spec

end EtcdGrove
end Perennial
