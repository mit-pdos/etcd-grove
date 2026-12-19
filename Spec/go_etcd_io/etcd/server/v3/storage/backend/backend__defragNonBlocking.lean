/-
`b.defragNonBlocking()` (`backend.go:705`; #92 landing 2a, plain mode): under `safeRangeDeleteMu`'s write lock,
it creates the temporary database, bulk-copies a read transaction's data (`defragdbAndTrackLastKeys`), then under the
batch lock, `b.mu`'s write lock and `readTx`'s commits and stops the interval (the keep-open stop), catches up
(`catchUpDefrag`) and finishes (`finishDefrag`), or on an error removes the temporary database (and begins the
transactions again). The shape of `defragBlocking.spec` (`defrag` dispatches to either). Called by `defrag` holding
`b.defragMu`, whose resource `defragRes` (the locks' slots, `safeRangeDeleteMu`'s among them) it holds and gives
back. Statement only (stated for `defrag`'s proof; its proof is the non-blocking sub-task's).

Pre: the backend at its held resources (`isBackendS`), a share of the open flag (`bOpen`) and a write-back
tokens (three `wbTok`s, spent: `ForceCommit`'s, the keep-open stop's payment and the `Unlock`'s; ledger 2026-12-18), the safe-range keys' facts
the bulk copy needs (`defragKeysOk`, 2a-bis B4 (c); the defragmentation's fields are `isBackend`'s, `defragFldOk`), (#92 landing 2b-3 stage 3b, either mode; ledger 2026-12-19 "landing 2b-3 stage
3b") the backend's mode `md`, its commit invariant (`cmtInvMH`, at `isBackendS`'s `Pkh`/`Hk`) and tag, the path claim on
the database's file by the mode (`dfPathC`: plain, the whole claim `bPathQ γ.db path 1 J`, which `bPath` is at some `J`;
crash, code's half and the caller's hook `dfHookK`, `DefragHook.lean`; the rename moves it to the new file), given back
as `dfPathOut` (plain the whole claim, crash code's half and the returned permit), and the file's directory with the free temporary names (`dfgDir`, `createDefragTmpDB`'s). Post: all
back, every temporary name back (a later defragmentation needs them all), at some history (a failed defragmentation's file removed or left). Every view (batch,
readers', committed, durable) unchanged: the frame says it (the views are the invariant's). (#92 row 6a) The reader slot from the backend's pool (`rdPool`), borrowed with the level-0 token only around
`b.db`'s read (`backend.go:720`), so the bulk copy's `Begin` has the level-0 token. Lean-first (no Rocq
counterpart).
-/
module

public import Proof.errors.StorageError
public import Spec.fmt.ErrorOk

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.DefragOk
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.DefragHook
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RdPool

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Fs go_etcd_io.etcd.server.v3.storage.backend backend

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- See the file header. -/
abbrev backend.backend.defragNonBlocking.spec : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 30 - 1)] [ReceiptBoundLe GF (2 ^ 63)]
    (γ : BNames) (P : BParams) (W Pk Pkh Sv : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (Hk : Data → IProp GF) (md : BMode hlc GF) (U : IProp GF) (b : Loc) (qo : Qp) (path : GoString) (J j : Ino)
    (h : NamesH),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isBackendS γ P W Pk Pkh Sv b Pr Hk ∗ cmtInvMH γ P W Pk Pkh Pr md Hk ∗ bModeTag γ md.tagOf ∗
      bOpen γ qo ∗ wbTok γ ∗ wbTok γ ∗ wbTok γ ∗ levelTok 0 ∗ rdPool γ P b ∗ defragKeysOk γ P ∗ defragRes γ P b ∗
      dfPathC γ md path J U ∗ bFile γ path ∗ dfgDirM md.tagOf.isSome path j h }}
    (App (Val (b @!! go.GoType.PointerType backend.ty @!! go!"defragNonBlocking")) (Val #()))
  {{ (err : GoInterface), RET #err; storageErrOrNil err ∗ bOpen γ qo ∗ levelTok 0 ∗ defragRes γ P b ∗ dfPathOut γ md path J U ∗
      ∃ h' : NamesH, dfgDirM md.tagOf.isSome path j h' }}

end spec

end EtcdGrove
end Perennial
