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
the bulk copy needs (`defragKeysOk`, 2a-bis B4 (c); the defragmentation's fields are `isBackend`'s, `defragFldOk`), the
path claim on the database's file `bPath γ.db path` (the rename moves it to the new file), the
plain mode's tag `bModeTag γ none` (**interim**, plain mode only: landing 2b removes it, the crash swap; ledger
2026-12-18) and the file's directory with the free temporary names (`dfgDir`, `createDefragTmpDB`'s). Post: all
back, every temporary name back (a later defragmentation needs them all), at some history (a failed defragmentation's file removed or left). Every view (batch,
readers', committed, durable) unchanged: the frame says it (the views are the invariant's). Lean-first (no Rocq
counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.DefragOk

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
    (Hk : Data → IProp GF) (b : Loc) (qo : Qp) (path : GoString) (j : Ino) (h : NamesH),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isBackendS γ P W Pk Pkh Sv b Pr Hk ∗ bOpen γ qo ∗ wbTok γ ∗ wbTok γ ∗ wbTok γ ∗ levelTok 0 ∗ rdTok γ P b ∗ defragKeysOk γ P ∗ defragRes γ P b ∗
      bPath γ.db path ∗ bFile γ path ∗ bModeTag γ none ∗ dfgDir path j h }}
    (App (Val (b @!! go.GoType.PointerType backend.ty @!! go!"defragNonBlocking")) (Val #()))
  {{ (err : GoInterface), RET #err; bOpen γ qo ∗ levelTok 0 ∗ rdTok γ P b ∗ defragRes γ P b ∗ bPath γ.db path ∗
      ∃ h' : NamesH, dfgDir path j h' }}

end spec

end EtcdGrove
end Perennial
