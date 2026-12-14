/-
`(*BackendHooks).OnPreCommitUnsafe(tx)` (`server/storage/hooks.go`). Lean-first (no Rocq
counterpart); see `Proof/go_etcd_io/etcd/server/v3/storage/InvHooks.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.InvHooks

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage backend storage

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]

/-- **The server's pre-commit hook** `bh.OnPreCommitUnsafe(tx)`, on the backend's batch
transaction `t` held in the hook's window (`hookPre`), with the hooks' resource `Pk`: if the
indexer's save is a hook step leaving room for one put (`saveSpec`), the whole hook is a hook
step (the `confState` save, when dirty, is one put into `Meta`). The backend is needed only
after the call's first step (`▷ isBackend`, and so the indexer's save, `▷ saveSpec`): the
backend's own contract (`hooksSpec`, inside `isBackend`) is then derivable by Löb induction
(`isBackend_of_hooks`). (I-L step 5b, ledger 2026-12-12) The batch lock's view-indexed resource `Pl` is lent to the
hook and given back at the view it leaves (`hookStep` keeps `rbData`), and the hook returns the indexer save's
certificate `□ Hk st1.S` at the data `st1` the save left, with the hook's actual last step from it (none, or the
`confState` put of some `vb`): the caller discharges its certificate at the final data with the actual conf write
(ledger 2026-12-12, step 5b addendum). -/
abbrev storage.BackendHooks.OnPreCommitUnsafe.spec : Prop :=
  ∀ (γ : BNames) (P : BParams) (W Pk : IProp GF) (Pr Pl : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF)
    (b t bh : Loc) (ix : GoInterfaceOk) (lg : Loc)
    (st : BSess) (X Y : IProp GF) (stop : Bool) (m u : Nat),
  hooksParams P →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackendHooks bh ix lg ∗ ▷ saveReq γ P Pk b t ix X Y Pl Hk ∗ ▷ isBackend γ P W Pk b Pr ∗
      bF go!"batchTx" b ↦□ t ∗ batchLocked γ P b st ∗ Pk ∗ X ∗ Pl (rbData P st.S) ∗ ⌜hookPre P st⌝ ∗
      payIn γ st stop m u }}
    (App (Val (bh @!! go.GoType.PointerType BackendHooks.ty @!! go!"OnPreCommitUnsafe"))
      (Val #(interface.mkOk (go.GoType.PointerType
        go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty) #t)))
  {{ RET #(); ∃ st' : BSess, batchLocked γ P b st' ∗ Pk ∗ Y ∗ Pl (rbData P st'.S) ∗
      (∃ st1 : BSess, □ Hk st1.S ∗
        ⌜st' = st1 ∨ ∃ vb : GoString, st' = st1.put mvcc.metaBI schema.confStateKeyBytes vb false⌝) ∗
      payIn γ st stop m u ∗ ⌜hookStep P st st'⌝ }}

/-- I-B, I-F. The hook writes a configuration only after release. The save is inert at a fresh zero index. -/
abbrev storage.BackendHooks.OnPreCommitUnsafe.specG : Prop :=
  ∀ (R : IProp GF) (γ : BNames) (P : BParams) (W Pk : IProp GF) (Pr Pl : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF)
    (b t bh : Loc) (ix : GoInterfaceOk) (lg : Loc)
    (st : BSess) (X Y : IProp GF) (stop : Bool) (m u : Nat),
  hooksParams P →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackendHooksG R bh ix lg ∗ ▷ saveReq γ P Pk b t ix X Y Pl Hk ∗ ▷ □ (□ R -∗ isBackend γ P W Pk b Pr) ∗
      bF go!"batchTx" b ↦□ t ∗ batchLocked γ P b st ∗ Pk ∗ X ∗ Pl (rbData P st.S) ∗ ⌜hookPre P st⌝ ∗
      payIn γ st stop m u }}
    (App (Val (bh @!! go.GoType.PointerType BackendHooks.ty @!! go!"OnPreCommitUnsafe"))
      (Val #(interface.mkOk (go.GoType.PointerType
        go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty) #t)))
  {{ RET #(); ∃ st' : BSess, batchLocked γ P b st' ∗ Pk ∗ Y ∗ Pl (rbData P st'.S) ∗
      (∃ st1 : BSess, □ Hk st1.S ∗ ⌜saveAtZero st st1⌝ ∗ (⌜st' = st1⌝ ∨ □ R) ∗
        ⌜st' = st1 ∨ ∃ vb : GoString, st' = st1.put mvcc.metaBI schema.confStateKeyBytes vb false⌝) ∗
      payIn γ st stop m u ∗ ⌜hookStep P st st'⌝ }}

/-- I-L. The backend uses Pk for UnsafePut. The save can frame Pa and transform X into Y
while the mutex is held. In particular X can be the ordinary lock resource and Y the form
held between the save and commit. Taking Pa = Pk recovers specG. -/
abbrev storage.BackendHooks.OnPreCommitUnsafe.specGH : Prop :=
  ∀ (R : IProp GF) (γ : BNames) (P : BParams) (W Pk Pa : IProp GF) (Pr Pl : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF)
    (b t bh : Loc) (ix : GoInterfaceOk) (lg : Loc)
    (st : BSess) (X Y : IProp GF) (stop : Bool) (m u : Nat),
  hooksParams P →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackendHooksG R bh ix lg ∗ ▷ saveReq γ P Pa b t ix X Y Pl Hk ∗ ▷ □ (□ R -∗ isBackend γ P W Pk b Pr) ∗
      bF go!"batchTx" b ↦□ t ∗ batchLocked γ P b st ∗ Pa ∗ X ∗ Pl (rbData P st.S) ∗ ⌜hookPre P st⌝ ∗
      payIn γ st stop m u }}
    (App (Val (bh @!! go.GoType.PointerType BackendHooks.ty @!! go!"OnPreCommitUnsafe"))
      (Val #(interface.mkOk (go.GoType.PointerType
        go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty) #t)))
  {{ RET #(); ∃ st' : BSess, batchLocked γ P b st' ∗ Pa ∗ Y ∗ Pl (rbData P st'.S) ∗
      (∃ st1 : BSess, □ Hk st1.S ∗ ⌜saveAtZero st st1⌝ ∗ (⌜st' = st1⌝ ∨ □ R) ∗
        ⌜st' = st1 ∨ ∃ vb : GoString, st' = st1.put mvcc.metaBI schema.confStateKeyBytes vb false⌝) ∗
      payIn γ st stop m u ∗ ⌜hookStep P st st'⌝ }}

end spec

end EtcdGrove
end Perennial
