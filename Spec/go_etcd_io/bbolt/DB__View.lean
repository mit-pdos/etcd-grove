/-
`DB.View` (bbolt): its spec in bbolt's API (the vocabulary in `Spec/go_etcd_io/bbolt/Api.lean`).
B2 of `notes/bbolt-etcdapi-gap.md` (2026-12-06; approved by coordinator-E, #88 7449895886). Proof:
`Proof/go_etcd_io/bbolt/DB__View.lean`. `SpecPlan/Spec/go_etcd_io/bbolt/DB__View.lean` converged on it
(the callback's fraction, below; ledger 2026-12-06).

**Go** (`db.go`, the fork's `View`): `t, err := db.Begin(false)`; on an error, return it; else defer a
`rollback` if `t.db != nil`; `t.managed = true`; `err = fn(t)`; `t.managed = false`; on `fn`'s error,
`_ = t.Rollback()` and return it; else `return t.Rollback()` (nil).

**Users.** etcd's `backend.Hash` and `hashBucketUpToKey` (`backend.go`: the root cursor, `Tx.Bucket`,
`Bucket.ForEach`, `Bucket.Cursor`); the workload `examples/bbolt/etcdapi` (`server.view`, and the
snapshot's `sdb.View` at `nc = false`).

**The callback's half.** `fn` gets half of the read transaction (`boltTx tx γ ½ (ro D)`), `View` keeps
the other half: `fn` can do every read (each reader spec takes any fraction) but not `Rollback`, which
takes the whole and panics on a managed transaction (`common.Assert(!tx.managed, …)`); a read
transaction is never committed. D10 of `notes/bbolt-spec-decisions.md` proposed this shape. SpecPlan
instead gives the whole transaction with a `managed` flag in `TxView` and a premise
`T.managed = false` on `Commit`/`Rollback`, which would change those frozen statements and their
callers; for a read transaction the two are equally strong (no reader operation needs the whole), so
the draft keeps the half. (`DB.Update`, not specified, needs the flag: its callback must write.)
-/
module

public import Spec.go_etcd_io.bbolt.Api
public import Spec.go_etcd_io.bbolt.ApiCrash
public import Spec.fmt.ErrorOk

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Fs

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.bbolt.Assumptions]

/-- `db.View(fn)`, from any goroutine: `DB.Begin(false)`'s read with `fn` run inside it.
- The caller lends its `levelTok γ.lvl` (the transaction's reader slot, given back by `View`'s own
  `Rollback`) and a read update `P`, fired at `Begin`'s linearization point at the snapshot `D` of
  version `ν` (crash-aware with `nc = true`, as `DB.Begin.spec`).
- `fn` is called once, on the fresh transaction `tx` of `db` (`txDB`), with half of it at the view
  `TxView.ro D`, the update's `P (D, ν)` and the synced mark of `ν` (as `Begin(false)` gives them); it
  must return the half (so every goroutine it lent a share to is done) and its error `err` with the
  caller's `R err`.
- `View` returns `fn`'s error (its own `Rollback` returns nil), with `R err`; or, if `Begin` failed
  (the database closed, or its mapping lost), `fn` is not called and `Begin`'s error comes back (`fmt`
  formats it) with the update.
Either way the `levelTok γ.lvl` comes back. The margin: `fn` must not panic (`View` re-raises a panic
after its deferred rollback; a WP excludes it). -/
abbrev DB.View.spec : Prop :=
  ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (nc : Bool) (db : Loc) (γ : BoltName) (fn : GoFunc)
    (P : Data × Nat → IProp GF) (R : GoInterface → IProp GF),
  {{ isBolt (GF := GF) db γ ∗ levelTok γ.lvl ∗
      ncAUd nc (fun P' => iprop(AU <{ ∃∃ (q : Qp) (D : Data) (ν : Nat), boltStateV γ q D ν }> @ ⊤ \ ↑γ.ns, ∅
        <{ boltStateV γ q D ν, COMM P' (D, ν) }>)) P ∗
      (∀ (tx : Loc) (D : Data) (ν : Nat),
        txDB tx γ db -∗ boltTx tx γ (1 : Qp).half (TxView.ro D) -∗ P (D, ν) -∗ boltSynced γ ν -∗
        WP (App (Val #fn) (Val #tx)) {{ v, ∃ err : GoInterface, ⌜v = #err⌝ ∗
          boltTx tx γ (1 : Qp).half (TxView.ro D) ∗ R err }}) }}
    (App (Val (db @!! go.GoType.PointerType DB.ty @!! go!"View")) (Val #fn))
  {{ (err : GoInterface), RET #err; levelTok γ.lvl ∗
      (R err ∨
       (⌜err ≠ GoInterface.nil⌝ ∗ fmtErrorOk err ∗
        ncAUd nc (fun P' => iprop(AU <{ ∃∃ (q : Qp) (D : Data) (ν : Nat), boltStateV γ q D ν }> @ ⊤ \ ↑γ.ns, ∅
          <{ boltStateV γ q D ν, COMM P' (D, ν) }>)) P)) }}

end spec

end bbolt
end EtcdGrove
end Perennial
