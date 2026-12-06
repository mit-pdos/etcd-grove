/-
`Tx.Cursor` (bbolt): its spec in bbolt's API (the vocabulary in `Spec/go_etcd_io/bbolt/Api.lean`).
DRAFT (B3 of `notes/bbolt-etcdapi-gap.md`, 2026-12-06, statement only, for approval): no proof yet.
Converging on `SpecPlan/Spec/go_etcd_io/bbolt/Tx__Cursor.lean` (the same triple; SpecPlan's cursor
names the root's handle over its path vocabulary, which the main tree's flat `Data` has no use for).

**Go** (`tx.go`): `return tx.root.Cursor()`, the root bucket's cursor (`Bucket.Cursor`: the
statistics' atomic add, a fresh `Cursor` on `tx.root`). Its moves are `Cursor`'s, and return each
top-level bucket's name with a nil value (the root holds buckets only: `bucketLeafFlag`).

**Users.** etcd's `backend.Hash` (in a `View`) and `defragdb` (in `odb.Begin(false)`), each walking
the root with `First`/`Next` and opening each name with `Tx.Bucket`; the workload
`examples/bbolt/etcdapi` (`hashRead`, also in writable transactions, and `defragdb`).

The cursor is a `boltCur` over `rootCurEnts T.cur`, so every existing cursor spec (`First`, `Next`,
`Seek`, `Last`, `Prev`) applies to it unchanged (one spec per function): their proofs gain the root's
case.
-/
module

public import Spec.go_etcd_io.bbolt.Api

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

/-- `tx.Cursor()`, any fraction of either kind of transaction: a cursor over the root, whose entries
are the bucket names of the view now in key order, each with the empty value (`rootCurEnts`: Go
returns nil, which holds the empty string), not positioned. -/
abbrev Tx.Cursor.spec : Prop :=
  ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (tx : Loc) (γ : BoltName) (q : Qp) (T : TxView),
  {{ boltTx (GF := GF) tx γ q T }}
    (App (Val (tx @!! go.GoType.PointerType Tx.ty @!! go!"Cursor")) (Val #()))
  {{ (c : Loc), RET #c; boltTx tx γ q T ∗ boltCur tx γ c T (rootCurEnts T.cur) none }}

end spec

end bbolt
end EtcdGrove
end Perennial
