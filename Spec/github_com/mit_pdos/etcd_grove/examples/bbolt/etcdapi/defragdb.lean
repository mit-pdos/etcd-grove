/- Lean-first (no Rocq counterpart).

`defragdb(odb, tmpdb, limit)`: etcd's `defragdb` (`backend.defragdb`), the copy of the database `odb` into the
fresh database `tmpdb` (W5, `server.defrag`'s step). In one read transaction of `odb` (at its level: the
caller lends its `levelTok`, given back by the deferred `rollback`) it walks the root's buckets in order, creates
each in `tmpdb` and puts each of its entries there, committing `tmpdb`'s write transaction and beginning
another after every `limit` entries; then commits. The caller holds a share `q` of `odb`'s committed data `D` at
its version `ν` (unchanged: the read update is the caller's own share) and all of `tmpdb`'s, empty. It also
holds all of `tmpdb`'s writer right (`boltWr γt 1 false`, R4-A: `Open`'s), which each `Begin(true)` takes and each
`Commit`/`rollback` gives back unsynced (`txWr_agree` recovers the share), given back for the caller's `tmpdb.Sync()`. Every name
and key of `D` fits bbolt's limits (`dataFits`): then `tx.Bucket(next)` finds every root name (a bucket's,
`rootCurEnts`), and `CreateBucketIfNotExists` and `Put` never fail, so the three panics are unreachable. Outcome:
`nil` and `tmpdb` holding `D`; or an error (a `Begin` or `Commit` of `tmpdb` failed: bbolt's specs do not
exclude it) and `tmpdb` holding some data, which the caller discards (`defrag` answers `codeErr`). `limit` is
any: it only decides where the commits fall.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.SrvDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI
open bbolt (Data BktData BoltEnt bktEnts)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]

/-- See the file header. -/
abbrev defragdb.spec : Prop :=
  ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] (odb tmpdb : Loc) (γo γt : bbolt.BoltName)
    (q : Qp) (D : Data) (ν : Nat) (limit : w64),
  dataFits D →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi ∗
      bbolt.isBolt odb γo ∗ bbolt.boltStateV γo q D ν ∗ levelTok γo.lvl ∗
      bbolt.isBolt tmpdb γt ∗ bbolt.boltState γt 1 ∅ ∗ bbolt.boltWr γt 1 false }}
    (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.defragdb)) (Val #odb))
      (Val #tmpdb)) (Val #limit))
  {{ (err : GoInterface), RET #err; bbolt.boltStateV γo q D ν ∗ levelTok γo.lvl ∗ bbolt.boltWr γt 1 false ∗
      ((⌜err = GoInterface.nil⌝ ∗ bbolt.boltState γt 1 D) ∨
       (⌜err ≠ GoInterface.nil⌝ ∗ ∃ Dt : Data, bbolt.boltState γt 1 Dt)) }}

end spec

end bbolt_etcdapi
end EtcdGrove
end Perennial
