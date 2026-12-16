/-
`unsafeHashByRev(tx, compactRevision, revision, keep, exactKeep)` (`hash.go:34-42`): a hasher over the `Key`
bucket's entries the read transaction walks. Lean-first (no Rocq counterpart); #85 (2026-12-04), for
the peer handler `/members/hashkv` (`store.hashByRev`'s callee).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.HashByRevDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage.mvcc

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- `unsafeHashByRev(tx, prev, rev, keep, exactKeep)` (`exactKeep` any: the fork's 319645612, etcd-io/etcd
PR #22515, only filters the hashed revisions differently, and the hash's value is not stated), over a read transaction that walks the `Key` bucket's
entries `es` under its token `Tok` (`keyForEach`; the token since the backend-model predicate stage,
2026-12-05: the real backend walks only a held reader), every key one `BytesToBucketKey` accepts (`bucketKeyOk`: the hasher
decodes each), and the map `keep` at any fraction (given back): it returns (some hash, the walk's
error, `nil`: the hasher's visitor never fails; stated since the late-reader stage, 2026-12-05, for
`store.hashByRev`'s `hashErrOk`). The hash's value is not stated (no client of the spec reads it yet). -/
abbrev mvcc.unsafeHashByRev.spec : Prop :=
  ∀ (tx : GoInterface) (Tok : IProp GF) (es : List (GoString × GoString)) (prev rev : w64)
    (keep : GoMap) (exactKeep : Bool) (dq : DFrac) (K : GMap Revision Unit),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      mvcc.keyForEach tx Tok es ∗ ⌜∀ e ∈ es, mvcc.bucketKeyOk e.1⌝ ∗ Tok ∗ ownMap keep dq K }}
    (App (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.mvcc.unsafeHashByRev))
      (Val #tx)) (Val #prev)) (Val #rev)) (Val #keep)) (Val #exactKeep))
  {{ (r : KeyValueHash) (err : GoInterface), RET (PairV #r #err); ⌜err = GoInterface.nil⌝ ∗ Tok ∗
      ownMap keep dq K }}

end spec

end EtcdGrove
end Perennial
