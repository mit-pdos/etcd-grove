/-
`unsafeHashByRev(tx, compactRevision, revision, keep, exactKeep)` (`hash.go:33-42`): a hasher over the `Key`
bucket's entries the read transaction walks. Lean-first (no Rocq counterpart); #85 (2026-12-04), for
the peer handler `/members/hashkv` (`store.hashByRev`'s callee).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.HashByRevDefs
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.HashInputBridge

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

/-- The visitor digests the transaction's `Key` bucket entries in order under
`Tok`. It never fails. The resulting hash records both revisions and the
checksum of the bucket name followed by the bytes selected by the hasher.
The byte-level statement works for every input revision and keep map. -/
abbrev mvcc.unsafeHashByRev.spec : Prop :=
  ∀ (tx : GoInterface) (Tok : IProp GF) (es : List (GoString × GoString)) (prev rev : w64)
    (keep : GoMap) (exactKeep : Bool) (dq : DFrac) (K : GMap Revision Unit),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      mvcc.keyForEach tx Tok es ∗ ⌜∀ e ∈ es, mvcc.bucketKeyOk e.1⌝ ∗ Tok ∗ ownMap keep dq K }}
    (App (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.mvcc.unsafeHashByRev))
      (Val #tx)) (Val #prev)) (Val #rev)) (Val #keep)) (Val #exactKeep))
  {{ (r : KeyValueHash) (err : GoInterface), RET (PairV #r #err); ⌜err = GoInterface.nil⌝ ∗ Tok ∗
      ownMap keep dq K ∗
      ⌜r.CompactRevision' = prev ∧ r.Revision' = rev ∧
        ∃ h : kvHasher, h.compactRevision' = prev ∧ h.revision' = rev ∧ h.keep' = keep ∧
          h.exactKeep' = exactKeep ∧
          r.Hash' = _root_.Perennial.hash.crc32.crc32c 0#32
            ((go!"key" : List w8) ++ mvcc.kvHashBytes h K es)⌝ }}

end spec

end EtcdGrove
end Perennial
