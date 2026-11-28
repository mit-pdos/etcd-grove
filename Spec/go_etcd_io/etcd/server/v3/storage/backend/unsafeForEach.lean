/-
`unsafeForEach` (the backend, `batch_tx.go`). `unsafeForEach(bucket, visitor)` over a bucket of bbolt's
transaction `tx`, read or write (the walk holds it at a share `q`, all of it for the write transaction, at its view `T`): the visitor on each entry of the bucket in key order (none
if the transaction has no such bucket), stopped by its first error.
Lean-first (no Rocq counterpart); auth-schema-srv A2 (`notes/auth-schema-srv-a2-draft.md` §4); over lean's
bbolt vocabulary and the proved `Bucket.ForEach` since the port (`notes/auth-schema-srv-port-scope.md` §2.B).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBackend

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage.backend backend

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- `unsafeForEach(bucket, visitor)` (etcd-io/etcd#22215: the bucket's handle, not the transaction and the
bucket's name) on a bucket `b` named `n` of bbolt's transaction `tx` of the database `γd`, held at the share
`q` at the view `T`, as `Tx.Bucket` returns it (nil if `T` has no such bucket): for the caller's invariant
`I` (over the number of entries visited) and error resource `E`, given the visitor's spec on the bucket's
`i`-th entry, the visitor on each entry in key order, stopped by its first error. -/
abbrev backend.unsafeForEach.spec : Prop :=
  ∀ (tx : Loc) (γd : DBNames) (q : Qp) (T : bbolt.TxView) (b : Loc) (n : GoString)
    (fn : GoFunc) (I : Nat → IProp GF) (E : Nat → GoInterface → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      txLive tx γd q T ∗
      ((⌜T.cur.lookup n = none ∧ b = Loc.null⌝) ∨
       (⌜T.cur.lookup n ≠ none ∧ b ≠ Loc.null⌝ ∗ wBkt tx γd b n (T.gen n))) ∗ I 0 ∗
      □ (∀ (i : Nat) (e : Ent) (k v : GoSlice), ⌜(bktEnts (bktOf T.cur n))[i]? = some e⌝ →
          {{ I i ∗ txLive tx γd q T ∗ ⌜k ≠ slice.nil⌝ ∗ txBytes tx γd k e.1 ∗ txBytes tx γd v e.2 }}
            (App (App (Val #fn) (Val #k)) (Val #v))
          {{ (err : GoInterface), RET #err; txLive tx γd q T ∗
              ((⌜err = GoInterface.nil⌝ ∗ I (i + 1)) ∨ (⌜err ≠ GoInterface.nil⌝ ∗ E i err)) }}) }}
    (App (App (Val (@! unsafeForEach)) (Val #b)) (Val #fn))
  {{ (err : GoInterface), RET #err; txLive tx γd q T ∗
      ((⌜err = GoInterface.nil⌝ ∗ I (bktEnts (bktOf T.cur n)).length) ∨
       (∃ i : Nat, ⌜err ≠ GoInterface.nil ∧ i < (bktEnts (bktOf T.cur n)).length⌝ ∗
          E i err)) }}

end spec

end EtcdGrove
end Perennial
