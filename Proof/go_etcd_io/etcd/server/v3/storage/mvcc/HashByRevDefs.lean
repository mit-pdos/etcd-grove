/-
**What `unsafeHashByRev` needs of its read transaction** (#85, 2026-12-04, for the peer handler
`/members/hashkv`'s chain `hashStorage.HashByRev` -> `store.hashByRev` -> `unsafeHashByRev`).
Lean-first (no Rocq counterpart). No trusted text: a definition.

* `keyForEach tx es`: the read transaction `tx` (a `backend.UnsafeReader`), walked over the `Key`
  bucket (`UnsafeForEach(schema.Key, fn)`), calls the visitor on the entries `es` in order, each
  key and value in slices it lends the visitor at some fraction (taken back when the visitor
  returns), and stops at the first error the visitor returns, under the read transaction's token
  `Tok` (taken and given back: the real backend walks only a held reader; the backend-model predicate
  stage, 2026-12-05). The store's viewless read transaction gives it (`metaReadTx`, `InvStore.lean`),
  with every key a revision key (the backend's `KV`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.HashDefs
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage.mvcc

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **`tx.UnsafeForEach(schema.Key, fn)` walks the entries `es`** (persistent; see the file
header): under the token `Tok`, the visitor on the `i`-th entry `(k, v)`, its slices lent at some
fractions and given back, from `I i` to `I (i + 1)` (no error) or `E i err` (an error, which stops
the walk). -/
def mvcc.keyForEach (tx : GoInterface) (Tok : IProp GF) (es : List (GoString × GoString)) : IProp GF :=
  iprop(∃ ti : GoInterfaceOk, ⌜tx = GoInterface.ok ti⌝ ∗
    □ ∀ (b : GoInterface) (I : Nat → IProp GF) (E : Nat → GoInterface → IProp GF) (fn : GoFunc),
      {{ globalAddr go_etcd_io.etcd.server.v3.storage.schema.Key ↦□ b ∗ Tok ∗ I 0 ∗
          □ (∀ (i : Nat) (k v : GoString) (ks vs : GoSlice) (dk dv : DFrac), ⌜es[i]? = some (k, v)⌝ →
            {{ I i ∗ ks ↦*{dk} k ∗ vs ↦*{dv} v }} (App (App (Val #fn) (Val #ks)) (Val #vs))
            {{ (err : GoInterface), RET #err; ks ↦*{dk} k ∗ vs ↦*{dv} v ∗
                ((⌜err = GoInterface.nil⌝ ∗ I (i + 1)) ∨ (⌜err ≠ GoInterface.nil⌝ ∗ E i err)) }}) }}
        (App (App (Val #(methods ti.ty go!"UnsafeForEach" ti.v)) (Val #b)) (Val #fn))
      {{ (err : GoInterface), RET #err; Tok ∗
          ((⌜err = GoInterface.nil⌝ ∗ I es.length) ∨
           (∃ i : Nat, ⌜err ≠ GoInterface.nil ∧ i < es.length⌝ ∗ E i err)) }})

instance mvcc.keyForEach_persistent (tx : GoInterface) (Tok : IProp GF)
    (es : List (GoString × GoString)) : Persistent (mvcc.keyForEach (GF := GF) tx Tok es) := by
  unfold mvcc.keyForEach; infer_instance

end defs

end EtcdGrove
end Perennial
