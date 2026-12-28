/- A read transaction's ForEach returns a non-nil value slice for every
entry in a plain bucket, including an empty value. -/
module
public import Spec.go_etcd_io.bbolt.Bucket__ForEach
import Proof.go_etcd_io.bbolt.Link

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.bbolt
open Fs Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [go_etcd_io.bbolt.Assumptions]

/-- This applies to a read transaction on either kind of database.
The root cursor's nested buckets are excluded by starting at a bucket handle. -/
theorem Bucket.wp_ForEachReader (tx : Loc) (γ : BoltName) (q : Qp) (T : TxView)
    (b : Loc) (n : GoString) (m : BktData) (fn : GoFunc) (I : Nat → IProp GF)
    (E : Nat → GoInterface → IProp GF) (hro : T.rw = false) :
  {{ boltTx (GF := GF) tx γ q T ∗ boltBkt tx γ b n (T.gen n) ∗ ⌜T.cur.lookup n = some m⌝ ∗ I 0 ∗
      □ (∀ (i : Nat) (k v : GoSlice),
          {{ ⌜i < (bktEnts m).length⌝ ∗ ⌜v ≠ slice.nil⌝ ∗ I i ∗ curAt tx γ (bktEnts m) i k v ∗ boltTx tx γ q T }}
            (App (App (Val #fn) (Val #k)) (Val #v))
          {{ (err : GoInterface), RET #err; boltTx tx γ q T ∗
              ((⌜err = interface.nil⌝ ∗ I (i + 1)) ∨ (⌜err ≠ interface.nil⌝ ∗ E i err)) }}) }}
    (App (Val (b @!! go.GoType.PointerType Bucket.ty @!! go!"ForEach")) (Val #fn))
  {{ (err : GoInterface), RET #err; boltTx tx γ q T ∗
      ((⌜err = interface.nil⌝ ∗ I (bktEnts m).length) ∨
       (∃ i : Nat, ⌜err ≠ interface.nil ∧ i < (bktEnts m).length⌝ ∗ E i err)) }} :=
  Bucket.ForEach.wp_proofWith true tx γ q T b n m fn I E
    (Bucket.Cursor.wp_proofBkt true Bucket.wp_Cursor_i tx γ q T b n m)
    (fun c => Cursor.First.wp_proofReader internal.common.wp_Assert Cursor.wp_first_r
      tx c γ q T (bktEnts m) none hro true)
    (fun c p => Cursor.Next.wp_proofReader internal.common.wp_Assert Cursor.wp_next_r Cursor.wp_next_r0
      tx c γ q T (bktEnts m) (some p) hro true)

end Perennial.EtcdGrove.bbolt
