/- Only the transaction and watch operations that the recipes call. -/
module

public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.InvRecipesQueue
public import Proof.go_etcd_io.etcd.client.v3.InvKVConn

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.recipes

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.client.v3.experimental.recipes go_etcd_io.etcd.api.v3
open go_etcd_io.etcd.cache.v3 (statusErrOk)

inductive queueWrite (lease : w64) : TxnModel → Prop
  | put (key val : GoString) : queueWrite lease (newKeyTxn key val lease)
  | del (key : GoString) (rev : w64) : queueWrite lease (deleteRevTxn key rev)

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [EM : EtcdModel GF] [go.Semantics]
variable [go_etcd_io.etcd.client.v3.experimental.recipes.Assumptions]

/-- If and Then build the transaction. Commit preserves the concrete client error. -/
def queueBuilder (t : GoInterfaceOk) (pfx : GoString) (lease : w64) (B : TxnBuild → IProp GF) :
    IProp GF :=
  iprop(
    (□ ∀ (b : TxnBuild) (sl : GoSlice) (ms : List CmpModel),
      {{ B b ∗ cmpsAt sl ms ∗ ⌜b.cif = false ∧ b.cthen = false ∧ b.celse = false⌝ }}
        (App (Val #(methods t.ty go!"If" t.v)) (Val #sl))
      {{ RET #(GoInterface.ok t);
          B { b with model := { b.model with cmps := b.model.cmps ++ ms }, cif := true } }}) ∗
    (□ ∀ (b : TxnBuild) (sl : GoSlice) (os : List OpFull) (ops : List TxnOp),
      {{ B b ∗ opsAt sl os ∗ ⌜os.map txnOpOf = ops.map some ∧ b.cthen = false ∧
          b.celse = false⌝ }}
        (App (Val #(methods t.ty go!"Then" t.v)) (Val #sl))
      {{ RET #(GoInterface.ok t);
          B { b with model := { b.model with thenOps := b.model.thenOps ++ ops },
                     cthen := true } }}) ∗
    (□ ∀ (b : TxnBuild) (lo : w64),
      {{ levelTok 0 ∗ B b ∗ etcdReached lo ∗
          ⌜b.model.Under pfx ∧ b.model.exactGets ∧ txnSizeOk b.model ∧ queueWrite lease b.model⌝ }}
        (App (Val #(methods t.ty go!"Commit" t.v)) (Val #()))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
        (txnCommitResultTok pfx lo b.model resp err ∗ (⌜err = GoInterface.nil⌝ ∨ kvErr err)) }}))

instance queueBuilder_persistent (t : GoInterfaceOk) (pfx : GoString) (lease : w64)
    (B : TxnBuild → IProp GF) : Persistent (queueBuilder t pfx lease B) := by
  unfold queueBuilder
  infer_instance

def queueTxn (kv : GoInterfaceOk) (pfx : GoString) (lease : w64) : IProp GF :=
  iprop(□ {{ True }}
      (App (Val #(methods kv.ty go!"Txn" kv.v)) (Val #(GoInterface.ok todoCtxVal)))
    {{ (t : GoInterfaceOk), RET #(GoInterface.ok t);
        ∃ B : TxnBuild → IProp GF, B TxnBuild.empty ∗ queueBuilder t pfx lease B }})

instance queueTxn_persistent (kv : GoInterfaceOk) (pfx : GoString) (lease : w64) :
    Persistent (queueTxn (GF := GF) kv pfx lease) := by
  unfold queueTxn
  infer_instance

/-- The consumer carries the cursor lower bound through successive receives. -/
def queueWatchEvent (γ : EtcdWatchNames) (pfx : GoString) (o : OpFull) (rev : w64) (i : Int)
    (v : go_etcd_io.etcd.client.v3.WatchResponse) : IProp GF :=
  iprop(∃ (r : RespModel) (c c' : w64), eventsAt v.Events' r.events ∗ statusErrOk v.closeErr' ∗
    monoListIdxOwn γ.cur i.toNat c ∗ monoListIdxOwn γ.cur (i.toNat + 1) c' ∗
    ⌜sint.Z c ≤ sint.Z c'⌝ ∗ □ ∀ (j : Nat) (e : EvModel), ⌜r.events[j]? = some e⌝ -∗
      ⌜sint.Z rev ≤ sint.Z c + 1⌝ -∗ rangeWatchEvOk pfx o rev e)

abbrev putNewKV.specQueue : Prop :=
  ∀ (kv : GoInterfaceOk) (pfx key val : GoString) (lease lo : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.experimental.recipes ∗
      levelTok 0 ∗ (queueTxn kv pfx lease ∗ etcdReached lo ∗
      ⌜pfx <+: key ∧ key.length ≤ recipesStrMax ∧ val.length ≤ recipesStrMax⌝) }}
    (App (App (App (App (Val (@! go_etcd_io.etcd.client.v3.experimental.recipes.putNewKV))
      (Val #(GoInterface.ok kv))) (Val #key)) (Val #val)) (Val #lease))
  {{ (rev : w64) (err : GoInterface), RET (PairV #rev #err); levelTok 0 ∗
      ((⌜err = GoInterface.nil⌝ ∗ etcdReached rev ∗ keyCreatedAt pfx key val lease rev ∗
        etcdRevToken rev ∗ ⌜sint.Z lo ≤ sint.Z rev ∧ sint.Z rev < 2 ^ 63 - 1⌝) ∨
      (concurrency.isPkgErr ErrKeyExists err ∗ ⌜rev = W64 0⌝ ∗ ∃ r : w64, etcdReached r ∗
        etcdPresent pfx key r ∗ ⌜sint.Z lo ≤ sint.Z r⌝) ∨
      (⌜err ≠ GoInterface.nil ∧ rev = W64 0⌝ ∗ kvErr err)) }}

abbrev deleteRevKey.specQueue : Prop :=
  ∀ (kv : GoInterfaceOk) (pfx key : GoString) (rev lo : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.experimental.recipes ∗
      levelTok 0 ∗ (queueTxn kv pfx (W64 0) ∗ etcdReached lo ∗
      ⌜pfx <+: key ∧ 0 < sint.Z rev ∧ key.length ≤ recipesStrMax⌝) }}
    (App (App (App (Val (@! go_etcd_io.etcd.client.v3.experimental.recipes.deleteRevKey))
      (Val #(GoInterface.ok kv))) (Val #key)) (Val #rev))
  {{ (ok : Bool) (err : GoInterface), RET (PairV #ok #err); levelTok 0 ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ r : w64, etcdReached r ∗
        ⌜sint.Z lo ≤ sint.Z r ∧ sint.Z r < 2 ^ 63 - 1⌝ ∗
        (if ok then revKeyDeleted pfx key rev r ∗ etcdRevToken r else revKeyGone pfx key rev r)) ∨
      ⌜err ≠ GoInterface.nil ∧ ok = false⌝) }}

abbrev waitEvents.specQueue : Prop :=
  ∀ (wc : Loc) (γ : EtcdWatchNames) (pfx : GoString) (o : OpFull) (rev : w64)
    (E : Int → go_etcd_io.etcd.client.v3.WatchResponse → IProp GF) (sl : GoSlice) (ts : List w32)
    (typ : w32),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.experimental.recipes ∗
      isSpsc (GF := GF) γ.spsc wc E (fun _ => iprop(True)) ∗
      (□ ∀ i v, E i v -∗ queueWatchEvent γ pfx o rev i v) ∗
      monoListIdxOwn γ.cur 0 (rev - W64 1) ∗
      spscConsumer γ.spsc ([] : List go_etcd_io.etcd.client.v3.WatchResponse) ∗ sl ↦*□ ts ∗
      ⌜ts.getLast? = some typ ∧ 1 ≤ sint.Z rev⌝ }}
    (App (App (Val (@! go_etcd_io.etcd.client.v3.experimental.recipes.waitEvents)) (Val #wc))
      (Val #sl))
  {{ (ev : Loc) (err : GoInterface), RET (PairV #ev #err);
      (⌜err = GoInterface.nil⌝ ∗ waitedEvent pfx o rev typ ev ∗
        ∃ rcv' : List go_etcd_io.etcd.client.v3.WatchResponse, spscConsumer γ.spsc rcv') ∨
      ⌜err ≠ GoInterface.nil ∧ ev = null⌝ }}

end Perennial.EtcdGrove.recipes
end
