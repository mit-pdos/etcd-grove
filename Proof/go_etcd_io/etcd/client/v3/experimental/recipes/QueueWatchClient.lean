/- A watch used by the recipes can close before delivering its event.
The consumer tracks the cursor and checks the events it did receive. -/
module

public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.QueueOps

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.recipes

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.client.v3.experimental.recipes

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [EM : EtcdModel GF]
variable [go_etcd_io.etcd.client.v3.experimental.recipes.Assumptions]

def isQueueWatcher (w : GoInterfaceOk) (pfx : GoString) : IProp GF :=
  iprop(□ ∀ (ctx : GoInterfaceOk) (cs : context.ContextDesc (IProp GF)) (key : GoString)
      (sl : GoSlice) (gs : List (OpFull → OpFull)) (rev : w64),
    {{ context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx ∗ optsAt sl gs ∗
        ⌜(opWatchModel key gs).isRangeWatch rev = true ∧ ¬ opWatchPanics key gs ∧
          1 ≤ sint.Z rev ∧
          KeyRangeUnder pfx (opWatchModel key gs).key (opWatchModel key gs).base.rangeEnd ∧
          watchSizeOk (opWatchModel key gs)⌝ }}
      (App (App (App (Val #(methods w.ty go!"Watch" w.v)) (Val #(GoInterface.ok ctx)))
        (Val #key)) (Val #sl))
    {{ (ch : Loc) (γ : EtcdWatchNames), RET #ch;
        ∃ E : Int → go_etcd_io.etcd.client.v3.WatchResponse → IProp GF,
          isSpsc γ.spsc ch E (fun _ => iprop(True)) ∗
          (□ ∀ i v, E i v -∗ queueWatchEvent γ pfx (opWatchModel key gs) rev i v) ∗
          monoListIdxOwn γ.cur 0 (rev - W64 1) ∗
          spscConsumer γ.spsc ([] : List go_etcd_io.etcd.client.v3.WatchResponse) }})

instance isQueueWatcher_persistent (w : GoInterfaceOk) (pfx : GoString) :
    Persistent (isQueueWatcher (GF := GF) w pfx) := by
  unfold isQueueWatcher; infer_instance

omit [go_etcd_io.etcd.client.v3.experimental.recipes.Assumptions] in
/-- The recipes watch under a non-empty prefix, so their keys are non-empty. -/
theorem isQueueWatcher_of_cursor (w : GoInterfaceOk) (pfx : GoString) (hp : pfx ≠ []) :
    client.isCursorWatcher (GF := GF) w pfx ⊢ isQueueWatcher w pfx := by
  unfold client.isCursorWatcher isQueueWatcher
  iintro #H !> %ctx %cs %key %sl %gs %rev %Φ !> ⟨#Hctx, #Hmd, #Hopts, %Hp⟩ HΦ
  ihave #HW := H $$ %ctx %cs %key %sl %gs %rev
  iapply HW $$ [] HΦ
  iframe Hctx Hmd Hopts
  ipureintro
  obtain ⟨h1, h2, h3, h4, h5⟩ := Hp
  exact ⟨h1, h2, h3, client.keyRangeUnder_key_ne h4 hp, h4, h5⟩

def queueWatchClient (c : Loc) (pfx : GoString) : IProp GF :=
  iprop(∃ w : GoInterfaceOk, clientWatcherAddr c ↦□ GoInterface.ok w ∗ isQueueWatcher w pfx)

instance queueWatchClient_persistent (c : Loc) (pfx : GoString) :
    Persistent (queueWatchClient (GF := GF) c pfx) := by
  unfold queueWatchClient; infer_instance

abbrev WaitEvents.specQueue : Prop :=
  ∀ (c : Loc) (pfx key : GoString) (rev : w64) (sl : GoSlice) (ts : List w32) (typ : w32),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.experimental.recipes ∗
      context.isClosedchanInit ∗ queueWatchClient c pfx ∗ sl ↦*□ ts ∗
      ⌜ts.getLast? = some typ ∧ pfx <+: key ∧ 1 ≤ sint.Z rev ∧ key.length ≤ recipesStrMax⌝ }}
    (App (App (App (App (Val (@! go_etcd_io.etcd.client.v3.experimental.recipes.WaitEvents)) (Val #c))
      (Val #key)) (Val #rev)) (Val #sl))
  {{ (ev : Loc) (err : GoInterface), RET (PairV #ev #err);
      (⌜err = GoInterface.nil⌝ ∗ waitedEvent pfx (keyWatchOp key rev) rev typ ev) ∨ ⌜err ≠ GoInterface.nil⌝ }}

end Perennial.EtcdGrove.recipes
