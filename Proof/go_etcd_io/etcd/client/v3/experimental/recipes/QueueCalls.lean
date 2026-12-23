/- Queue operations, with only the KV calls and watches used by this queue. -/
module

public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.RecipeError
public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.QueueWatchClient

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.recipes

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.client.v3.experimental.recipes go_etcd_io.etcd.api.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [EM : EtcdModel GF] [go.Semantics]
variable [go_etcd_io.etcd.client.v3.experimental.recipes.Assumptions]

def queueClient (cl : Loc) (pfx : GoString) : IProp GF :=
  iprop((∃ kv : GoInterfaceOk, clientKVAddr cl ↦□ GoInterface.ok kv ∗
      isEtcdKVTodo kv pfx ∗ queueTxn kv pfx (W64 0)) ∗ queueWatchClient cl pfx ∗ etcdReached (W64 1))

instance queueClient_persistent (cl : Loc) (pfx : GoString) :
    Persistent (queueClient (GF := GF) cl pfx) := by
  unfold queueClient
  infer_instance

def networkQueue (q client : Loc) (kp : GoString) : IProp GF :=
  iprop(structFieldRef Queue go!"client" q ↦□ client ∗
    structFieldRef Queue go!"ctx" q ↦□ GoInterface.ok todoCtxVal ∗
    structFieldRef Queue go!"keyPrefix" q ↦□ kp ∗ ⌜kp ≠ [] ∧ kp.length ≤ 2 ^ 27⌝ ∗
    queueClient client kp)

instance networkQueue_persistent (q client : Loc) (kp : GoString) :
    Persistent (networkQueue (GF := GF) q client kp) := by
  unfold networkQueue
  infer_instance

abbrev WaitPrefixEvents.specQueue : Prop :=
  ∀ (c : Loc) (pfx kp : GoString) (rev : w64) (sl : GoSlice) (ts : List w32) (typ : w32),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.experimental.recipes ∗
      context.isClosedchanInit ∗ queueWatchClient c pfx ∗ sl ↦*□ ts ∗
      ⌜ts.getLast? = some typ ∧ pfx <+: kp ∧ 1 ≤ sint.Z rev ∧ kp.length ≤ recipesStrMax⌝ }}
    (App (App (App (App (Val (@! go_etcd_io.etcd.client.v3.experimental.recipes.WaitPrefixEvents)) (Val #c))
      (Val #kp)) (Val #rev)) (Val #sl))
  {{ (ev : Loc) (err : GoInterface), RET (PairV #ev #err);
      (⌜err = GoInterface.nil⌝ ∗ waitedEvent pfx (prefixWatchOp kp rev) rev typ ev) ∨ ⌜err ≠ GoInterface.nil⌝ }}

abbrev newUniqueKV.specQueue : Prop :=
  ∀ (kv : GoInterfaceOk) (pfx kp val : GoString) (lo : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.experimental.recipes ∗
      levelTok 0 ∗ (queueTxn kv pfx (W64 0) ∗ etcdReached lo ∗
      ⌜pfx <+: kp ∧ kp.length ≤ recipesPfxMax + 2 ^ 10 ∧ val.length ≤ recipesStrMax⌝) }}
    (App (App (App (Val (@! go_etcd_io.etcd.client.v3.experimental.recipes.newUniqueKV))
      (Val #(GoInterface.ok kv))) (Val #kp)) (Val #val))
  {{ (rk : Loc) (err : GoInterface), RET (PairV #rk #err); levelTok 0 ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ (key : GoString) (r : w64),
        ownRemoteKV rk ⟨GoInterface.ok kv, key, r, val⟩ ∗ etcdReached r ∗
        keyCreatedAt pfx key val (W64 0) r ∗ etcdRevToken r ∗
        ⌜(kp ++ go!"/") <+: key ∧ sint.Z lo ≤ sint.Z r ∧ sint.Z r < 2 ^ 63 - 1 ∧
          ∃ t : w64, key = kp ++ go!"/" ++ _root_.Perennial.fmt.decimal (sint.Z t)⌝) ∨
      ⌜err ≠ GoInterface.nil ∧ rk = null⌝) }}

abbrev claimFirstKey.specQueue : Prop :=
  ∀ (kv : GoInterfaceOk) (pfx : GoString) (sl : GoSlice) (ps : List Loc) (vs : List EtcdKv)
    (lo : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.experimental.recipes ∗
      levelTok 0 ∗ (queueTxn kv pfx (W64 0) ∗ etcdReached lo ∗ sl ↦*□ ps ∗
      kvPtrsAt ps vs ∗ ⌜∀ v ∈ vs, pfx <+: v.key ∧ 0 < sint.Z v.modRev ∧ v.key.length ≤ recipesStrMax⌝) }}
    (App (App (Val (@! go_etcd_io.etcd.client.v3.experimental.recipes.claimFirstKey))
      (Val #(GoInterface.ok kv))) (Val #sl))
  {{ (p : Loc) (err : GoInterface), RET (PairV #p #err); levelTok 0 ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ n : Nat, claimedBefore pfx lo vs n ∗
        ((⌜p = null ∧ n = vs.length⌝) ∨
         (∃ (v : EtcdKv) (r : w64), ⌜ps[n]? = some p ∧ vs[n]? = some v⌝ ∗ kvValAt p v ∗
           etcdReached r ∗ revKeyDeleted pfx v.key v.modRev r ∗ etcdRevToken r ∗
           ⌜sint.Z lo ≤ sint.Z r⌝))) ∨
      ⌜err ≠ GoInterface.nil ∧ p = null⌝) }}

abbrev NewQueue.specQueue : Prop :=
  ∀ (client : Loc) (kp : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.experimental.recipes ∗
      queueClient client kp ∗ ⌜kp ≠ [] ∧ kp.length ≤ recipesPfxMax⌝ }}
    (App (App (Val (@! go_etcd_io.etcd.client.v3.experimental.recipes.NewQueue)) (Val #client))
      (Val #kp))
  {{ (q : Loc), RET #q; networkQueue q client kp }}

abbrev Queue.Enqueue.specQueue : Prop :=
  ∀ (q client : Loc) (kp val : GoString) (lo : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.experimental.recipes ∗
      levelTok 0 ∗ (networkQueue q client kp ∗ etcdReached lo ∗ ⌜val.length ≤ recipesStrMax⌝) }}
    (App (Val (q @!! go.GoType.PointerType Queue.ty @!! go!"Enqueue")) (Val #val))
  {{ (err : GoInterface), RET #err; levelTok 0 ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ (key : GoString) (r : w64), etcdReached r ∗
        keyCreatedAt kp key val (W64 0) r ∗ etcdRevToken r ∗
        ⌜(kp ++ go!"/") <+: key ∧ sint.Z lo ≤ sint.Z r⌝) ∨
      ⌜err ≠ GoInterface.nil⌝) }}

/-- The final Get was linearizable at R, between the caller's revision
and the claim. Waiting is possible only after a Get with no more than one
matching item, and each item observed by that Get was gone by the claim. -/
def queueSelection (kp : GoString) (lo : w64) (it : EtcdKv) (r : w64) : IProp GF :=
  iprop(∃ (R : w64) (s : List EtcdKv), etcdReached R ∗ □ etcdState R kp s ∗
    ⌜sint.Z lo ≤ sint.Z R ∧ 1 ≤ sint.Z R ∧ sint.Z R < sint.Z r⌝ ∗
    (⌜it ∈ s ∧ ∀ w ∈ s, kp <+: w.key → modRevLe it w⌝ ∨
     (⌜sint.Z R ≤ sint.Z it.modRev ∧
        ∀ x ∈ s, kp <+: x.key → ∀ y ∈ s, kp <+: y.key → x = y⌝ ∗
      □ ∀ w : EtcdKv, ⌜w ∈ s ∧ kp <+: w.key⌝ -∗
        ∃ a : w64, etcdReached a ∗ revKeyGone kp w.key w.modRev a ∗
          ⌜sint.Z R ≤ sint.Z a ∧ sint.Z a ≤ sint.Z r⌝)))

instance queueSelection_persistent (kp : GoString) (lo : w64) (it : EtcdKv) (r : w64) :
    Persistent (queueSelection (GF := GF) kp lo it r) := by
  unfold queueSelection
  infer_instance

omit [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] hG [go.Semantics] [Assumptions] in
theorem queueSelection_order (kp : GoString) (lo : w64) (it : EtcdKv) (r : w64) :
    queueSelection (GF := GF) kp lo it r ⊢ dequeueOrder kp kp modRevLe it r := by
  unfold queueSelection dequeueOrder
  iintro ⟨%R, %s, -, #Hs, %Hle, Hsel⟩
  iexists R, s
  iframe Hs
  isplitr
  · ipureintro; exact Hle.2.2
  icases Hsel with (%Hfirst | ⟨%Hwait, #Hgone⟩)
  · ileft; ipureintro; exact Hfirst
  iright
  iframe Hgone
  ipureintro; exact Hwait.1

omit [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] hG [go.Semantics] [Assumptions] in
/-- If the claim is the next write after the lower bound, the item is
minimal in the state immediately before its deletion. This also covers
the watch path, since the Get then saw at most one matching item. -/
theorem queueSelection_min_of_next (kp : GoString) (lo : w64) (it : EtcdKv) (r : w64)
    (s : List EtcdKv) (hnext : sint.Z r = sint.Z lo + 1) :
    queueSelection (GF := GF) kp lo it r ∗ dequeuedAt kp kp it r ∗ □ etcdState lo kp s ⊢
      ⌜it ∈ s ∧ kp <+: it.key ∧ ∀ w ∈ s, kp <+: w.key → modRevLe it w⌝ ∗ dequeuedAt kp kp it r := by
  iintro ⟨#Hsel, Hdq, #Hs⟩
  iunfold queueSelection at Hsel
  icases Hsel with ⟨%R, %st, -, #Hst, %Hle, Hpath⟩
  have hR : R = lo := by word
  have hr : r - W64 1 = lo := by word
  subst R
  ihave %heq := etcdState_agree lo kp st s $$ [$Hst $Hs]
  subst st
  iunfold dequeuedAt at Hdq
  icases Hdq with ⟨#Hdel, Htok, ⟨%sd, #Hsd, %Hit⟩, %Hkey⟩
  subst lo
  ihave %heq := etcdState_agree (r - W64 1) kp sd s $$ [$Hsd $Hs]
  subst sd
  isplitr
  · icases Hpath with (%Hfirst | ⟨%Hsingle, -⟩)
    · ipureintro; exact ⟨Hit, Hkey, Hfirst.2⟩
    ipureintro
    refine ⟨Hit, Hkey, ?_⟩
    intro w hw hkw
    rw [Hsingle.2 it Hit Hkey w hw hkw]
    exact Int.le_refl _
  unfold dequeuedAt
  iframe Hdel Htok
  isplitr
  · iexists s
    isplitr
    · imodintro; iexact Hs
    ipureintro; exact Hit
  ipureintro; exact Hkey

abbrev Queue.Dequeue.specQueue : Prop :=
  ∀ (q client : Loc) (kp : GoString) (lo : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.experimental.recipes ∗
      levelTok 0 ∗ (networkQueue q client kp ∗ etcdReached lo ∗ ⌜0 ≤ sint.Z lo⌝) }}
    (App (Val (q @!! go.GoType.PointerType Queue.ty @!! go!"Dequeue")) (Val #()))
  {{ (v : GoString) (err : GoInterface), RET (PairV #v #err); levelTok 0 ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ (it : EtcdKv) (r : w64), etcdReached r ∗
        dequeuedAt kp kp it r ∗ queueSelection kp lo it r ∗
        ⌜v = it.value ∧ sint.Z lo < sint.Z r⌝) ∨
      ⌜err ≠ GoInterface.nil⌝) }}

end Perennial.EtcdGrove.recipes
end
