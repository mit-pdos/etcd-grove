/-
Lean-first (no Rocq counterpart).

# The store's lists: vocabulary (stage 7e-2 of `notes/k8s-7e-scope.md`; `notes/k8s-7e-2-draft.md`
§1 with its "Corrections (2026-11-09)")

- `kInScope kp recur k`: a list's scope (recursive, the keys under the prepared prefix `kp`; not
  recursive, `kp` itself);
- `kListL dec sel lim kp recur s`: the store's list over the store `s` at the read revision, through
  7e-3a's loop (`ListModel.loop`): the first `lim` key-values in scope the predicate selects, whether
  a key in scope follows the `lim`-th match, the last match's key, the count of the scope;
- `limN`: a list's limit as a count; `listRevL`: the revision a list reads (`ValidateListOptions`);
- `kvSameHist σ σ'`: two states of one history (`kvSameHist_at`: they agree at every revision both
  keep); `kvWfHist c σ`: every revision's key-values under the store's prefix decode;
  `kvKeysShort σ`: every revision holds fewer than `2 ^ 41` key-values, each key shorter than
  `opKeyMax` (correction G3).
-/
module

public import Proof.k8s_io.apiserver.pkg.storage.etcd3.Store
public import Proof.k8s_io.component_base.tracing.Defs
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.ListModel
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.KList

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver reflectM

/-! ## The pure part -/

section pure
variable [GooseExts]
variable {Obj : Type}


/-- **The store's list over the store `s` at the list's revision**: the key-values of the scope in
key order, each decoded by `dec` (`ObjSpec.dec`) with its mod revision, through 7e-3a's loop
(`ListModel.loop`): the first `lim` the predicate `sel` selects (all for `lim = 0`), whether a key in
scope follows the `lim`-th match (`more`), the last match's key, and the count of keys in scope. -/
def kListL (dec : Dec Obj) (sel : Obj → Bool) (lim : Nat) (kp : GoString) (recur : Bool)
    (s : KVStore) : k8s_etcd3.ListModel.LState w8 (Obj × Nat) :=
  k8s_etcd3.ListModel.loop (fun x => sel x.1) lim
    ((s.kvs.filter fun v => kInScope kp recur v.key).filterMap fun v =>
      (dec v.value).map fun d => (v.key, (d.1, sint.nat v.modRev)))

/-- **Two states of one history**: the same base and compaction revision, one's changes a prefix
of the other's (so they agree at every revision both keep: `kvSameHist_at`). -/
def kvSameHist (σ σ' : KVState) : Prop :=
  σ.compacted = σ'.compacted ∧ σ.base = σ'.base ∧
    (σ.changes <+: σ'.changes ∨ σ'.changes <+: σ.changes)

theorem take_of_prefix {α : Type} {l l' : List α} (h : l <+: l') (n : Nat) (hn : n ≤ l.length) :
    l.take n = l'.take n := by
  obtain ⟨t, rfl⟩ := h
  rw [List.take_append_of_le_length hn]

theorem kvSameHist_at (σ σ' : KVState) (r : Nat) (h : kvSameHist σ σ') (hr : r ≤ σ.rev)
    (hr' : r ≤ σ'.rev) : σ.at r = σ'.at r := by
  obtain ⟨hc, hb, hp⟩ := h
  unfold KVState.at
  rw [hc, hb]
  unfold KVState.rev at hr hr'
  split
  · rfl
  · congr 2
    rcases hp with hp | hp
    · exact take_of_prefix hp _ (by omega)
    · exact (take_of_prefix hp _ (by omega)).symm

/-- **The revision a list reads** (`ValidateListOptions`, `interfaces.go:372-410`): its resource
version `n` for `Exact`, and for the legacy match when recursive with a limit and `n > 0`; else
(`0`) the latest. -/
def listRevL (m : GoString) (recur : Bool) (lim : w64) (n : w64) : w64 :=
  if m = go!"Exact" then n
  else if m = [] ∧ recur = true ∧ 0 < sint.Z lim ∧ 0 < uint.Z n then n else W64 0

/-- **Every revision's key-values are few and their keys short** (correction G3): fewer than
`2 ^ 41` key-values (a response's `Count` and the metrics' sums stay below `2 ^ 63`), each key
shorter than `opKeyMax` (a later page's start key, the last key and `"\x00"`, is a key
`Client.List` takes). -/
def kvKeysShort (σ : KVState) : Prop :=
  ∀ R ≤ σ.rev, (σ.at R).kvs.length < 2 ^ 41 ∧
    ∀ kv ∈ (σ.at R).kvs, kv.key.length < opKeyMax

/-- **A chunk's loop** (Draft §3.4's `ListModel.chunkL`; here to spare the driver a rebuild): 7e-3a's
`lstep` on the chunk's items, stopping once `more` is set (`appendChunk` returns at the item that
finds the limit reached). -/
def chunkL {α O : Type} (sel : O → Bool) (lim : Nat) :
    k8s_etcd3.ListModel.LState α O → List (List α × O) → k8s_etcd3.ListModel.LState α O
  | st, [] => st
  | st, ko :: r => if st.more then st else chunkL sel lim (k8s_etcd3.ListModel.lstep sel lim st ko) r

theorem chunkL_append {α O : Type} (sel : O → Bool) (lim : Nat) :
    ∀ (st : k8s_etcd3.ListModel.LState α O) (l1 l2 : List (List α × O)),
      chunkL sel lim st (l1 ++ l2) = chunkL sel lim (chunkL sel lim st l1) l2
  | st, [], l2 => rfl
  | st, ko :: l1, l2 => by
    simp only [List.cons_append, chunkL]
    split
    · rename_i h
      cases l2 with
      | nil => rfl
      | cons _ _ => simp [chunkL, h]
    · exact chunkL_append sel lim _ l1 l2

theorem chunkL_more {α O : Type} (sel : O → Bool) (lim : Nat)
    (st : k8s_etcd3.ListModel.LState α O) (h : st.more = true) :
    ∀ l, chunkL sel lim st l = st
  | [] => rfl
  | _ :: _ => by simp [chunkL, h]

/-- A step of the loop adds at most one item. -/
theorem chunkL_items_le {α O : Type} (sel : O → Bool) (lim : Nat) :
    ∀ (l : List (List α × O)) (st : k8s_etcd3.ListModel.LState α O),
      (chunkL sel lim st l).items.length ≤ st.items.length + l.length
  | [], st => Nat.le_refl _
  | ko :: l, st => by
    simp only [chunkL]
    split
    · omega
    · refine Nat.le_trans (chunkL_items_le sel lim l _) ?_
      have h : (k8s_etcd3.ListModel.lstep sel lim st ko).items.length ≤ st.items.length + 1 := by
        simp only [k8s_etcd3.ListModel.lstep]
        split
        · simp
        · split <;> simp
      simp only [List.length_cons]
      omega

/-- **A chunk's key-values decoded** (Draft §3.4): each key with its object and mod revision. -/
def decodedL (dec : Dec Obj) (kvs : List EtcdKv) : List (GoString × (Obj × Nat)) :=
  kvs.filterMap fun v => (dec v.value).map fun d => (v.key, (d.1, sint.nat v.modRev))

theorem decodedL_length_le (dec : Dec Obj) (kvs : List EtcdKv) :
    (decodedL dec kvs).length ≤ kvs.length := List.length_filterMap_le _ _

end pure

/-! ## The store's part -/

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [go_etcd_io.etcd.client.v3.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable {Obj : Type} [DecidableEq Obj]

/-- **Every revision of `σ` is the store's** (D30i, at each revision a past read may read): the key-
values under the prefix decode, and (B3, decided by etcd-grove-81) every mod revision is positive and at
most `r` (as `KWf`'s). -/
def kvWfHist (c : StoreCfg GF Obj) (σ : KVState) : Prop :=
  ∀ r, r ≤ σ.rev → ∀ v ∈ (σ.at r).kvs, (c.pfx <+: v.key → c.S.dec v.value ≠ none) ∧
    0 < uint.nat v.modRev ∧ uint.nat v.modRev ≤ r

/-- **Every value a revision of `σ` puts under the store's prefix decodes** (`notes/k8s-7f5b-draft.md`
§7, option (A), decided by etcd-grove-02, 2026-11-16): also a value put and overwritten within one
revision, which is in no state `σ.at r` (so `kvWfHist` says nothing of it) but is an etcd watch
event's value (`mvcc.evsOfRevM`). -/
def kvWritesDec (c : StoreCfg GF Obj) (σ : KVState) : Prop :=
  ∀ r, r ≤ σ.rev → ∀ ch ∈ σ.changesAt r, ∀ k v l, ch = .put k v l → c.pfx <+: k → c.S.dec v ≠ none

/-- **The default gate has `EtcdRangeStream` off** (Draft §2, #13, persistent): the gate
`DefaultFeatureGate` holds (read-only, as `features`' fact `featuresInit` says) had
`Set("EtcdRangeStream=false")` succeed. Producer: the driver's `noStreaming` before `etcd3.New`. -/
def rangeStreamOff : IProp GF :=
  iprop(∃ g : GoInterfaceOk,
    globalAddr k8s_io.apiserver.pkg.util.feature.DefaultFeatureGate ↦□ GoInterface.ok g ∗
    k8sfeature.featureOff g go!"EtcdRangeStream")

instance rangeStreamOff_persistent : Persistent (rangeStreamOff (GF := GF)) := by
  unfold rangeStreamOff; infer_instance

/-- **The default gate has `WatchList` on** (k8s 7f-5, T5-c; persistent): the gate `DefaultFeatureGate`
holds had `Set("WatchList=true")` succeed, so that a watch-list request gets its initial events and the
initial-events-end bookmark (`watcher.go:193-243`). Producer: the driver's `watchList`, after
`noStreaming`, before `etcd3.New`; its consumer is the store's watch (7f-5a). -/
def watchListOn : IProp GF :=
  iprop(∃ g : GoInterfaceOk,
    globalAddr k8s_io.apiserver.pkg.util.feature.DefaultFeatureGate ↦□ GoInterface.ok g ∗
    k8sfeature.featureOn g go!"WatchList")

instance watchListOn_persistent : Persistent (watchListOn (GF := GF)) := by
  unfold watchListOn; infer_instance

/-- **`newItemFunc` makes a fresh zero object** (persistent; Draft §3.2), as `NewFunc()` does
(`ObjSpec.newObj`). -/
def newItemOk (S : ObjSpec GF Obj) (f : GoFunc) : IProp GF :=
  iprop(□ ∀ Φ : val → IProp GF, ▷ (∀ x, S.objAt x S.zero [] -∗ Φ #x) -∗
    WP (App (Val #f) (Val #())) {{ Φ }})

instance newItemOk_persistent (S : ObjSpec GF Obj) (f : GoFunc) :
    Persistent (newItemOk S f) := by
  unfold newItemOk; infer_instance

/-- `rem` holds the remaining count `remV`: `nil` for `none`, a cell holding `n` for `some n`
(`PrepareContinueToken`'s `*int64`). -/
def remIs (rem : Loc) : Option w64 → IProp GF
  | none => iprop(⌜rem = null⌝)
  | some n => iprop(rem ↦ n)

/-- **The list objects** (Draft §6): a list type, where its items slice is, what the items hold
(bodies and resource version strings, with the slice's capacity), and the list's metadata. -/
structure ListSpec (GF : BundledGFunctors) (Obj : Type) where
  listTy : go.GoType
  itemsRef : Loc → Loc
  /-- `itemsAt s os`: the slice `s` holds the items `os`, with its capacity -/
  itemsAt : GoSlice → List (Obj × GoString) → IProp GF
  itemsAt_nil : ⊢ itemsAt slice.nil []
  /-- the slice's length is the item count (revision after the attack, change 4) -/
  itemsAt_len : ∀ s os, itemsAt s os ⊢ ⌜uint.nat s.len = os.length⌝
  /-- the slice is well formed, its capacity at least its length (`ownSliceCap_wf`; a form settled
  at Prove: `growSlice`'s `MakeSlice(rt, v.Len(), max)` needs `len ≤ max` from `max > cap`) -/
  itemsAt_wf : ∀ s os, itemsAt s os ⊢ ⌜0 ≤ sint.Z s.len ∧ sint.Z s.len ≤ sint.Z s.cap⌝
  /-- the list's `ListMeta`: resource version, continue token, remaining count -/
  metaAt : Loc → w64 → GoString → Option w64 → IProp GF

/-- The list at `pl` with its items and metadata. -/
def ListSpec.listAtItems (L : ListSpec GF Obj) (pl : Loc) (os : List (Obj × GoString)) (rv : w64)
    (cont : GoString) (rem : Option w64) : IProp GF :=
  iprop(⌜pl ≠ null⌝ ∗ ∃ s, L.itemsRef pl ↦ s ∗ L.itemsAt s os ∗ L.metaAt pl rv cont rem)

/-- The list object `lx` (a `*listTy`) with its items and metadata. -/
def ListSpec.listAt (L : ListSpec GF Obj) (lx : GoInterface) (os : List (Obj × GoString))
    (rv : w64) (cont : GoString) (rem : Option w64) : IProp GF :=
  iprop(∃ pl, ⌜lx = interface.mkOk (go.GoType.PointerType L.listTy) #pl⌝ ∗
    L.listAtItems pl os rv cont rem)

/-- **The reflect calls on the items** (Draft §6, #9 at the store's abstract element type; the
`…` spots filled at Prove, one clause per call): `meta.GetItemsPtr` of a list; `MakeSlice(rt, 0,
m)`, an empty items slice, never nil (2026-11-19, stage 7g: `reflect.MakeSlice.spec`'s `s ≠ slice.nil`); `MakeSlice(rt, n, m)` for `n` items, whose `Copy(w, v)` then moves the
items of `v`'s slice into it (`growSlice`); `Append(v, [e])` of an object, one item more
(`processListItem`), whose length does not overflow an `int` (2026-12-28: `Append` panics there). The
`Value`s of the new slices hold them and are not read-only (Perennial's `Value.holds`, 2026-12-28; an
opaque predicate before). And what `Set` of the items slice needs of the type (2026-12-23): `objTy` is a
defined type without type arguments (or a pointer to one), as the translated body of
`reflect.Value.Set` is stuck on a `[]objTy` whose type token does not decide Go's type identity
(`Spec/reflect/Value__Set.lean`). It is here and not in `ObjSpec` because only the list path sets a
`reflect.Value`: the store's other methods say the same of every `objTy`. -/
def listContractOk' (S : ObjSpec GF Obj) (L : ListSpec GF Obj) : IProp GF :=
  iprop(⌜go.identByName S.objTy = true⌝ ∗
    (□ ∀ (pl : Loc) (Φ : val → IProp GF), ⌜pl ≠ null⌝ -∗
      ▷ Φ (PairV #(interface.mkOk (go.GoType.PointerType (go.GoType.SliceType S.objTy))
          #(L.itemsRef pl) : GoInterface) #GoInterface.nil) -∗
      WP (App (Val (@! k8s_io.apimachinery.pkg.api.«meta».GetItemsPtr))
        (Val #(interface.mkOk (go.GoType.PointerType L.listTy) #pl : GoInterface))) {{ Φ }}) ∗
    (□ ∀ (rt : _root_.Perennial.reflect.Type') (m : w64) (Φ : val → IProp GF),
      ⌜reflType rt (go.GoType.SliceType S.objTy) ∧ 0 ≤ sint.Z m ∧ sint.Z m ≤ 2 ^ 41⌝ -∗
      ▷ (∀ (w : _root_.Perennial.reflect.Value) (s' : GoSlice), w.holds (go.GoType.SliceType S.objTy) (DFrac.own 1) s' -∗
          ⌜w.flag' &&& W64 96 = W64 0⌝ -∗
          ⌜s' ≠ slice.nil⌝ -∗ L.itemsAt s' [] -∗ Φ #w) -∗
      WP (App (App (App (Val (@! _root_.Perennial.reflect.MakeSlice)) (Val #rt)) (Val #(W64 0)))
        (Val #m)) {{ Φ }}) ∗
    (□ ∀ (rt : _root_.Perennial.reflect.Type') (n m : w64) (os : List (Obj × GoString))
        (Φ : val → IProp GF),
      ⌜reflType rt (go.GoType.SliceType S.objTy) ∧ sint.nat n = os.length ∧ 0 ≤ sint.Z n ∧
        sint.Z n ≤ sint.Z m ∧ sint.Z m ≤ 2 ^ 41⌝ -∗
      ▷ (∀ (w : _root_.Perennial.reflect.Value) (s' : GoSlice), w.holds (go.GoType.SliceType S.objTy) (DFrac.own 1) s' -∗
          ⌜w.flag' &&& W64 96 = W64 0⌝ -∗
          (∀ (v : _root_.Perennial.reflect.Value) (p : Loc) (dq : DFrac) (s : GoSlice)
              (Ψ : val → IProp GF),
            ⌜reflElem v (go.GoType.SliceType S.objTy) p⌝ -∗
            w.holds (go.GoType.SliceType S.objTy) (DFrac.own 1) s' -∗ p ↦{dq} s -∗ L.itemsAt s os -∗
            ▷ (∀ r : w64, w.holds (go.GoType.SliceType S.objTy) (DFrac.own 1) s' -∗ p ↦{dq} s -∗ L.itemsAt s' os -∗ Ψ #r) -∗
            WP (App (App (Val (@! _root_.Perennial.reflect.Copy)) (Val #w)) (Val #v)) {{ Ψ }}) -∗
          Φ #w) -∗
      WP (App (App (App (Val (@! _root_.Perennial.reflect.MakeSlice)) (Val #rt)) (Val #n))
        (Val #m)) {{ Φ }}) ∗
    (□ ∀ (v : _root_.Perennial.reflect.Value) (p : Loc) (dq : DFrac) (s : GoSlice)
        (os : List (Obj × GoString)) (e : _root_.Perennial.reflect.Value) (esl : GoSlice)
        (dqe : DFrac) (q : Loc) (o : Obj) (rv : GoString) (Φ : val → IProp GF),
      ⌜reflElem v (go.GoType.SliceType S.objTy) p ∧ reflElem e S.objTy q ∧
        os.length + 1 < 2 ^ 63⌝ -∗
      p ↦{dq} s -∗ L.itemsAt s os -∗ esl ↦*{dqe} [e] -∗
      S.objAt (interface.mkOk (go.GoType.PointerType S.objTy) #q) o rv -∗
      ▷ (∀ (w : _root_.Perennial.reflect.Value) (s' : GoSlice), w.holds (go.GoType.SliceType S.objTy) (DFrac.own 1) s' -∗
          ⌜w.flag' &&& W64 96 = W64 0⌝ -∗
          p ↦{dq} s -∗ L.itemsAt s' (os ++ [(o, rv)]) -∗ esl ↦*{dqe} [e] -∗
          S.objAt (interface.mkOk (go.GoType.PointerType S.objTy) #q) o rv -∗ Φ #w) -∗
      WP (App (App (Val (@! _root_.Perennial.reflect.Append)) (Val #v)) (Val #esl)) {{ Φ }}))

instance listContractOk'_persistent (S : ObjSpec GF Obj) (L : ListSpec GF Obj) :
    Persistent (listContractOk' S L) := by
  unfold listContractOk'; infer_instance

/-- **The list half of the contract** (Draft §6): the reflect calls, the decoder's
`DecodeListItem` and the versioner's `UpdateList` (on the list's metadata only, so the items slice
stays: 2026-11-19, stage 7g, for `finalizeList`'s non-nil items), and the list type is not
unstructured. -/
def listContractOk (c : StoreCfg GF Obj) (L : ListSpec GF Obj) : IProp GF :=
  iprop(listContractOk' c.S L ∗
    □ (∀ (ctx : GoInterface) (dsl : GoSlice) (d : GoString) (rev : w64) (nf : GoFunc)
        (Φ : val → IProp GF),
      dsl ↦*□ d -∗ newItemOk c.S nf -∗
      ▷ (∀ (x err : GoInterface),
          (match c.S.decode d with
            | some o => ⌜err = GoInterface.nil⌝ ∗ c.S.objAt x o (c.S.fmtRV rev)
            | none => ⌜err ≠ GoInterface.nil⌝ ∗ go_etcd_io.etcd.cache.v3.errStrOk err) -∗
          Φ (PairV #x #err)) -∗
      WP (App (App (App (App (Val #(methods c.di.ty go!"DecodeListItem" c.di.v)) (Val #ctx))
        (Val #dsl)) (Val #rev)) (Val #nf)) {{ Φ }}) ∗
    □ (∀ (pl : Loc) (rv rv' : w64) (cont cont' : GoString)
        (rem : Loc) (remV rem0 : Option w64) (Φ : val → IProp GF),
      L.metaAt pl rv cont rem0 -∗ remIs rem remV -∗
      ▷ (∀ err, ⌜err = GoInterface.nil⌝ ∗ L.metaAt pl rv' cont' remV -∗ Φ #err) -∗
      WP (App (App (App (App (Val #(methods c.vi.ty go!"UpdateList" c.vi.v))
        (Val #(interface.mkOk (go.GoType.PointerType L.listTy) #pl : GoInterface))) (Val #rv'))
        (Val #cont')) (Val #rem)) {{ Φ }}) ∗
    ⌜L.listTy ≠ k8s_io.apimachinery.pkg.apis.«meta».v1.unstructured.UnstructuredList.ty⌝)

instance listContractOk_persistent (c : StoreCfg GF Obj) (L : ListSpec GF Obj) :
    Persistent (listContractOk c L) := by
  unfold listContractOk; infer_instance

/-- **The items of a loop state** (Draft §3.4): in order, each object with its mod revision's
string. -/
def itemsOf (c : StoreCfg GF Obj) (st : k8s_etcd3.ListModel.LState w8 (Obj × Nat)) :
    List (Obj × GoString) :=
  st.items.reverse.map fun x => (x.1, c.S.fmtRV (W64 (x.2 : Int)))

/-- **`appendChunk`'s last key** (Draft §3.4's `lastKeyIs`, a form settled at Prove): `nil` if no
key-value was evaluated, else the key of the `n`-th (the last evaluated). -/
def lastKeyIs (lk : GoSlice) (kvs : List EtcdKv) (n : Nat) : IProp GF :=
  if n = 0 then iprop(⌜lk = slice.nil⌝)
  else iprop(∃ kv : EtcdKv, ⌜kvs[n - 1]? = some kv⌝ ∗ lk ↦*□ kv.key)

instance lastKeyIs_persistent (lk : GoSlice) (kvs : List EtcdKv) (n : Nat) :
    Persistent (lastKeyIs (GF := GF) lk kvs n) := by
  unfold lastKeyIs; split <;> infer_instance

/-- **A list's answer** in the list object `lx` (Draft §2): the items (each object at its mod
revision's string; the items slice never nil, 2026-11-19, stage 7g), the list's resource version,
the continue token (`encL` of the last match's
key and `"\x00"`, the prefix and the revision, iff more) and the remaining count (iff more and the
predicate is empty). -/
def listIs (c : StoreCfg GF Obj) (L : ListSpec GF Obj) (kp : GoString) (emp : Bool) (lim : w64)
    (R : w64) (a : k8s_etcd3.ListModel.LState w8 (Obj × Nat)) (lx : GoInterface) : IProp GF :=
  iprop(∃ (pl : Loc) (s : GoSlice),
    ⌜lx = interface.mkOk (go.GoType.PointerType L.listTy) #pl⌝ ∗ ⌜pl ≠ null⌝ ∗ ⌜s ≠ slice.nil⌝ ∗
    L.itemsRef pl ↦ s ∗ L.itemsAt s (a.items.reverse.map fun x => (x.1, c.S.fmtRV (W64 (x.2 : Int)))) ∗
    L.metaAt pl R
      (if a.more then k8s_etcd3.encL (a.last.getD [] ++ [W8 0]) kp R else [])
      (if a.more ∧ emp then some (W64 (a.total : Int) - lim) else none))

open Iris.ProofMode in
/-- `listIs` forgets that the items are non-nil: `listAt`. -/
theorem listIs_listAt (c : StoreCfg GF Obj) (L : ListSpec GF Obj) (kp : GoString) (emp : Bool)
    (lim R : w64) (a : k8s_etcd3.ListModel.LState w8 (Obj × Nat)) (lx : GoInterface) :
    listIs c L kp emp lim R a lx ⊢
      L.listAt lx (a.items.reverse.map fun x => (x.1, c.S.fmtRV (W64 (x.2 : Int)))) R
        (if a.more then k8s_etcd3.encL (a.last.getD [] ++ [W8 0]) kp R else [])
        (if a.more ∧ emp then some (W64 (a.total : Int) - lim) else none) := by
  unfold listIs ListSpec.listAt ListSpec.listAtItems
  iintro ⟨%pl, %s, %hlx, %hpl, %hs, Hp, Hit, Hm⟩
  iexists pl
  isplitr
  · ipureintro; exact hlx
  isplitr
  · ipureintro; exact hpl
  iexists s
  iframe

/-- **A list's error** whose outcome tells nothing (Draft §2, the driver's `EOther`): the
client's, or the 410 `interpretListError` makes of an `ErrCompacted` (`NewResourceExpired`: reason
`Expired`, code 410, no details; a form settled at Prove: the Draft's `expiredStatus`). -/
def listErr (c : StoreCfg GF Obj) (err : GoInterface) : IProp GF :=
  iprop(unkErr c err ∨ ∃ st : k8s_io.apimachinery.pkg.apis.«meta».v1.Status,
    apierrors.apiErrAt err (.status st []) ∗
    ⌜st.Reason' = go!"Expired" ∧ st.Code' = W32 410⌝)

instance listErr_persistent (c : StoreCfg GF Obj) (err : GoInterface) :
    Persistent (listErr c err) := by
  unfold listErr; infer_instance

/-- **An error of the kubernetes client** (`unkErr`'s first branch; D1 of the second third): not
`nil`, a leaf grpc's `status` accepts, an `rpctypes.EtcdError` value if of that type. -/
def kClientErr (err : GoInterface) : IProp GF :=
  iprop(⌜err ≠ GoInterface.nil ∧ clientErr err⌝ ∗ go_etcd_io.etcd.cache.v3.statusErrOk err ∗
    go_etcd_io.etcd.cache.v3.errCellOk err)

instance kClientErr_persistent (err : GoInterface) : Persistent (kClientErr (GF := GF) err) := by
  unfold kClientErr; infer_instance

open Iris.ProofMode in
theorem kClientErr_unkErr (c : StoreCfg GF Obj) (err : GoInterface) :
    kClientErr (GF := GF) err ⊢ unkErr c err := by
  unfold kClientErr
  iintro ⟨%h, #Hs, #Hc⟩
  iapply (unkErr_client c err h.1 h.2) $$ Hc Hs

/-- **`listErr` with the status's `Failure`** (k8s 7f-5a-P, E5: `interpretListError`'s post; the
watcher's `sendError` needs an `APIStatus` error's status to be a `Failure`). The first arm is the
client's error itself (`kClientErr`, 7f-5a-P step 5: `kErrOk` follows from it; `unkErr` by
`kClientErr_unkErr`). -/
def listErrF (c : StoreCfg GF Obj) (err : GoInterface) : IProp GF :=
  iprop(kClientErr err ∨ ∃ st : k8s_io.apimachinery.pkg.apis.«meta».v1.Status,
    apierrors.apiErrAt err (.status st []) ∗
    ⌜st.Reason' = go!"Expired" ∧ st.Code' = W32 410 ∧ st.Status' = go!"Failure"⌝)

instance listErrF_persistent (c : StoreCfg GF Obj) (err : GoInterface) :
    Persistent (listErrF c err) := by
  unfold listErrF; infer_instance

theorem listErrF_listErr (c : StoreCfg GF Obj) (err : GoInterface) :
    listErrF c err ⊢ listErr c err := by
  unfold listErrF listErr
  iintro (#H | ⟨%st, #H, %h⟩)
  · ileft; iapply kClientErr_unkErr $$ H
  · iright; iexists st; isplitl; · iexact H
    ipureintro; exact ⟨h.1, h.2.1⟩

/-- **A failed read's error** (Draft §3.5): the client's error (`kClientErr`, so `unkErr`; D1), and,
by its description (`descIs`, D29; the pure `errDesc` until errdesc stage 2b), a future revision only if the state `Q` fired at (for some
revision argument `R`, R1) is below `rev` (`rangeErrSound`'s future half); a compacted revision only with
`rangeErrSound`'s compacted half (C1's premise at `rev`; K10-32). -/
def readErrIs (c : StoreCfg GF Obj) (rev : w64) (Q : w64 → KVState → IProp GF)
    (err : GoInterface) : IProp GF :=
  iprop(kClientErr err ∗ ∃ d : GoString, go_etcd_io.etcd.cache.v3.descIs err d ∗
    □ (⌜d = go_etcd_io.etcd.cache.v3.futureRevDesc⌝ -∗
      ⌜∀ e : GoInterfaceOk, err = GoInterface.ok e →
        methodSet e.ty !! go!"Is" ≠ some (go.Signature [go.error] false [go.bool]) →
        e.ty = go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty⌝ -∗
      ∃ (R : w64) (σ : KVState), □ Q R σ ∗ ⌜σ.rev < sint.nat rev⌝) ∗
    □ (⌜d = go_etcd_io.etcd.cache.v3.compactedDesc⌝ -∗
      ⌜∀ e : GoInterfaceOk, err = GoInterface.ok e →
        methodSet e.ty !! go!"Is" ≠ some (go.Signature [go.error] false [go.bool]) →
        e.ty = go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty⌝ -∗
      ∃ (R : w64) (σ : KVState) (crev : Int), □ Q R σ ∗
        ⌜crev ≤ (σ.rev : Int) ∧ sint.Z rev ≤ (σ.rev : Int) ∧
          sint.Z (mvcc.rangeRev (W64 (σ.rev : Int)) rev) < crev⌝))

instance readErrIs_persistent (c : StoreCfg GF Obj) rev Q err :
    Persistent (readErrIs c rev Q err) := by
  unfold readErrIs; infer_instance

/-- **A compacted read's provenance** (K10-32): the read's update `Q` fired (for some revision argument `R`) at a
state `σ` with a compaction revision `crev ≤ σ.rev`, the revision asked `rev ≤ σ.rev` and `rangeRev(σ.rev, rev) <
crev` (`readErrIs`'s compacted half; with `σ.rev < 2^63` it excludes `rev ≤ 0`). -/
def compRead (rev : w64) (Q : w64 → KVState → IProp GF) : IProp GF :=
  iprop(∃ (R : w64) (σ : KVState) (crev : Int), □ Q R σ ∗
    ⌜crev ≤ (σ.rev : Int) ∧ sint.Z rev ≤ (σ.rev : Int) ∧
      sint.Z (mvcc.rangeRev (W64 (σ.rev : Int)) rev) < crev⌝)

instance compRead_persistent rev Q : Persistent (compRead (GF := GF) rev Q) := by
  unfold compRead; infer_instance

/-- **Where a list's failed read comes from** (K10-33): the client's error (`kClientErr`), a compacted read at the
first page's revision `rev` (`compRead`), or a later page of a paged list (`0 < lim`: only a positive limit
pages). -/
def listErrSrc (err : GoInterface) (rev lim : w64) (Q : w64 → KVState → IProp GF) : IProp GF :=
  iprop(kClientErr err ∨ compRead rev Q ∨ ⌜0 < sint.Z lim⌝)

instance listErrSrc_persistent err rev lim Q : Persistent (listErrSrc (GF := GF) err rev lim Q) := by
  unfold listErrSrc; infer_instance

/-- **The pages** (Draft §3.5): page `0` reads from `kp` with limit `lim0`; page `i + 1` from page
`i`'s last key and `"\x00"` (`store.go:903`), with the limit doubled up to `maxLimit` (10000,
`store.go:907-915`). -/
def pagesL (s : KVStore) (kp : GoString) (recur : Bool) (lim0 : Nat) : Nat → GoString × Nat
  | 0 => (kp, lim0)
  | i + 1 =>
    let p := pagesL s kp recur lim0 i
    ((((pageKvsL s kp recur p.1 (if recur then p.2 else 1)).1.getLast?.map EtcdKv.key).getD p.1) ++
        [W8 0],
      if p.2 < 10000 then min (2 * p.2) 10000 else p.2)

/-- **Page `i` has more** (`pagedChunks`' `hasMore`, `store.go:891`): its read found fewer key-values
than the scope from its start holds. -/
def pageMore (s : KVStore) (kp : GoString) (recur : Bool) (lim0 : Nat) (i : Nat) : Bool :=
  let p := pagesL s kp recur lim0 i
  let pg := pageKvsL s kp recur p.1 (if recur then p.2 else 1)
  decide (pg.1.length < pg.2)

/-- Every page's start key has the prefix (`Client.List.spec`'s continue-key premise): a page's
last key is in scope. -/
theorem pagesL_prefix (s : KVStore) (kp : GoString) (recur : Bool) (lim0 : Nat) :
    ∀ i, kp <+: (pagesL s kp recur lim0 i).1
  | 0 => List.prefix_refl _
  | i + 1 => by
    have ih := pagesL_prefix s kp recur lim0 i
    simp only [pagesL]
    apply List.IsPrefix.trans _ (List.prefix_append _ _)
    generalize hp : pagesL s kp recur lim0 i = p at ih
    cases hl : (pageKvsL s kp recur p.1 (if recur then p.2 else 1)).1.getLast? with
    | none => exact ih
    | some kv =>
      simp only [Option.map_some, Option.getD_some]
      have hm := List.mem_of_getLast? hl
      unfold pageKvsL at hm
      simp only at hm
      have hm' : kv ∈ s.kvs.filter fun v => kInScope kp recur v.key &&
          !decide (go.GoStringLt v.key p.1) := by
        by_cases h0 : (if recur = true then p.snd else 1) = 0
        · rw [if_pos h0] at hm; exact hm
        · rw [if_neg h0] at hm; exact List.mem_of_mem_take hm
      have := (List.mem_filter.1 hm').2
      simp only [Bool.and_eq_true] at this
      have h := this.1
      unfold kInScope at h
      split at h
      · exact of_decide_eq_true h
      · rw [of_decide_eq_true h]; exact List.prefix_refl _

/-- **A chunk value of page `i`** (`listChunk`, `store.go:873-878`) of the store `s` read at `R`. -/
def chunkIs (ch : k8s_io.apiserver.pkg.storage.etcd3.listChunk) (s : KVStore) (kp : GoString)
    (recur : Bool) (lim0 : Nat) (R : w64) (i : Nat) : IProp GF :=
  let p := pagesL s kp recur lim0 i
  let pg := pageKvsL s kp recur p.1 (if recur then p.2 else 1)
  iprop(ch.revision' ↦□ R ∗
    ⌜ch.count' = W64 (pg.2 : Int) ∧ ch.hasMore' = decide (pg.1.length < pg.2)⌝ ∗
    ∃ ps, ch.kvs' ↦* ps ∗ [∗list] q;kv ∈ ps;pg.1, txn.kvIs q kv)

/-- **`f` iterates the pages** (Draft §3.5, with B5's `P σ`; a one-shot, as `f` owns the cells it
mutates): for any `yield` and consumer invariant `J` (`J o i` before page `i`, `o` the first page's
state and revision once known), `f(yield)` calls `yield(page 0, nil)` with the state `σ` `Q` fired
at and `R` (`σ`'s revision, or `rev0`), then `yield(page i+1, nil)` while `yield` returned `true`
and page `i` had more (`pageMore`), each page of `σ`'s store at `R`; or `yield(zero, e)` once, on
an error (`listReadError`'s: too large only at the first page; `listErrSrc`, K10-33). `f` returns after a `yield` that
returned `false`, or after page `i` without more (the consumer's `J` after it). The thread token is
lent for the reads. -/
def pagesOk (c : StoreCfg GF Obj) (f : GoFunc) (kp : GoString) (recur : Bool) (rev0 lim0 : w64)
    (Q : w64 → KVState → IProp GF) (P : KVState → KVState → IProp GF) : IProp GF :=
  iprop(∀ (y : GoFunc) (J : Option (KVState × w64) → Nat → IProp GF) (Φ : val → IProp GF),
    threadTok -∗
    (∀ R, |==> □ [∧list] γv ∈ c.K.kvs, ⌜Q R = fun _ => iprop(True)⌝ ∨ kvReadAu γv (Q R)) -∗
    (□ ∀ R σ, □ Q R σ -∗
      |==> □ [∧list] γv ∈ c.K.kvs, ⌜P σ = fun _ => iprop(True)⌝ ∨ kvReadAu γv (P σ)) -∗
    J none 0 -∗
    (□ ∀ (σ : KVState) (R : w64) (i : Nat) (ch : k8s_io.apiserver.pkg.storage.etcd3.listChunk),
        J (if i = 0 then none else some (σ, R)) i -∗
        (if i = 0 then iprop(□ Q (W64 (σ.rev : Int)) σ ∗
            ⌜R = (if uint.Z rev0 = 0 then W64 (σ.rev : Int) else rev0) ∧ uint.nat R ≤ σ.rev⌝)
         else iprop(True)) -∗
        chunkIs ch (σ.at (uint.nat R)) kp recur (limN lim0) R i -∗
        WP (App (App (Val #y) (Val #ch)) (Val #GoInterface.nil))
          {{ v, ∃ b : Bool, ⌜v = #b⌝ ∗
            if b then J (some (σ, R)) (i + 1) else (threadTok -∗ Φ #()) }}) -∗
    (□ ∀ (o : Option (KVState × w64)) (i : Nat) (e : GoInterface), J o i -∗
        ((apierrors.tooLargeErrIs e ∗ ⌜o = none⌝ ∗
            ∃ (R : w64) (σ : KVState), □ Q R σ ∗ ⌜σ.rev < uint.nat rev0⌝) ∨
          (listErr c e ∗ listErrSrc e rev0 lim0 Q)) -∗
        WP (App (App (Val #y)
            (Val #(zero_val k8s_io.apiserver.pkg.storage.etcd3.listChunk))) (Val #e))
          {{ v, ∃ b : Bool, ⌜v = #b⌝ ∗ (threadTok -∗ Φ #()) }}) -∗
    (∀ σ R i, J (some (σ, R)) (i + 1) -∗
      ⌜pageMore (σ.at (uint.nat R)) kp recur (limN lim0) i = false⌝ -∗ threadTok -∗ Φ #()) -∗
    WP (App (Val #f) (Val #y)) {{ Φ }})

end defs

end k8s
end EtcdGrove
end Perennial
