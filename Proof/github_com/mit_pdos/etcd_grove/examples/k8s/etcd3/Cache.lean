/-
Lean-first (no Rocq counterpart).

# k8setcd3: the clients' cached objects (stage 7b)

`Gen` draws a `Delete` or a `GuaranteedUpdate` with its client's cached object (the test's
`cachedObj`: the client's last answer with a name), which the store takes as its
`cachedExistingObject`: an object the key held at its resource version (`versionAt`, the store's
`cachedOk`). The table `cache` holds them, under its `sync.Mutex` (`dobjOf`, `cachedOf`,
`cachedObjOk` are in `Inv.lean`, which the call invariants need):

- `cachedObjOk c ob`: the object fits a `DObj` (`dobjOf`), its resource version is not `0`, and
  **every key under the store's prefix** held it at that resource version (`versionAt`): `Gen`
  hands a client's cached object to an operation on any key, not only on the one it came from (the
  store takes it at `pathPrefix ++ k`, under `c.pfx`). For another key it holds as no other key
  under the prefix changes at that revision (`oneKeyRevs`, in the
  instance's invariant); for its own key, the answer's object is the one written at its resource
  version (or, for a `Delete`'s answer, none is: the key was deleted there). Review round 2 (F1):
  not every key, as the store's contract says nothing of keys outside its prefix.
- `oneKeyRevs c n` (the invariant's clause, review round 2 F1/F2; in `Inv.lean`, `histOwn`):
  each revision from `1` to `n` has its changes recorded in the history, with at most one key under
  the prefix (etcd's first revision: none; the seed's puts, `Apply`'s writes: one each).
- `cacheInv c tbl`: the table's map, owned, every entry `cachedObjOk` (persistent facts: `Apply`
  adds an entry from an answer it has the facts of, `Gen` reads one).
- (K8-41, I1) the bound `B`: `cacheInv c tbl B` keeps every object of both maps at a resource version below `B`
  (`mapRVsBelow`; `put`/`putW` take it, `Record` from the answer's `OutRevsBelow B`), so that `Gen`'s inputs name
  revisions below `max(floor, B) + 201`; `isCache c tbl` is `isCacheB c tbl (2 ^ 64)`, no bound.
- `isCacheB c tbl B`: the mutex, with `cacheInv` as its lock invariant (persistent); and (stage E of
  7f-6) the read-only fields `watch`, `unary`, `total` (whether the clients from `unary` on are
  watchers, the unary operations' count) and the `done` counter in an invariant (no fact on its
  value: Go's `Add` wraps, and `Gen` only compares it). The watchers' map (`wobjs`) is in the lock
  invariant with no fact on its entries (G2: a watcher only reads its object's resource version).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Inv
public import Perennial.Proof.sync.Base
public import Perennial.Proof.sync.atomic.Base

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_etcd3

open Iris Iris.BI Iris.ProofMode k8s
open github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 (Input Output Obj item)


section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]

/-- **Every object of the map `m` is at a resource version below `B`** (K8-41, I1: the cache's bound). -/
def mapRVsBelow (B : Nat) (m : GMap w64 Obj) : Prop :=
  ∀ k ob, m !! k = some ob → uint.nat ob.ResourceVersion' < B

theorem mapRVsBelow_empty (B : Nat) : mapRVsBelow B (∅ : GMap w64 Obj) := by
  intro k ob h; simp at h

theorem mapRVsBelow_insert {B : Nat} {m : GMap w64 Obj} (k : w64) (o : Obj) (hm : mapRVsBelow B m)
    (ho : uint.nat o.ResourceVersion' < B) : mapRVsBelow B (<[k := o]> m) := by
  intro k' ob h
  rcases (GMap.lookup_insert_Some m k k' o ob).1 h with ⟨-, rfl⟩ | ⟨-, h'⟩
  · exact ho
  · exact hm k' ob h'

/-- Every resource version is below `2 ^ 64` (`isCache`'s bound). -/
theorem rv_lt64 (o : Obj) : uint.nat o.ResourceVersion' < 2 ^ 64 := by word

/-- **The table's state** (`cache`'s lock invariant; see the file header): its map, owned, every
entry a cached object; (K8-41, I1) every object of either map at a resource version below `B`. -/
def cacheInv (c : StoreCfg GF DObj) (tbl : Loc) (B : Nat) : IProp GF :=
  iprop(∃ (mp : GoMap) (m : GMap w64 Obj) (mpw : GoMap) (mw : GMap w64 Obj),
    tbl.[github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.cache, go!"objs"] ↦ mp ∗ mp ↦$ m ∗
    ([∗map] _id ↦ ob ∈ m, cachedObjOk c ob) ∗
    tbl.[github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.cache, go!"wobjs"] ↦ mpw ∗ mpw ↦$ mw ∗
    ⌜mapRVsBelow B m ∧ mapRVsBelow B mw⌝)

/-- The `done` counter's invariant's namespace. -/
def cacheDoneN : Namespace := nroot .@ "k8setcd3_done"

/-- **The table** (see the file header; persistent): its mutex, with `cacheInv` at `B`; its read-only
fields; its `done` counter. -/
def isCacheB (c : StoreCfg GF DObj) (tbl : Loc) (B : Nat) : IProp GF :=
  iprop((∃ γm, sync.isMutex γm (tbl.[github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.cache, go!"mu"])
    (cacheInv c tbl B)) ∗
    (∃ (w : Bool) (u t : w64),
      tbl.[github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.cache, go!"watch"] ↦□ w ∗
      tbl.[github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.cache, go!"unary"] ↦□ u ∗
      tbl.[github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.cache, go!"total"] ↦□ t) ∗
    inv cacheDoneN (∃ v : w64, sync.atomic.ownInt64
      (tbl.[github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.cache, go!"done"]) (DFrac.own 1) v))

instance isCacheB_persistent (c : StoreCfg GF DObj) (tbl : Loc) (B : Nat) :
    Persistent (isCacheB (GF := GF) c tbl B) := by
  unfold isCacheB; infer_instance

/-- **The table, with no bound** (the single-process result's: every `w64` is below `2 ^ 64`). -/
abbrev isCache (c : StoreCfg GF DObj) (tbl : Loc) : IProp GF := isCacheB c tbl (2 ^ 64)

/-- **The cache's floor is `f`** (k8s 7g, D7g-1: `Gen` raises a drawn non-zero resource version below it
to it): its `floor` field, read-only, below `2 ^ 62` (so that a floored resource version still parses below
`2 ^ 63`). -/
def cacheFloor (tbl : Loc) (f : w64) : IProp GF :=
  iprop(tbl.[github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.cache, go!"floor"] ↦□ f ∗ ⌜uint.Z f < 2 ^ 62⌝)

instance cacheFloor_persistent (tbl : Loc) (f : w64) : Persistent (cacheFloor (GF := GF) tbl f) := by
  unfold cacheFloor; infer_instance

/-- **An input's cached object is one** (`Gen`'s output): if the input uses one. -/
def cachedIn (c : StoreCfg GF DObj) (x : Input) : IProp GF :=
  if x.UseCached' then cachedObjOk c x.Cached' else iprop(True)

instance cachedIn_persistent (c : StoreCfg GF DObj) (x : Input) :
    Persistent (cachedIn (GF := GF) c x) := by
  unfold cachedIn; split <;> infer_instance

end defs

end k8s_etcd3
end EtcdGrove
end Perennial
