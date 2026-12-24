/-
**etcd's flag values** (`pkg/v3/flags`) as its specs see them (real start-up, 2026-12-24; Lean-first, no
Rocq counterpart).

Each value type of the package has a predicate that owns the value and all it points to, in its pure state:

* `ownSelective p valids v` (`SelectiveStringValue`): the string `v`, one of `valids`;
* `ownStrings p ss` (`StringsValue`): the strings `ss`;
* `uint32Value` is one word: `p ↦ v`;
* `ownUniqueStrings p l` (`UniqueStringsValue`): a set of strings, given as its sorted list `l`;
* `ownUniqueURLs p st` (`UniqueURLs`): the texts of the URLs as a sorted list, the URLs, and the exceptions.

`sortedSet l xs`: `l` is the strings of `xs`, sorted, each once. `joinComma l` is their text.

`envName prefix name` is the environment variable of the flag `name` (`FlagToEnv`).
-/
module

public import Proof.go_etcd_io.etcd.pkg.v3.flags.PkgInit
public import Proof.flag.Values
public import Proof.go_etcd_io.etcd.client.pkg.v3.types.URLs

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI map

namespace flags

/-- `l` is the strings of `xs`, sorted, each once. -/
def sortedSet (l xs : List GoString) : Prop := l.Pairwise go.GoStringLt ∧ ∀ x, x ∈ l ↔ x ∈ xs

/-- The strings `l` separated by commas. -/
def joinComma (l : List GoString) : GoString := go!",".intercalate l

/-- A byte of a flag's name in the name of its environment variable: `-` becomes `_`, a lower-case letter its
upper case. -/
def envByte (c : w8) : w8 :=
  if c = 45 then 95 else if 97 ≤ c.toNat ∧ c.toNat ≤ 122 then c - 32 else c

/-- **The environment variable of the flag `name`** (`FlagToEnv`). -/
def envName (pre name : GoString) : GoString := pre ++ (go!"_" ++ name.map envByte)

/-- A name whose environment variable the specs give: ASCII, and shorter than `strings.Builder` can grow. -/
def envNameOk (name : GoString) : Prop := (∀ c ∈ name, c.toNat < 128) ∧ name.length < 2 ^ 61

/-- The state of a `UniqueURLs`. -/
structure URLsSt [GooseExts] where
  /-- the texts set (Go's `Values`), sorted -/
  texts : List GoString := []
  /-- the URLs (Go's `uss`) -/
  urls : List _root_.Perennial.net.url.URL := []
  /-- the texts accepted as they are (Go's `Allowed`) -/
  allowed : List GoString := []

/-- **What `Set(s)` does to a `UniqueURLs`**: nothing when it has the text `s`; it adds an exception's text to
those it has; and one plain URL (`http://host:port`) replaces what it has. -/
def urlsSet [GooseExts] [GoGlobalContext] (st : URLsSt) (s : GoString) (st' : URLsSt) : Prop :=
  if s ∈ st.texts then st' = st
  else if s ∈ st.allowed then
    ∃ l, sortedSet l (s :: st.texts) ∧ st' = { st with texts := l }
  else ∃ u, types.parsedPeerURL s u ∧ st' = { st with texts := [s], urls := [u] }

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- The Go map `r` (a `map[string]struct{}`) has the keys `l`. -/
def ownKeys (r : Loc) (l : List GoString) : IProp GF :=
  iprop(∃ m : GMap GoString Unit, r ↦$ m ∗ ⌜∀ k, k ∈ l ↔ (m !! k).isSome⌝)

/-- **The `SelectiveStringValue` at `p` is `v`**, and accepts `valids`. -/
def ownSelective (p : Loc) (valids : List GoString) (v : GoString) : IProp GF :=
  iprop(∃ r : Loc, p ↦ (go_etcd_io.etcd.pkg.v3.flags.SelectiveStringValue.mk v r) ∗ ownKeys r valids)

/-- **The `StringsValue` at `p` holds `ss`.** -/
def ownStrings (p : Loc) (ss : List GoString) : IProp GF :=
  iprop(∃ s : GoSlice, p ↦ s ∗ s ↦* ss)

/-- **The `UniqueStringsValue` at `p` holds the strings `l`**, sorted. -/
def ownUniqueStrings (p : Loc) (l : List GoString) : IProp GF :=
  iprop(∃ r : Loc, p ↦ (go_etcd_io.etcd.pkg.v3.flags.UniqueStringsValue.mk r) ∗ ownKeys r l ∗
    ⌜l.Pairwise go.GoStringLt⌝)

/-- **The `UniqueURLs` at `p` is in the state `st`.** -/
def ownUniqueURLs (p : Loc) (st : URLsSt) : IProp GF :=
  iprop(∃ (r : Loc) (s : GoSlice) (a : Loc), p ↦ (go_etcd_io.etcd.pkg.v3.flags.UniqueURLs.mk r s a) ∗
    ownKeys r st.texts ∗ s ↦* st.urls ∗ ownKeys a st.allowed ∗ ⌜st.texts.Pairwise go.GoStringLt⌝)

/-- **`os.Environ()` returns the entries `env`**, each short enough for `strings.SplitN`: what the package needs of
the environment, as an explicit premise (`os.Environ` has no spec in this repository yet). -/
def environIs (env : List GoString) : Prop :=
  (∀ e ∈ env, e.length < 2 ^ 63 - 1) ∧
  {{ (True : IProp GF) }}
    (App (Val (@! os.Environ)) (Val #()))
  {{ (sl : GoSlice), RET #sl; sl ↦* env }}

end defs

/-! ### Sorted lists of strings -/

theorem lt_trichotomy (a b : GoString) : go.GoStringLt a b ∨ a = b ∨ go.GoStringLt b a := by
  by_cases h1 : go.GoStringLt a b
  · exact .inl h1
  by_cases h2 : go.GoStringLt b a
  · exact .inr (.inr h2)
  · exact .inr (.inl (go.goStringLt_eq_of_not_lt h1 h2))

theorem sorted_nodup {l : List GoString} (h : l.Pairwise go.GoStringLt) : l.Nodup :=
  List.Pairwise.imp (S := fun a b => a ≠ b) (fun hab e => by subst e; exact go.goStringLt_irrefl _ hab) h

/-- Two sorted lists with the same strings are the same. -/
theorem sorted_ext {l l' : List GoString} (h : l.Pairwise go.GoStringLt) (h' : l'.Pairwise go.GoStringLt)
    (hm : ∀ x, x ∈ l ↔ x ∈ l') : l = l' := by
  have hp : l.Perm l' := (List.perm_ext_iff_of_nodup (sorted_nodup h) (sorted_nodup h')).2 hm
  exact hp.eq_of_pairwise (fun a b _ _ h1 h2 => absurd h2 (go.goStringLt_asymm h1)) h h'

theorem sortedSet_unique {l l' xs : List GoString} (h : sortedSet l xs) (h' : sortedSet l' xs) : l = l' :=
  sorted_ext h.1 h'.1 fun x => (h.2 x).trans (h'.2 x).symm

theorem sortedSet_self {l : List GoString} (h : l.Pairwise go.GoStringLt) : sortedSet l l := ⟨h, fun _ => Iff.rfl⟩

theorem sortedSet_singleton {l : List GoString} {x : GoString} (h : sortedSet l [x]) : l = [x] :=
  sortedSet_unique h (sortedSet_self (List.pairwise_singleton _ _))

/-- Every list of strings has its sorted set. -/
theorem sortedSet_exists (xs : List GoString) : ∃ l, sortedSet l xs := by
  classical
  induction xs with
  | nil => exact ⟨[], .nil, fun _ => Iff.rfl⟩
  | cons x xs ih =>
    obtain ⟨l, hl, hm⟩ := ih
    refine ⟨l.filter (fun y => decide (go.GoStringLt y x)) ++ x :: l.filter (fun y => decide (go.GoStringLt x y)),
      ?_, fun y => ?_⟩
    · refine List.pairwise_append.2 ⟨hl.filter _, List.pairwise_cons.2 ⟨fun y hy => ?_, hl.filter _⟩, ?_⟩
      · simpa using (List.mem_filter.1 hy).2
      · intro a ha b hb
        have ha' : go.GoStringLt a x := by simpa using (List.mem_filter.1 ha).2
        rcases List.mem_cons.1 hb with rfl | hb
        · exact ha'
        · exact go.goStringLt_trans ha' (by simpa using (List.mem_filter.1 hb).2)
    · simp only [List.mem_append, List.mem_cons, List.mem_filter, decide_eq_true_eq, ← hm]
      constructor
      · rintro (h | h | h)
        · exact .inr h.1
        · exact .inl h
        · exact .inr h.1
      · rintro (h | h)
        · exact .inr (.inl h)
        · rcases lt_trichotomy y x with h' | h' | h'
          · exact .inl ⟨h, h'⟩
          · exact .inr (.inl h')
          · exact .inr (.inr ⟨h, h'⟩)

/-- What `sort.Strings` makes of the keys of a set is its sorted list. -/
theorem sorted_of_keys {l keys xs : List GoString} (hl : l.Pairwise go.GoStringLt) (hnd : keys.Nodup)
    (hk : ∀ k, k ∈ keys ↔ k ∈ l) (hp : keys.Perm xs)
    (hs : ∀ (i j : Nat) (xi xj : GoString), xs[i]? = some xi → xs[j]? = some xj → i < j → go.GoStringLe xi xj) :
    xs = l := by
  have hnx := hp.nodup_iff.1 hnd
  refine sorted_ext ?_ hl fun x => hp.mem_iff.symm.trans (hk x)
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  rcases hs i j _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj) hij with h | h
  · exact absurd h (List.pairwise_iff_getElem.1 hnx i j hi hj hij)
  · exact h

/-- One more key: a loop that inserts the strings of `xs` in order. -/
theorem keys_step {xs : List GoString} {m : GMap GoString Unit} {i : Nat} {x : GoString}
    (h : ∀ k, k ∈ xs.take i ↔ (m !! k).isSome) (hx : xs[i]? = some x) :
    ∀ k, k ∈ xs.take (i + 1) ↔ ((<[x := ()]> m : GMap GoString Unit) !! k).isSome := by
  intro k
  rw [List.take_add_one, hx]
  by_cases e : x = k
  · subst e; rw [GMap.lookup_insert]; simp
  · rw [GMap.lookup_insert_ne _ _ e, List.mem_append, h k]
    simp [Ne.symm e]

end flags

end EtcdGrove
end Perennial
