/-
Lean-first (no Rocq counterpart).

# etcdapi: the checker's generators (2026-12-06, W2 of `notes/bbolt-etcdapi-proof.md`, §F "W2, the checker")

What `check.go`'s random generators return, exactly (each a pure predicate on the value):

- `genBucket s`: `bucket()`, one letter of `buckets = "abc"`;
- `genKey k`: `key()`, one or two letters of `keyLetters = "abcd"`;
- `genVal v`: `randomValue()`, 1 to `largeValue = 16384` copies of one letter of "abcd"
  (`'a' + rand.Intn(4)`; never empty);
- `genOp w o`: `randomOp(w)`: in a writable transaction any kind but `opSnapshot`, in a read-only
  one a read (`opSnapshot` included); a random bucket and key; a value for a put only; a range end
  (absent or a key) and a limit below 4 for a range only, every other field empty.

The protocol's facts on operations (non-empty names, keys and values, values at most 16384 bytes, no
write in a read-only transaction, no snapshot in a writable one) follow from `genOp`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.ModelDefs

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

/-- The letters of the keys and values (`keyLetters`; `randomValue`'s `'a' + rand.Intn(4)`). -/
def genLetters : List w8 := go!"abcd"

/-- `bucket()`'s results: one letter of `buckets = "abc"`. -/
def genBucket (s : GoString) : Prop := ∃ c ∈ (go!"abc" : List w8), s = [c]

/-- `key()`'s results: one or two letters of `keyLetters`. -/
def genKey (k : GoString) : Prop := (k.length = 1 ∨ k.length = 2) ∧ ∀ c ∈ k, c ∈ genLetters

/-- `randomValue()`'s results: 1 to `largeValue` (16384) copies of one letter. -/
def genVal (v : GoString) : Prop :=
  ∃ (c : w8) (n : Nat), c ∈ genLetters ∧ 1 ≤ n ∧ n ≤ 16384 ∧ v = List.replicate n c

section ops
variable [GooseExts]

/-- `randomOp(w)`'s results. -/
def genOp (w : Bool) (o : EOp) : Prop :=
  (if w then o.Kind'.toNat ≤ 9 ∧ o.Kind' ≠ kSnapshot else o.Kind'.toNat ≤ 5) ∧
  genBucket o.Bucket' ∧ genKey o.Key' ∧
  (if o.Kind' = kPut then genVal o.Val' else o.Val' = []) ∧
  (if o.Kind' = kRange then (o.End' = [] ∨ genKey o.End') ∧ o.Limit'.toNat < 4
   else o.End' = [] ∧ o.Limit' = 0)

end ops

end bbolt_etcdapi
end EtcdGrove
end Perennial
