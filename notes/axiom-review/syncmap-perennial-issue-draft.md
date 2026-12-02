# Draft Perennial issue (not filed): the `sorry` `TypedPointsto` instances of axiomatized types are heap-independent

*Draft by h66 (helper of i76), 2026-12-01, from h65's review of this repository's `sync.Map` axioms
(`quepaxa-serve-wild-syncmap.md`, "Independent review (h65)"). For the lead to relay; not posted.*

**Title.** Generated `TypedPointsto` instances of axiomatized types (`sorry -- axiomatized type`) do
not depend on the heap's `HeapGS`, so they are one proposition across machines and generations

**Body.**

`TypedPointsto` (`Perennial/Golang/Theory/PostLifting.lean`) has no heap parameter: an instance's
`typedPointstoDef` is heap-dependent only if the instance's own term mentions `hG`. A translated
struct's generated instance does (through its fields' points-tos, down to the heap's `↦`). But the
instance of an axiomatized type is `sorry` (e.g. `Perennial/GeneratedProof/internal/sync.lean`,
`HashTrieMap_typed_pointsto`): its type does not mention the section variable `hG`, so Lean leaves
`hG` out of its signature, and the instance is a single `TypedPointsto` for every `HeapGS`.

Why it matters. Crash adequacy and the distributed adequacy share invariants across generations and
machines while giving each its own `GooseLocalGS`; a heap resource is sound across them only because
it is indexed by that local state. A heap-independent points-to of a type `T` at `l` made in one
process can be kept in an invariant and used in another process whose `T` sits at the same `l`, e.g.
a package-level variable (`GlobalVarAddr` steps to the same `globalAddr` in every process). For
`sync.Map` (whose fields are `noCopy`, a `True` points-to, and a `HashTrieMap`), the whole typed
points-to of `var M sync.Map` is then process-independent: a restarted process gets a second copy of
its live map's points-to. Any spec that turns such a points-to into exclusive ownership (here: "a zero
`sync.Map` is an empty map") then yields two owners of one live map, and a `Load` after a `Store`
provably misses. The Go program in `notes/axiom-review/syncmap-crash/` (etcd-grove) shows the
real behaviour the logic must not contradict.

Today the instances are `sorry`, so any result using them is already flagged by `#print axioms`; the
point is the shape of the eventual replacement, and of any downstream restatement of the `sorry` as
an axiom "word for word" (etcd-grove did exactly that and had to re-index it).

**Proposed.**
1. When an axiomatized type's instances are given (a model, or an overlay as for `sync.Pool`), make
   them heap-indexed (through the heap's `↦`, or a binder `[hG : HeapGS hlc GF]` in the instance's own
   signature, since `include` does not keep an unmentioned section variable on an `axiom`/`sorry`).
2. Meanwhile, generate the `sorry` instances with an explicit `[hG : HeapGS hlc GF]` binder, so that a
   downstream restatement inherits the right shape.
3. Optionally, a linter or `#check` test that every `TypedPointsto` instance of a package mentions
   `HeapGS`.

Related: etcd-grove #79 (a verified Go model of `sync.Map` / `internal/sync.HashTrieMap` in Perennial).
