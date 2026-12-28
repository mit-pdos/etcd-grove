# `reflect.Append.wp_proof`: did its missing length premise make it false? (2026-12-28)

**Verdict: no. The old axiom was true of Go, and no stronger than its proof gives.** It is now a theorem over
Perennial's translated body, with the same precondition.

**The question.** Go's `Append(s, x)` panics ("reflect.Value.Grow: slice overflow") when `len(s) + 1` overflows an `int`
(go1.27.3 `reflect/value.go`, `Value.grow`). The axiom had no premise on the length.

**Why the precondition excludes it.** It owns the elements in full (`s ↦* os`), and its element type is fixed: the
example's `Obj`, whose fields hold heap cells. Fully owned cells are at distinct addresses below `maxAddr = 2^47`, so `os`
has fewer than `2^47` elements (`objSlice_length_lt`, `Proof/reflect/Append.lean`, from Perennial's
`ownSlice_length_lt_maxAddr_of_fields`). In Go, `make([]Obj, n)` already panics at `n = 2^47`.

**A version that would be false**: one over any element type. With elements of size zero, `make([]struct{}, math.MaxInt)`
succeeds and `Append` to it panics. A spec generalized from `Obj` needs the premise `os.length + 1 < 2 ^ 63`, as
Perennial's `reflect.wp_Append` has it.

**The rest of the postcondition, against Go.** The backing array is shared when there is spare capacity and new when
there is not; the axiom's `∃ s'` claims neither, and consumes the old elements and capacity, so a caller cannot rely on
either. It says nothing of the new capacity's size. The variable is unchanged, as `extendSlice` copies the header.
Running out of memory is outside the model, as for the built-in `append`.

**What did change in the spec**: the result is described by Perennial's `Value.holds` and a flag fact in place of the
opaque `reflSliceV`.

Go: `examples/axiomcx/reflectappend` (go1.27.3: the overflow panic at `struct{}`, no `[]Obj` of `2^47` elements, sharing
with and without spare capacity).

**Correction.** Earlier on 2026-12-28 this branch added the premise `os.length + 1 < 2 ^ 63` (and bounds on the items in
`listContractOk'`, `store.processListItem.spec` and `store.appendChunk.spec`), saying that the old axiom claimed too much.
It did not; the premise and the bounds are removed.
