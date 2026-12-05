# The `models/json` change of 2026-12-04: element dispatch and string decoder

One change to the trusted `encoding/json` model, decided on mit-pdos/etcd-grove#50 (7404037429,
7404355989) and #85 (7404301648, 7404308584, 7404330964): B3's `**T` (`snapshotmeta.ReadMembers`),
T2's `*[]*T` (`getClusterFromRemotePeers`) and T3a's string decoder (escapes, surrogates, U+FFFD),
with one difference-test suite, one `models/README.md` entry, one `axiom` review and one land
request. Two halves on two branches:

- **dispatch** (`json-model/2026-12-04`, session 94365971): the element dispatch below;
- **string decoder** (`json-strdec/2026-12-04`, the #85 lead): `models/jsoncodec`'s `Str` and key
  decoder, its Lean model and proofs; merged into `json-model` when both are green.

## The dispatch half (Go side: done)

`models/encoding/json/model.go`, "The element dispatch" (`unmarshalElems`, called by `Unmarshal` and
`Decoder.Decode` after a value's own `JSONModelUnmarshal` and before the registered codec): for `v` a
pointer to an unnamed `*T`, or to a slice (any slice type) of unnamed `*T`, where `*T` has jsongen's
generated methods and `v` has no `UnmarshalJSON` or `UnmarshalText` of its own, the model decodes as Go's reflection does (encoding/json/v2's
`makePointerArshaler` and `makeSliceArshaler` under the v1 options, transcribed with citations),
through Perennial's `reflect` model: `New`, `Zero`, `Value.{Set, Elem, IsNil, Interface, Type,
Kind, Len, Cap, Index, SetLen, Grow}`, and `MakeSlice(t, 0, 0)` for `[]` (Go's `emptySlice`). Not
`Append`. Facts the transcription keeps (measured, `testdata/elems.golden`):

- the whole input is validated first (a syntax error changes nothing); a nil `v` is an error before
  that;
- `null` sets the pointer or the slice to nil; a pointer that is nil gets a new `T` before decoding
  (also on an error in `T`'s decoding, which leaves the new `T` partly decoded); a non-nil one is
  decoded into (merging);
- a slice's length is set to its capacity before the elements: elements in the old capacity, also
  beyond the old length, are decoded into as they are (merging; a stale `*T` there is reused);
  growth is `Grow(1)` at the capacity, then the length is the new capacity; at the end the length is
  the element count, or for `[]` a new empty slice (capacity 0);
- an element's error is kept (the first) and decoding goes on; a non-array is an error and leaves
  the slice.

**New generated method**: the dispatch needs the scanner without a registered codec (etcd's program
registers none: T2's decision, no `RegisterJSON()`), to validate the input and to find each element's
end, and a standard-library package cannot import `models.lab/jsoncodec`. So jsongen's same-package
mode emits one more reserved method per root, `func (*T) JSONModelScan(b []byte, eof bool) (uint64,
uint64) { return jsoncodec.Scan(b, eof) }` (`jsongen_core.py`, THE SAME-PACKAGE METHODS). It is the
only generator change: the decoding stays in the model (not the generator workaround #50 7404355989
rejected).

**No `*[]T` of values (2026-12-04, the `axiom` review, `notes/axiom-review/json-model-2026-12-04.md`).**
The first version decoded an element `T` of a `*[]T` at a new `*T` holding a copy, copied back after,
as a documented deviation ("only the address differs"). The review refuted it: values differ too (an
element whose pointer field points into the element itself, `s[0].P = &s[0].ID`: Go's in-place writes
through `P` survive, the copy-back overwrites them, CX2; a panic recovered mid-element, CX3). So a
slice of non-pointer `T` is no longer taken (the codec, or stuck) until Perennial models
`reflect.Value.Addr` (decode at `sv.Index(i).Addr()`). etcd needs only `**T` and `*[]*T`.
And a `v` with `UnmarshalJSON` or `UnmarshalText` (a named slice type with its own method, which Go
calls first) is not taken either (CX1: the model decoded `*Ms` by its elements where Go calls
`(*Ms).UnmarshalJSON`); v2's `UnmarshalJSONFrom` names `encoding/json/jsontext`'s `Decoder`, which
no program of the model can name.

**Stuck as before** (no codec: `getCodec`'s stuck; tested): `***T`, `*[]**T`, `*[][]T`, `*[]T` of
values, a slice type with decoding methods, a named pointer type as `*T`, and `*T`'s methods by
promotion (`*[]Wrap`, `**Wrap`, `*[]*Wrap`: the generated method is stuck for another type).

**Evidence**: `models/internal/jsonpkgtest/dispatch_elems_test.go` (`TestDispatchElems`: 204 cases,
`**Member` with a nil and a set inner pointer over 13 inputs (null, invalid, wrong kinds, an error
mid-decode), `**Rec`, `**Ctx`, `*[]*Member` and `*[]Member` from nil, empty, length 2, length 1 in
capacity 3 with stale elements, a nil element, over 18 inputs (`[]`, `null`, one and many elements,
null elements, element errors, growth past capacity, non-arrays, invalid input), a named slice type,
nil targets, `*[]Rec`, `*[]token`; the golden transcript written by the real build, reproduced by the
model's; `TestDispatchElemsStuck`: the stuck shapes), run in both builds by
`internal/jsonstreamtest/run.sh`. `Member` there is a copy of etcd's `membership.Member` (the generated
methods of the real package exist only in `jsonmodel_forks.py`'s scratch module). (Since the
review: the `*[]Member`, `*[]Rec`, `*[]token` cases moved to `TestDispatchElemsStuck`, with three
slice types with their own `UnmarshalJSON`/`UnmarshalText`; the golden lost their 75 lines, the rest
unchanged.)

## Pending (superseded: see "Status of the Lean side" at the end)

- **Merge `json-strdec/2026-12-04`** (T3a) into this branch.
- **One `models/README.md` entry** for the combined change: the dispatch half's is written (the
  json/ row: the reserved methods with `JSONModelScan`; the encoding/json row: the element dispatch,
  the copy-back deviation "lift when Perennial's `Value.Addr` is modelled", `dispatch_elems_test.go`;
  coordinator-E approved `JSONModelScan` and the deviation, #50 7406136486); the jsoncodec row's
  T3a decoder comes with the merge.
- **One `axiom` review** of the combined change (the model's new text, `JSONModelScan`, T3a's
  decoder), after the merge.
- The Lean side, after the Perennial pin bump (below).

## The Lean side (after the Perennial pin bump)

The pin bump is needed: the reflect operations above are modelled only from Perennial
`reflect-new-set` (`316fa9024`, queued to land); at today's pin they are `gomodel.Stuck()`.

1. **Retranslate** (`etc/goose.py`): every project with `std_models` `encoding/json` (the model's new
   functions; the main tree's `Code/encoding/json.lean`, `Net/`, `Vr/` and the other parts) and every
   project with `jsonmodel_roots` (etcd's membership roots, raft's `raftpb.ConfState`, go-vsr's
   events: the new `JSONModelScan` methods). Both together with T3a's `jsoncodec` translation.
2. **Perennial specs still missing** (to propose there, `notes/perennial-changes.md`):
   `reflect.Value.Cap` and `reflect.Value.Grow` (their primitives `SliceCap`, `SliceGrow` have specs,
   the `reflect` wrappers do not), and `reflect.MakeSlice` (at `len = cap = 0` is enough; `MakeSliceAt`
   has a spec). `New`, `Zero`, `Set`, `Len`, `Index`, `SetLen`, `ValueOf`, `Value.{Elem, IsNil,
   Interface, Type, Kind}`, `rtype.{Elem, Kind}` have specs at `316fa9024`.
3. **The model's new functions** (`Spec/encoding/json/Codec/`, `Proof/encoding/json/Codec/`):
   `elemCodec`, `ptrCodec`, `validBy` (as `valid`, over `JSONModelScan`'s `scanOk`), `isNull`,
   `unmarshalPtr`, `unmarshalElem`, `unmarshalSlice` (a loop invariant over the elements: decoded
   prefix, stale suffix in capacity, first error), `jsonKind`, `unmarshalElems`.
4. **`Unmarshal` and `Decoder.Decode` re-proved** (`Codec/Unmarshal.lean`, `DecoderModel.lean`):
   `unmarshalVia` gains the element route between the method route and the codec route. The codec
   route now first runs `unmarshalElems`' shape test: a lemma that for a pointer to a struct (and any
   target with no `modelElem` element) it returns `false` with no effect, from the reflect specs.
5. **Callers of `unmarshalVia`**: `Proof/encoding/json/{Unmarshal,Registry,Results}.lean` (etcd's
   `ConfigChangeContext`) and `Vr/`'s json lemmas (`events/DecodeFrame`, `events/FromDecoder`,
   `log/LogsJson`, `vsrnetjson/*`, `vsrwire/Hook`, `vsrnet/JsonHyps`, `Spec/{json,jsonlib,events}`):
   their targets are pointers to structs, so step 4's lemma restores them.
6. **`JSONModelScan` per root**: a spec and proof per root that needs it (`Member`'s first:
   `jsoncodec.Scan`'s `scanOk`); and `Member__JSONModelUnmarshal`'s spec and proof (only
   `ConfigChangeContext`'s exist).
7. **etcd's uses**: `json.Unmarshal` into `**membership.Member` (`snapshotmeta.ReadMembers`, B3:
   `membersOf` as the decoder's fold, #50 7404037429) and into `*[]*membership.Member`
   (`getClusterFromRemotePeers`, T2), each a spec in `Spec/encoding/json/` proved through the element
   route.
8. `etc/tcb-report.py --check`, the collections, and the `axiom` review's verdict recorded.

## Status of the Lean side (2026-12-04, branch `json-model-lean/2026-12-04`)

Pin `ce844c5f4` (Perennial `lean` with `reflect-new-set` and `reflect-cap-grow`); `T3a` merged; the
review's fixes (CX1, CX2) applied to the model, its test and the translation.

Done (proved, linked in `Proof/encoding/json/Results.lean`, Lean's three axioms only):
- `elemCodec`, `ptrCodec` (its three cases), `validBy` (`valid`'s proof over `JSONModelScan`'s
  `scanOk`; the pure lemmas moved to `Proof/encoding/json/ValidLemmas.lean`);
- `unmarshalElems`' **no-route case** (`unmarshalElems.spec` over `elemsNone`, the inductive
  `ElemsNone` in `Registry.lean`: a pointer to a non-pointer non-slice, `**E` and `*[]*E` with `*E`
  lacking the methods, `*[]E` of values), the step-4 lemma above;
- `unmarshalVia`'s codec route takes `elemsNone ptr`; `Unmarshal` re-proved over it; vr's caller
  (`*[]log.Log`, `log.logs_elemsNone`) discharges it. The method-route callers are unchanged.

Superseded by "Status (json-routes, 2026-12-04)" below.

## Status (json-routes, 2026-12-04, branch `json-routes/2026-12-04`)

Pin `4dcb86039` (Perennial `reflect-indir-ptr`: `Value.IsNil`, `Value.Interface` of an addressable pointer).

Done (proved, linked; no axiom, `sorry` or premise added):
- the **pointer route**: `isNull`, `unmarshalPtr` (its three cases: nil `*q` gets a `reflect.New` `T`,
  non-nil `*q` decoded in place, `null` sets `*q` nil), `unmarshalElems.spec.2` and `Unmarshal.spec.2`
  (conjunctions: `.1` the old triple; ledger 2026-12-04). Vocabulary in `Proof/encoding/json/Elems.lean`
  (`elemOk`, `ptrDec`, `ptrRet`, `ptrUnmarshalRet`, `isNullB`, `scanNonSpace`); `ElemsScan.lean`:
  `JsonScan.scanF` meets `scanNonSpace`. `unmarshalVia` needed no change (its codec route calls
  `unmarshalElems`, whose `.2` is the route).
- `Member`'s generated `JSONModelScan` (translated: `*.JSONModelScan` added to `membership.toml`) and
  `JSONModelUnmarshal` (over `jdec_Member`/`jdecMember_Member`, the `ConfigChangeContext` proofs' copy),
  on `memDecode`'s subset (`JsonDecMember.lean`: plain strings, compact, distinct exact keys);
- etcd's `**Member` instance `EtcdGrove.encoding.json.UnmarshalMemberPtrPtr.spec` (the contract
  `membership.memberJ`, `member_elemOk`), linked in the server's `Link.lean`.

Left:
- the **slice route** (`*[]*T`, `unmarshalSlice` and its loop, `jsonKind`), to be `Unmarshal.spec.3`; its
  statement was sent to #85 (2026-12-04). Needs Perennial `reflect-set-unnamed` (`fce958def`,
  `Value.wp_Set_reflElem_slice`) and the pure `scanL` array-split lemma.
- the **total** `Member.JSONModelUnmarshal` spec (an error or some member, any input), replacing the subset
  spec in place with `memDecPost` its success arm (coordinator-E, #85 7412079532), over the `jsoncodec`
  helper specs #85's helper writes. B3 needs it: `memberJson` escapes `<`, `>`, `&`, `"`, `\`, controls and
  U+2028/9, and writes non-ASCII raw, all outside `memDecode`'s plain strings.

## Status (json-slice, 2026-12-04, branch `json-slice/2026-12-04`)

Pin `fce958def` (Perennial `lean` with `reflect-set-unnamed`: `Value.Set` at an unnamed slice type).

Done (pure, defs modules, no `sorry`/axiom):
- `Proof/encoding/json/ScanSplit.lean` (the parked draft, fixed): inside a valid array, an element's
  own scan is Done at its end and the array's run goes on after it (`goL_elem`, `goL_after`);
- `Proof/encoding/json/ScanTake.lean`: the scanner with `eof` reads no further than its end
  (`scanL_take`, over every helper: `strL`, the number helpers, `litL`, `scalarL`, `goL`);
- `Proof/encoding/json/ArrElems.lean`: `arrLoop`/`arrElems` (the model's loop: the element bytes
  `data[k:end]`), `arr_split`: a valid input whose first value byte is `[` has its first element in
  bounds, `arrElems bs = some es`, and each element scans whole (one valid JSON value by itself).

**Blocked: `unmarshalSlice` and `Unmarshal.spec.3`.** Into a nil `*[]*T` the model calls `Grow(1)`,
`SetLen(Cap())` and decodes into `sv.Index(n)`; the spec's "each element a fresh `T`" needs the grown
capacity nil, which Go and Perennial's semantics give but no Perennial spec states
(`notes/perennial-changes.md`, "A slice's new capacity is zero"). A separate session writes that
Perennial change (branch `slice-cap-zero`); the route's proof starts after the pin moves to it.

The total `Member.JSONModelUnmarshal` spec: the `jsoncodec` helper statements it needs were proposed on
#85 (7413735027) for the #85 lead's helper; not stated in Lean yet.

## Status (js2, 2026-12-04, branch `json-slice/2026-12-04`)

Pin `e52e4905b` (Perennial `slice-cap-zero`: `ownSliceCapZero`, `ownSliceCapZeroFrom`; `Value.Grow`'s
post, `MakeSlice`/`make3` zero). Full VM build green; `tcb-report --check` and every collection pass.

Done (linked in `Proof/encoding/json/Results.lean`, Lean's three axioms only):
- `jsonKind` (spec: total, some string);
- `unmarshalPtr.spec.2`: `null` needs no deposit (`*q` set nil, no error). `unmarshalPtr.spec` is now a
  conjunction (`.1` the old triple); its only caller, `unmarshalElems`, uses `.1`.
Done, pure (defs, no `sorry`): `Proof/encoding/json/SliceLoop.lean`: `goL_st` (the scanner's status is
0, 1 or 2), `scanF_done`, `arrLoop_step` (one step of the model's loop), `elem_valid`, `slots_set`,
`slots_get`.
Written, not linked: `Proof/encoding/json/SliceElems.lean` (the vocabulary: `elemDec(s)`, `elemRet`,
`sliceRet`, `sliceUnmarshalRet`, the posted `Unmarshal.spec.3`'s, with `los : List (Loc × Bool)` the
slots and outcomes, `[∗list] e;lo ∈ es;los`), `Spec/.../unmarshalSlice.lean` (into a nil slice, valid
input), and `Proof/.../unmarshalSlice.lean`: `unmarshalPtr_elem` (one element, both cases) proved; in
`unmarshalSlice.wp_proof` the `null`, non-array and `[]` cases, the loop invariant and its
establishment, and the loop body up to the element's scan are proved; the rest of the body is one
`sorry` (so the module is not linked).
The `.3` conjuncts (`unmarshalElems.spec`'s slice case with its proof, `Unmarshal.spec`'s with its
proof, `Results` linking `unmarshalSlice.wp`) are in commit `2f7082a4c1` on this branch, reverted by the
next commit so that the head links no `sorry`: restore them from it (`git show 2f7082a4c1 -- <file>`)
once the loop is done.

**The loop body, left** (after `simp only [JsonScan.scanF, hscan]`; resources `k_ptr ↦ W64 k`,
`end_ptr ↦ W64 k + W64 m`, `Hd1 : elemDec … (take m (drop k bs))`, the invariant's `Hq Hsl Hz Hret`):
1. `wp_bind (If _ _ _)` on `if n == capacity`, `iapply (wp_wand (Φ := fun v => ⌜v = executeVal⌝ ∗ ∃ s2,
   capacity_ptr ↦ s2.cap ∗ q ↦ s2 ∗ s2 ↦* (los.map fst ++ replicate (sint.nat s2.cap - |los|) null) ∗
   ownSliceCapZero Loc s2 1 ∗ ⌜s2.len = s2.cap ∧ |los| < sint.nat s2.cap ∧ 0 ≤ sint.Z s2.cap⌝))` (the
   pattern of `bbolt/Tx__Commit_err.lean:292`). Equal branch: `ownSliceCapZero_ownSliceCap`, `wp_Grow`
   (bound: `|los| + 1 ≤ k + 1 ≤ bs.length < 2^63`), `wp_Cap`, `wp_SetLen`; then
   `ownSliceCapZeroFrom_extend s' s.cap` (its `ys` empty, as `s'.len = s.cap`), `ownSlice_extend_zero
   s'.cap`, `slice_slice_zero`, `slice_prefix_len`; `s2 := s'[0:s'.cap]`. Other branch: `s2 := s`.
2. `Index(n)`: `reflect.Value.wp_Index (V := Loc) (E := *T) (uE := *T) 22 _ q 1 s2 (W64 |los|)`;
   `data[k:end]` by `ownSlice_slice (W64 k) (W64 k + W64 m)`, the middle `subslice` is the element
   (`sub_elem`); the slot by `ownSlice_elem_acc |los| null s2` (`slots_get`); `unmarshalPtr_elem` (its
   `hscan` from `hesv` at `e ∈ dn ++ e :: rest'`, `hpv := ⟨22, kindOf_pointer, rfl⟩`); the slot back
   (`slots_set`), `Hret` by `BigSepL2.bigSepL2_snoc.2`.
3. `n++`; the `err != nil && first == nil` join (`wp_wand`, `∃ fe', first_ptr ↦ fe' ∗ ⌜fe' = nil ↔
   fe = nil ∧ err = nil⌝`).
4. `k = end + skipSpace(data[end:])` (`ownSlice_split_all`), `= W64 (skipFrom bs (k + m))`; load
   `data[k]`: `hstep`'s `]` case breaks (`wp_for_post`), then `if n == 0` is false, `SetLen(n)`,
   and `sliceRet`'s array arm from `ownSliceCapZero_ownSliceCap`, `ownSlice_split_all n`,
   `ownSlice_slice_absorb_capacity`; its `,` case: `k++`, `wp_for_post`, the invariant at `k2 + 1`,
   `rest'`, `dn ++ [e]`, `los ++ [lo]`, `f'`.

**The total `Member.JSONModelUnmarshal` spec and B3: not started.** No reply on #85 to 7413735027 (the
`jsoncodec` helper statements) as of this session; the plan stands as there and in `notes/recover-proof.md`.

## Status (js3, 2026-12-04, branch `json-slice/2026-12-04`)

Pin `e52e4905b` (unchanged). **The slice route is proved and linked**: `unmarshalSlice.wp_proof` has
no `sorry` (the js2 plan above, "The loop body, left", is done as written, with these differences:
the `n == capacity` join's postcondition also carries `sv_ptr ↦ …`, which the branch's method calls
load; `elemOk` is rebuilt for `unmarshalPtr_elem` after unfolding `scanOk` and `JsonScan.scanF` the way
the loop body's `simp only [JsonScan.scanF, hscan]` left `Hsc`; the first-error join also carries
`err_ptr ↦ err`; the next `k < bs.length` comes from `arrLoop_step` at the next element). The `.3`
conjuncts of commit `2f7082a4c1` are restored: `unmarshalElems.spec`'s slice case and
`Unmarshal.spec.3` (`Unmarshal.spec` is now `.1 ∧ .2.1 ∧ .2.2`; `UnmarshalMemberPtrPtr` uses `.2.1`),
their proofs, and `Results` linking `unmarshalSlice.wp`. No axiom, no linked `sorry`.

Left: into a non-nil slice (the model decodes into the old elements in place) is not stated; the total
`Member.JSONModelUnmarshal` spec and B3 (another session's).

## Status (json-member, 2026-12-04, branch `json-member/2026-12-04`)

**Done (step 1 of the total `Member` decoder; proved, linked in `Net/Proof/models_lab/jsoncodec/Linked.lean`,
no axiom, `sorry` or trusted text added):** the `jsoncodec` helper statements of #85 7413735027, generalized in
place to any bytes (ledger 2026-12-04, "`jsoncodec`'s decoding helpers over any bytes"): `Valid` (both
outcomes, `validL`), `Member`, `String`, `Bool`, `Uint` (`uintRes`), `Digits` (`digitsT`; premise `9 ≤ max` or
digits in range), and `FoldEq` (new, over Perennial's `strings.EqualFold.spec`, precondition `isPkgInit strings`).
The old subset forms are corollaries (`DecPlain.lean`: `Valid.spec_ok`, `{Member,String,Bool,Uint,Digits}.spec_plain`)
that membership's `ConfigChangeContext`/`Member` subset proofs, `QuotedUint` and vr's frame decoders apply.
Departures from the proposal: `Member` also takes `unqEnd bs (j+1) < len` (the key's string closes, so the
`SkipSpace` after it is in range); `Digits`/`Uint` take `9 ≤ max` (`Digits`' overflow test `x > (max-d)/10`
wraps below 9: the model's documented `max >= 9`); `Valid`'s first conjunct is on `scanF` (the word compared).

**Not done: the total `Member.JSONModelUnmarshal` spec.** `Member__JSONModelUnmarshal.spec` is still the
`memDecode` subset spec. Findings that shape it:

1. **The model is not total on valid JSON** (so no spec can be "an error or a member for any bytes"):
   jsongen's `jdec_S_string` is `jsoncodec.Stuck()` on a non-empty array decoded into a non-nil slice
   ("decoding a non-empty array into a non-nil slice"). A repeated URL key reaches it, exact or case-folded:
   `{"peerURLs":[],"peerURLs":["a"]}`, `{"peerURLs":["a"],"PeerURLs":["b"]}` (real Go decodes these: it reuses
   the slice). So the total spec needs a premise (the decoding does not reach that point), or a model change
   (jsongen: decode into a non-nil slice as Go does), which is trusted text and needs a ruling. Go's encoder never
   repeats a key, so B3 (`memberJson`'s bytes) meets such a premise; #85's `isMemberBootstrapped` (a remote
   peer's body) would carry it as an assumption about the peer.
2. `FoldEq` needs `isPkgInit strings`: the `Member` spec (and `UnmarshalMemberPtrPtr.spec`, the slice route's
   `elemOk`) gain an `isPkgInit` precondition (membership's, which implies `jsoncodec`'s and `strings`').

**Plan (next session).**
- *Pure decoder* (`Proof/.../membership/JsonDecMemberT.lean`, defs): a transcription of `jdec_Member` over the
  helpers' pure forms, positions as `Nat`, fuel `bs.length + 1` (each step advances): `memRunT m0 bs : MemOut`,
  `MemOut := done (st : MemSt) (err : Bool) | stuck`, `MemSt := ⟨m : MemberM, peerNil clientNil : Bool⟩`;
  `invalid` (`¬ validL bs`) is `done ⟨m0, true, true⟩ true`. Steps: `At` (`skipEnd`, byte), `null` keeps, a
  non-object sets `err`, `Empty`, then per member `Member` (key `unqFrom`), the exact names, then `FoldEq` in the
  same order (`strings.equalFold`, classical `if`), the field decoders by `String`/`Bool`/`uintRes`/the array
  loop (`jdec_S_string`: `null` → nil, `[]` → empty non-nil, non-empty into a non-nil slice → `stuck`, elements
  `String`'s: `null` keeps `""`, other kinds `TypeErr`), unknown keys skipped by `ValueEnd`, `Next`. Out of range
  positions or a scan not Done where a helper needs it are `stuck` too (valid input never gets there; a lemma
  `validL bs → no out-of-range` can come later and shrink the premise to finding 1's case).
  `memDecodeT m0 bs : Option MemberM := match memRunT … with | done st false => some st.m | _ => none`.
  `memDecodeT_of_memDecode`: on `memDecode`'s subset they agree (keeps `UnmarshalMemberPtrPtr`'s current users).
- *Specs/proofs* (each `@` callees: the helper specs above): `jdec_S_string` (array loop invariant: decoded
  prefix, first error), `jdecMember_Member` (key dispatch, 5 exact + 5 `FoldEq` + skip), `jdec_Member` (member
  loop with fuel), then the total `Member.JSONModelUnmarshal.spec`, in place: premise `memRunT (memberM0 v) bs ≠
  stuck` (with the URL lists of `v` nil as now), post `data ↦* bs ∗ ∃ st e, ⌜memRunT … = done st e⌝ ∗
  memDecPost' p st ∗ ⌜(err = nil) ↔ e = false⌝`, where `memDecPost'` adds the URL lists' nil-ness
  (`st.peerNil → PeerURLs = nil`, B3 option (b)). Callers: `UnmarshalMemberPtrPtr` (premise `memDecode … = some mm`
  implies the new premise and `e = false` via `memDecodeT_of_memDecode`), `member_elemOk`.

## Status (json-member2, 2026-12-04, branch `json-member2/2026-12-04`)

The total `membership.Member.JSONModelUnmarshal` spec is proved (ledger 2026-12-04, "the total
`Member.JSONModelUnmarshal` spec, the stuck case a premise"). The owner ruled that the model's one stuck
case, `jdec_S_string` on a non-empty array into a non-nil slice (a repeated `peerURLs`/`clientURLs` key,
exact or case-folded), is a premise (`memNoStuck`), not a model change.

- `JsonDecMemberT.lean`: the pure decoder. It is fuel-based and transcribes `jdec_Member`,
  `jdecMember_Member` and `jdec_S_string` over the helpers' pure forms (`jAt`, `jEnd`, `jEmpty`, `jNext`,
  `jMem`, `jStr`, `jBool`, `jUint`).
  - `memRunT m0 bs : Option MemSt` (a `MemSt` holds the member, the two URL nil flags and the error flag).
  - `memDecodeT` adds `memValid` and no error.
  - `memOwnT`/`memDecPostT` record the URL slices' nil-ness.
  - `JsonDecMemberTSpecs.lean` restates the helpers' specs at the pure forms.
- `jsonSetErr.spec` is new.
- `jdec_S_string.spec` is `.1 ∧ .2`:
  - `.1` is the old subset triple, which `ConfigChangeContext`'s decoder still uses.
  - `.2` is total.
- `jdecMember_Member`/`jdec_Member` are total, over `memMember`/`decMember`.
- The method's post:
  - invalid bytes give an error and `*p` untouched;
  - otherwise `*p` is in `memRunT`'s state, with `err = nil` iff that state's flag is unset.
- `UnmarshalMemberPtrPtr`:
  - premises `memDecodeT (memberM0 v) bs = some st` and `isNullB bs = false`;
  - pre `+ isPkgInit membership`;
  - post `memDecPostT l st`;
  - `memberJ`/`member_elemOk` follow it, and `jsonValid_of_memValid` bridges the two validity notions.

Left: `ConfigChangeContext`'s decoder is still on the subset form (`jdec_S_string.1`). B3
(`notes/recover-proof.md`, "B3 after the total spec") is next.

## The marshal half: a slice of `*T` (M1, 2026-12-04, branch `json-marshal-elems/2026-12-04`)

#85 M1 (coordinator-E 7426660907): `Marshal`/`Encode` of a `[]*T` whose `*T` has jsongen's
`JSONModelMarshalPtr`, for etcd's `json.NewEncoder(w).Encode(cluster.Members())`.

- Go (`model.go`): `marshalElems(v) (ok, b, err)`, tried by `marshalAny` after the per-type methods and
  before the codec. No route (`false`) for a nil `v`, a `v` with `MarshalJSON`/`MarshalText`, a type whose
  kind is not slice, an element kind not pointer, or an element pointer without `JSONModelMarshalPtr`
  (decided by `reflect.Zero(et).Interface()` asserted to `modelMarshalerPtr`). On the route: `null` for a
  nil slice, else `[`, the elements joined by `,`, `]`; a nil element `null` without a call; an element's
  error returned with `ok`. Test: `models/internal/jsonpkgtest/dispatch_marshal_elems_test.go` (golden from
  the real build), `jsonstreamtest/run.sh`. Review: `notes/axiom-review/json-marshal-elems.md`.
- Lean:
  - `Registry.lean`: `MarshalElemsNone` (the no-route shapes: kind not slice; a slice of a non-pointer kind; a
    slice of a `*E` without the method), `marshalElemsNone`, `marshalElemsAt` (the route's contract at `J`, as
    `marshalAt` of a method); `marshalVia`'s last case is their disjunction (codec, or slice route).
  - `MarshalElemsDefs.lean`: `nullBytes`, `arrBytes`, `sliceBytes s bss`, an element's contract `elemEnc`
    (its method, persistent, with a resource `R` lent and given back) and `elemPre` (`null`, or `elemEnc ∗ R`);
    the loop's byte lemma `arrPrefix_succ`.
  - `Spec/.../Codec/marshalElems.lean`, `Proof/.../Codec/marshalElems.lean`: `.1` no route for
    `marshalElemsNone v` (returns `false` having done nothing), `.2` an unnamed `[]*T` (elements' pointers
    borrowed at `dq`, each `elemPre`): `sliceBytes`. Over Perennial's reflect model (`TypeOf`, `Kind`, `Elem`,
    `Zero`, `Interface`, `ValueOf`, `IsNil`, `Len`, `Index`).
  - `SliceMarshal.lean`: `marshalElemsAt_slice`, the caller's bridge from `J.enc` at the slice to
    `marshalElemsAt`.
  - `marshalAny.wp_proof` takes `wp_marshalElems`; `marshalAny.wp`, `Marshal.wp` take `[HasExt reflectExt]`
    (`Results.lean`; the server's Link regenerated).
- After the review (`notes/axiom-review/json-marshal-elems.md`): `textAppender` guarded (CX2); an element
  nesting `maxNesting` (10000) deep is stuck (CX1: `nesting`, a copy of `jsoncodec.Nesting`, proved over
  `nestRun`; `elemPre` asks `elemShallow`); `MarshalJSONTo` excluded by statement (CX3); CX4
  (`SetEscapeHTML(false)` ignored by every marshal route) open, on #85.
- Not covered: a named slice type or named element pointer type (the reflect model's `Interface` covers an
  unnamed pointer only), `[]T` of values, arrays. Their values still take the codec route only if a caller
  proves `marshalElemsNone`, which states the shapes it covers.

## `SetEscapeHTML(false)` not modelled (CX4, 2026-12-05, branch `json-escapehtml/2026-12-05`)

`Encoder.Encode` is stuck when the encoder's HTML escaping is off (`v2_stream.go`): every route escapes `<`, `>`,
`&`, where Go with `SetEscapeHTML(false)` does not. `encOkModel` (`EncoderModel.lean`) asks `escapeHTML' = true`,
which `NewEncoder` gives. Test: `models/internal/jsonpkgtest`'s `TestEncodeEscapeHTMLOff`. Review:
`notes/axiom-review/json-marshal-elems.md`, CX4.
