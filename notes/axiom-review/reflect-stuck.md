# Axioms whose translated bodies are stuck: `reflect.Zero`, `reflect.Value.Set`, `json.Marshal`

**2026-12-28: `New`, `Zero`, `Value.Set`, `MakeSlice`, `Append` and `Copy` are theorems** over the translated bodies
(Perennial `8054856292e`, perennial#792), so what follows is history for them. The opaque `reflZero` and `reflSliceV` are gone.

2026-12-23, lean `62b9d9ca9a9` without the fixes, Perennial `bb63cbb4a`. Branch `p2-reflfix-v2/2026-12-23`. (First done at
lean `ce258b134ad`, Perennial `9ee4e13407b`, with `Value`'s methods on the pointer receiver; the same results, rechecked
here with `Set` on the value receiver, perennial#759.)
`json.Marshal` of a continue token had the same defect; its axiom is retired on lean (2026-12-23, `a1340174ba3`):
[json-marshal-token](json-marshal-token.md).

Perennial translates `reflect` with bodies. An axiom of this repository about a translated body claims that the
body runs, so it is false where the body is stuck. **`reflect.Zero.wp_proof` and `reflect.Value.Set.wp_proof`
claimed every type; their bodies are stuck on some.** Both now take premises that exclude those types.

What was shown, exactly: for a program each, (a) from the axioms, `WP prog {{ True }}` (it is safe), and
(b) without them, `WP prog @ MaybeStuck {{ False }}` (it never returns), the proof running the body to an
operation that has no step in any state. (b) also allows an infinite loop, so `False` itself is **not** derived:
that needs a concrete execution to the stuck state (the bodies are straight-line code there, by reading) from a
concrete state in which `isPkgInit reflect` holds, and adequacy. (b) assumes `[HasExt reflectExt]`.

The Lean files (outside the repository, `/shared/tmp/ps2/perennialpin/checks/bb63/`; everything essential is quoted here):
`ReflectSetZeroFalse.lean` (the two programs), `ReflectZeroOk.lean` (`zero_ok`), `ReflectSetOk.lean` (`set_ok`,
`objSpec_not_identByName`) and `ReflectStuckMore.lean` (`tokIdent_kind`, `tokIdent_slice`, `directlyAssignable_stuck`,
`kind_no_step'`), each with its compiler output beside it (`.out`).

| | program | axioms used by (a) | stuck at |
|---|---|---|---|
| `Zero` | `reflect.Zero(rt)`, `T = reflect.Value` | `reflect.Zero.wp_proof` | `TypeKind(T)`: `T` is `go.layoutModelled` |
| `Set` | `z := reflect.Zero(rt); v.Set(z)`, `T = []struct{}` | `reflect.Zero.wp_proof`, `reflect.Value.Set.wp_proof` | `assignTo` → `directlyAssignable` → `gomodel.Stuck()` |

`Set`'s premises `reflZero`/`reflSliceV` are opaque: only another axiom produces them, so what is
shown of `Set` needs `Zero`'s axiom too (at `[]struct{}` `Zero` itself runs).

## Confirmed in Lean

Compiled (`lake env lean`), the two programs at lean `62b9d9ca9a9`, the rest with this branch's premises, no `sorry`, no axiom of this repository but those the table
names for (a) (`#print axioms`; otherwise only `propext`, `Classical.choice`, `Quot.sound`). The section variables
are those of `Proof/reflect/Zero.lean`; the proofs that run a body take `[HasExt reflectExt]`.

**The stuck points have no step** (whatever the type functions and the state):

```lean
theorem kind_no_step (tf : GoTypeFns) (T : go.GoType) (hT : go.layoutModelled T = true) (l : Loc) (i : w64)
    (e : Expr) : ¬ ReflectOpStep tf "TypeQuery.kind" (PairV #(interface.mkOk (go.PointerType T) #l) #i) e := by
  intro h
  simp only [ReflectOpStep, go.TypeQ.ofOp] at h
  obtain ⟨t, l', i', w, hv, hq, -⟩ := h
  have h1 := go.intoVal_inj (val.PairV.inj hv).1
  simp only [interface.mkOk, GoInterface.ok.injEq, GoInterfaceOk.mk.injEq, go.GoType.PointerType.injEq] at h1
  obtain ⟨rfl, -⟩ := h1
  simp [GoTypeFns.typeQuery, hT] at hq

/-- `Panic s`, the body of `gomodel.Stuck()`, has no head step in any state. -/
theorem panic_no_step (s : String) (σ : CfgState) (κ e' σ' efs) : ¬ HeadStep (Panic s) σ κ e' σ' efs := by
  intro h
  cases h with
  | unwind h => obtain ⟨Ki, -, h⟩ := h; cases Ki <;> simp [fillItem] at h
  | base _ h => cases h
```

**`Zero`**: safe by the axiom, and never returning.

```lean
abbrev zeroProg : Expr :=
  App (Val (@! _root_.Perennial.reflect.Zero))
    (Val #(interface.mkOk _root_.Perennial.reflect.rtype.ty
      #(_root_.Perennial.reflect.rtype.mk (go.tok _root_.Perennial.reflect.Value.ty)) : _root_.Perennial.reflect.Type'))

/-- From the axiom: it is safe. -/
theorem zeroProg_safe : isPkgInit (PROP := IProp GF) pkg_id.reflect ⊢
    (WP (zeroProg (go_gctx := go_gctx) (sem := sem)) {{ _v, True }} : IProp GF) := by
  iintro #Hpkg
  wp_apply (EtcdGrove.reflect.Zero.wp_proof (GF := GF) _ _root_.Perennial.reflect.Value.ty) $$ [] as %z -
  · iframe #
    ipureintro; rfl
  itrivial

theorem wp_no_step (e : Expr) (hv : toVal e = none) (hs : EctxLanguage.SubredexesAreValues e)
    (h : ∀ σ κ e' σ' efs, ¬ HeadStep e σ κ e' σ' efs) (Φ : val → IProp GF) :
    ⊢ WP e @ Stuckness.MaybeStuck; ⊤ {{ Φ }} := by
  refine wp_lift_pure_base_stuck hv hs fun σ => ⟨hv, fun _ _ _ _ hb => ?_⟩
  obtain ⟨_, _, _, _, hb⟩ := BoundedBaseStep.real hb
  exact h _ _ _ _ _ hb

theorem zeroProg_never_returns [HasExt reflectExt] : isPkgInit (PROP := IProp GF) pkg_id.reflect ⊢
    (WP (zeroProg (go_gctx := go_gctx) (sem := sem)) @ Stuckness.MaybeStuck; ⊤ {{ _v, False }} : IProp GF) := by
  iintro #Hpkg
  unfold zeroProg
  wp_func_call
  wp_call
  wp_auto
  wp_apply weaken (_root_.Perennial.reflect.wp_typeTok _root_.Perennial.reflect.Value.ty)
  unfold go.tok
  wp_func_call
  wp_call
  wp_apply wp_kind_stuck _ value_layoutModelled
```

(`wp_kind_stuck` is `wp_no_step` at `kind_no_step`, `wp_panic_stuck` at `panic_no_step`; `weaken` is `wp_stuck_weaken`.)

**`Set`** at `[]struct{}`:

```lean
abbrev T0 : go.GoType := go.SliceType (go.StructType [])

/-- `z := reflect.Zero(rt); v.Set(z)` for `v` addressable at `p`, both of `T0`. -/
abbrev setProg (v : _root_.Perennial.reflect.Value) : Expr :=
  Let "z" (App (Val (@! _root_.Perennial.reflect.Zero))
    (Val #(interface.mkOk _root_.Perennial.reflect.rtype.ty
      #(_root_.Perennial.reflect.rtype.mk (go.tok T0)) : _root_.Perennial.reflect.Type')))
    (App (Val #(methods _root_.Perennial.reflect.Value.ty go!"Set" #v)) (Var "z"))

theorem setProg_safe (p : Loc) (v : _root_.Perennial.reflect.Value) (x : GoSlice) (hv : reflectM.reflElem v T0 p) :
    isPkgInit (PROP := IProp GF) pkg_id.reflect ∗ p ↦ x ⊢
    (WP (setProg (go_gctx := go_gctx) (sem := sem) v) {{ _v, True }} : IProp GF) := by
  iintro ⟨#Hpkg, Hx⟩
  wp_apply (EtcdGrove.reflect.Zero.wp_proof (GF := GF) _ T0) $$ [] as %z %Hz
  · iframe #
    ipureintro; rfl
  wp_apply (EtcdGrove.reflect.Value.Set.wp_proof (GF := GF) v z T0 p GoSlice x (zero_val GoSlice)) $$ [$Hx] as -
  · iframe #
    ipureintro; exact ⟨hv, Or.inl ⟨Hz, rfl⟩⟩
  itrivial

theorem setProg_never_returns [HasExt reflectExt] (p : Loc) (x : GoSlice) :
    isPkgInit (PROP := IProp GF) pkg_id.reflect ∗ p ↦ x ⊢
    (WP (setProg (go_gctx := go_gctx) (sem := sem) (_root_.Perennial.reflect.Value.mk (go.tok T0) (interface.mkOk (go.PointerType T0) #p)
        (W64 23 ||| W64 128 ||| W64 256))) @ Stuckness.MaybeStuck; ⊤ {{ _v, False }} : IProp GF) := by
  haveI : go.NotInterface go.uintptr := ⟨by simp [go.uintptr]⟩
  have hU : _root_.Perennial.underlying T0 = T0 := go.is_underlying
  have hd : _root_.Perennial.reflect.directIfaceN 1 T0 = some false := by
    simp [_root_.Perennial.reflect.directIfaceN, hU, go.layoutModelled, go.kindOf, _root_.Perennial.reflect.directKind]
  iintro ⟨#Hpkg, Hx⟩
  wp_bind (App (Val (@! _root_.Perennial.reflect.Zero)) _)
  iapply wp_stuck_weaken (s := Stuckness.NotStuck)
  wp_apply (_root_.Perennial.reflect.wp_Zero (GF := GF) (hG := hG)).1 (V := GoSlice) (T := T0) (u := T0) 23 1 rfl hd as %q Hq
  iterate 14 ((try wp_method_call); (try wp_call); (try wp_auto); (try dsimp only); (try wp_apply weaken (_root_.Perennial.reflect.flag.wp_kind _)); (try simp only [show (W64 23 ||| W64 128 ||| W64 256) &&& W64 96 = W64 0 by decide, show (W64 23 ||| W64 128 ||| W64 256) &&& W64 256 = W64 256 by decide, show (W64 ↑(23:Nat) ||| W64 128) &&& W64 96 = W64 0 by decide, show (W64 ↑(23:Nat) ||| W64 128) ≠ W64 0 by decide, show (W64 23 ||| W64 128 ||| W64 256) ≠ W64 0 by decide, show (W64 23 ||| W64 128 ||| W64 256) &&& W64 31 = W64 23 by decide, show W64 256 ≠ W64 0 by decide, show (W64 ↑(23:Nat) ||| W64 128) &&& W64 512 = W64 0 by decide, show W64 23 ≠ W64 20 by decide, decide_true, decide_false, Bool.not_true, Bool.not_false]); (try wp_auto))
  iterate 2 ((try wp_method_call); (try wp_call); (try wp_auto))
  wp_func_call
  wp_call
  wp_auto
  wp_apply weaken (tokIdent_slice (go.StructType []) (tokIdent_struct []))
  wp_func_call
  wp_call
  wp_apply wp_panic_stuck
```

**The types**: `Set` is stuck wherever `tokIdent(T)` is false, and `tokIdent(T)` is false for every type whose name
does not decide its identity and whose kind is not `Array`, `Slice` or `Pointer` (checked at every function, map,
channel and struct type literal), and for a slice of a type where it is false. `Zero` is also stuck at a type
without a `reflect.Kind`.

```lean
theorem tokIdent_kind [HasExt reflectExt] (T u : go.GoType) [T ↓u u] [go.NotLayoutModelled T] (k : Nat)
    (hk : go.kindOf u = some k) (hid : go.identByName T = false) (hany : T ≠ go.any)
    (h1 : W64 k ≠ W64 17) (h2 : W64 k ≠ W64 23) (h3 : W64 k ≠ W64 22) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (Val (@! _root_.Perennial.reflect.tokIdent)) (Val #(go.tok T)))
    {{ RET #false; True }} := by

theorem directlyAssignable_stuck [HasExt reflectExt] (T : go.GoType)
    (h : {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (Val (@! _root_.Perennial.reflect.tokIdent)) (Val #(go.tok T)))
      {{ RET #false; True }}) :
    isPkgInit (PROP := IProp GF) pkg_id.reflect ⊢
      (WP (daProg (go_gctx := go_gctx) (sem := sem) T) @ Stuckness.MaybeStuck; ⊤ {{ _v, False }} : IProp GF) := by

theorem tokIdent_slice [HasExt reflectExt] (E : go.GoType)
    (h : {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (Val (@! _root_.Perennial.reflect.tokIdent)) (Val #(go.tok E)))
      {{ RET #false; True }}) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (Val (@! _root_.Perennial.reflect.tokIdent)) (Val #(go.tok (go.SliceType E))))
    {{ RET #false; True }} := by

theorem kind_no_step' (T : go.GoType) (hk : go.kindOf (underlying T) = none) (l : Loc) (i : w64) (e : Expr) :
    ¬ ReflectOpStep GoLocalContext.typeFns "TypeQuery.kind" (PairV #(interface.mkOk (go.PointerType T) #l) #i) e := by
```

**With the premises `Zero`'s body returns** (over Perennial's proved spec):

```lean
theorem zero_ok [HasExt reflectExt] (rt : _root_.Perennial.reflect.Type') (T : go.GoType) (V : Type) [ZeroVal V]
    [TypedPointsto (GF := GF) V] [IntoValTyped (GF := GF) V T]
    (hd : ∃ n b, _root_.Perennial.reflect.directIfaceN n T = some b) (h : reflectM.reflType rt T) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (Val (@! _root_.Perennial.reflect.Zero)) (Val #rt))
    {{ (z : _root_.Perennial.reflect.Value), RET #z;
        ∃ k, ⌜go.kindOf (underlying T) = some k⌝ ∗ _root_.Perennial.reflect.valueOfRepr (GF := GF) z T k (zero_val V) }} := by
```

**With the premises `Set`'s body stores the value**, at a non-interface `T` (Perennial's proved spec under our premises):

```lean
theorem set_ok [HasExt reflectExt] (v z : _root_.Perennial.reflect.Value) (T : go.GoType) (p : Loc) (V : Type)
    [ZeroVal V] [TypedPointsto (GF := GF) V] [IntoValTyped (GF := GF) V T] (x y : V) (k : Nat)
    (hm : go.layoutModelled T = false)
    (hid : go.identByName T = true ∨ ∃ E, T = go.GoType.SliceType E ∧ go.identByName E = true)
    (hi : go.isInterfaceType (underlying T) = false) (hn : go.isUntypedNil (underlying T) = false)
    (hv : reflectM.reflElem v T p) (hk : go.kindOf (underlying T) = some k) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect ∗ p ↦ x ∗
        _root_.Perennial.reflect.valueOfRepr (GF := GF) z T k y }}
      (App (Val #(methods _root_.Perennial.reflect.Value.ty go!"Set" #v)) (Val #z))
    {{ RET #(); p ↦ y }}
```

It does not prove our axiom: nothing links the opaque `reflZero` and `reflSliceV` to `valueOfRepr`.

**`==` of interfaces checks comparability** (perennial#764): `directlyAssignable` and `tokIdent` compare type tokens, which
are interfaces holding a pointer, and `CheckComparable` steps on every pointer type (`check_comparable_pointer`), so the
check adds no premise. `setProg_never_returns` runs through that comparison.

## Read in the code, not confirmed in Lean

- `Zero` compares its `Type` with `nil` only; `==` of a non-nil interface and `nil` makes no `CheckComparable`.
- `Set` at a defined interface type (`go.identByName` holds of it): the body stores the interface; Perennial's spec
  leaves interfaces out.
- `Set` at a pointer to, or an array of, a type where `tokIdent` is false (`*struct{…}`, `[n]struct{…}`):
  `tokIdent` recurses into the element as for a slice.
- `Set` at a defined type with type arguments: `go.identByName` is false of it, so `tokIdent_kind` applies when its
  kind is not `Array`, `Slice` or `Pointer`; no instance was checked.
- `Zero` at a struct or array that reaches a layout-modelled or kindless type: `isDirectIface`/`isZeroSize` calls
  `TypeKind` on the field or element type (`directIfaceN` is `none` there). Not every such type is stuck:
  a struct whose last field is not direct is answered without looking at the other fields.
- `Zero` at a type no Lean type represents: `reflectcore.Alloc` has no known rule there. Not shown stuck.
- `Set`'s premise is stricter than necessary: `any`, `**T`, `[][]T` and `[n]T` of a defined `T` should run. It is the
  premise of Perennial's proved `Set`.

## `json.Marshal` of a continue token

The same kind of defect, in the encoding/json model, found by the same method: `encoding.json.Marshal.wp_proof` said
that a call the model is stuck on is safe. **Closed**: the axiom is gone from lean since `a1340174ba3`, a theorem over
the token's generated methods in its place. The evidence, what the closed theorems' programs reach and what stays
trusted are in [json-marshal-token](json-marshal-token.md).

## The other `reflect` axioms (audit)

An independent audit of the same day (the scratch files it names are not in the repository; "checked in Lean" and
"read" are its own marks).

**Since then** (lean `62b9d9ca9a9`): `Value.Len`, `Value.Cap` and `Value.Addr` are theorems over Perennial's bodies, so what
the audit says of them (`HasExt` on `Len` and `Cap`, entry 5) is history. The missing `[HasExt reflectExt]` is added to
the six axioms left about translated bodies: `New`, `MakeSlice`, `Append`, `Copy.implOk`, `Zero`, `Value.Set`.

Reflect axioms audit, entries for reflect-stuck.md (lean 14cb55d9b16, pin 9ee4e13407b; "new pin" = 5aeb94c0a). Nothing committed. "Checked in Lean" = compiled scratch theorem, files in /shared/tmp/ps2/perennialpin/k8s/ax/. Everything else is by reading.

COMMON FINDING: missing premise [HasExt reflectExt] on New, MakeSlice, Append, Copy (also Zero, Set, Len, Cap).
- These axioms take only [reflect.Assumptions]. Their translated bodies run ExternalOp "internal/reflectcore" operations (stubs in Perennial/TrustedCode/internal/reflectcore.lean). With a GooseExts list that has no such extension, that operation has no step, so the body gets stuck where the axiom claims it is safe.
- Checked in Lean (AxExt.lean, axaudit_reflect_op_no_step): with extNamed exts reflectExtName = none, the operation has no BaseStep. That the function body reaches the operation is read, not proved.
- Perennial's own specs (New, MakeSlice, Copy, Set, ...) take [HasExt reflectExt]; our Value.Addr.implOk does too.
- No effect on today's closed results that I found: the ext lists in examples/lib/etcdstart/{NetExts,FsExts,TrivialExt}.lean contain reflectExt, and the k8s results take [HasExt reflectExt]. Suggested fix: add the premise.

1. New (Proof/reflect/New.lean:26). Body: translated (goose/model/overlay/reflect/value.go, New -> alloc[T]).
- Checked by reading: no TypeKind call, so layout-modelled T is fine (FuncResolveAt has no layout guard); nil and foreign Types excluded by reflType; negative/huge array lengths are AngelicExit (diverge, not stuck); the result is non-null.
- Differences: (a) the axiom covers every T : GoType, including ones with no representation/alloc rule, where the model's step is unspecified (not shown stuck); (b) reflNew gives the points-to for all Lean types V at once, Perennial's proved spec for one V fixed before the call. So (b) does not follow from Perennial's spec; I have no counterexample. All read.
- Beyond HasExt: no input found that gets stuck.

2. MakeSlice (Proof/reflect/MakeSlice.lean:27; []Obj, 0<=n<=m<=2^41). Body: translated.
- No allowed input found that is stuck or panics (read). Non-nil at capacity 0 is TRUE of the body: checked in Lean (AxMake.lean, axaudit_MakeSlice_nn: Perennial's spec plus sl != slice.nil, with HasExt). Perennial's spec just omits it; not a hint of a false axiom.

3. Append (Proof/reflect/Append.lean:27; addressable []Obj Value, one addressable Obj Value). Body: translated (mustBe, Len, extendSlice/grow, Index, Set).
- grow's "slice overflow" panic at length 2^63-1 is unreachable: full ownership of an []Obj bounds its length below 2^47; checked in Lean (AxObj.lean, axaudit_append_no_overflow).
- Read: Obj is named, a struct, not layout-modelled, and the element types are equal, so directlyAssignable is true and Stuck is not reached; with spare capacity it stores into owned capacity.
- Perennial has no Append spec. Its Value.Set spec needs a non-addressable source, so proving Append first needs Set generalized to addressable sources (the body handles them).

4. Copy.implOk (Proof/reflect/Copy.lean:54). Body: translated (copy.go).
- Addressable source is fine: checked in Lean (AxCopy.lean, axaudit_copy_addressable_src: Perennial's spec with source flag 23|128|256). Perennial's non-addressable premise is a restriction of its spec, not of the body.
- Lengths, nil and equal element types: no stuck input found (read).

RELATED, not this class (read; a concern, not an exhibited contradiction): reflSliceV and reflZero (Proof/reflect/Values.lean) are opaque PURE Props, but describe the contents of a heap box (w.ptr points to a variable holding the slice). A pure fact holds in every execution, so in principle one obtained in one execution could be reused in another where the same box address holds a different slice. A persistent points-to (exists q, w = Value.mk .. q .. * q |->[] s) avoids that and is what proving MakeSlice/Copy from Perennial's specs needs; Copy.lean's header already notes the need.

5. Value.Addr.implOk (Proof/reflect/Value__Addr.lean:46). Body: OPAQUE at this pin (TrustedCode/reflect.lean), so not in this class; it has a witness and takes HasExt. New pin: TRANSLATED (value.go Addr, panics unless flagAddr), with a proved Perennial spec (Spec/reflect/Value__Addr.lean) needing typ = tok T and flag&256 != 0. reflElem gives both and the result is exactly reflPtr, so the axiom looks provable there (read). It is still an axiom on p2-perennial.

6. DeepEqual.implOk_k8s and 7. DeepEqual.implOk_pgidSet. Body: OPAQUE at both pins; no translated body to get stuck. Checked only that. Neither has a witness, so I make no claim that they are sound.

8. rtype.String.implOk. Body: OPAQUE at both pins; same. It has a witness.

New pin otherwise: New, MakeSlice, Append and Copy models unchanged; Addr, PointerTo/PtrTo and Bool/Int/Uint/String/Bytes/Float become modelled.
Reached by: New/Set/Len/Cap: collections k8s, k8s-all-single-process, k8s-dist, k8s-robust; MakeSlice/Append/Copy/Zero: the last three.

`reflSliceV` and `reflZero` are pure facts about the contents of a heap box: read, no contradiction shown.

## The statements that changed

The six axioms above take `[HasExt reflectExt]`; so do their theorems in the two k8s `Link` files.

`reflect.Value.Set.spec`, before the triple:

```lean
  go.layoutModelled T = false →
  (go.identByName T = true ∨ ∃ E, T = go.GoType.SliceType E ∧ go.identByName E = true) →
```

`reflect.Zero.spec`: `(V : Type) [ZeroVal V] [TypedPointsto V] [IntoValTyped V T]` and

```lean
  (∃ n b, _root_.Perennial.reflect.directIfaceN n T = some b) →
```

`runtime.SetZeroValue.spec` takes the `directIfaceN` and `identByName` premises.

**The store's lists only.** Of the store's methods only the list path sets a `reflect.Value` (`growSlice`,
`processListItem`, `finalizeList`), so `go.identByName S.objTy = true` is a conjunct of `k8s.listContractOk'`, the
contract on the list path's reflect calls. The specs of those three, `appendChunk` and `store.GetList` say less through
it (their text is unchanged): `store.GetList`'s contract asks one more fact of the objects' type. `store.wp_GetList` is in
neither etcd3 `Results` file (the driver uses it). Whether this narrowing is acceptable is **open**: it is with the
coordinator. `k8s.ObjSpec` is unchanged, so the exported `k8s.store.wp_Watch` and `k8s.wp_New` say what
they said (an earlier version made it a field of `ObjSpec`, which narrowed both). `ObjSpec`'s fields do not imply it:

```lean
theorem objSpec_not_identByName : ∃ S : ObjSpec GF DObj, go.identByName S.objTy = false
```

(at `objTy = []struct{}`; that `ObjSpec` is not said to meet `ObjSpec.tyOk`). The k8s driver proves all the new
premises for its `Obj`.
