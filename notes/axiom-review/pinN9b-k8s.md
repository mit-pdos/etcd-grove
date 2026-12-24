# #94 N9b: Kubernetes' names-only functions over `opaque` bodies, and `storage/feature`'s checker (2026-12-15, zeldovich-proving-2, helper N9b)

Same design as N1/N3 (coordinator-E 7742304004, 7742502006; option (a) 7742572960). Each names-only entry
of a Kubernetes package whose trust-boundary axiom named the table entry is goose `trusted`
(`Code/k8s_io/<pkg>.toml`). The package's `Assumptions` pin the entry to an `opaque X.impl`
(`TrustedCode/k8s_io/<pkg>.lean`; `FuncUnfold`, or `MethodUnfold (ptr T)` in `T`'s `TypeAssumptions` for
the `DeepCopyObject` methods). Each axiom is restated as `X.implOk : X.implSpec X.impl`
(`Proof/k8s_io/<pkg>/ImplOk.lean`), where `X.implSpec impl` is the old `X.spec` with `impl` in place of
the entry, with the same instance arguments as the old axiom. `X.wp_proof : X.spec` is now a theorem
from it, and takes the package's `Assumptions`: the new instance binder of the seven theorems whose
section had none (`LabelSelectorAsSelector`, `EnforcePtr`, `HandleCrashWithLogger`,
`IsDNS1123Subdomain`, `IsDomainPrefixedKey`, `Jitter`, `GetAuditIDTruncated`). Their callers, the `Link`s,
get the binder from their own package's `Assumptions` (`import_<p>_Assumption` instances). None of these
14 specs changed. Witnesses: `Proof/k8s_io/<pkg>/ImplOkWitness.lean`.

Translating instead (brief step 1): none of the 14 is a small proof over its body.
- `Resource` reads the package variable `SchemeGroupVersion`, but its spec has no `isPkgInit`.
- `Jitter` needs `jitterRand`, a `math/rand` float.
- `GetAuditIDTruncated` needs the audit context.
- `HandleCrashWithLogger` needs `recover`.
- The two validators need `regexp`.
- The deep copies are blocked by gaps C5/R4, the files' headers.
- `GetItemsPtr`/`SetList` need reflection (`FieldByName`, `MakeSlice`).
- `EnforcePtr` is the closest (below).

| axiom (new) | was | Go (apimachinery `0b7d352f711c`, api `067c983ccbc3`, apiserver `9c4ec15b8038`) | witness |
|---|---|---|---|
| `appsv1.Resource.implOk` | `.wp_proof` | `apps/v1/register.go:32` | `implOk_witness`: returns the zero `GroupResource` (post: it returns one) |
| `corev1.Resource.implOk` | `.wp_proof` | `core/v1/register.go:32` | same |
| `wait.Jitter.implOk` | `.wp_proof` | `util/wait/wait.go:92` | returns `0` |
| `audit.GetAuditIDTruncated.implOk` | `.wp_proof` | `audit/context.go:407` | returns `""`, as the real one does for a context with no audit ID |
| `utilruntime.HandleCrashWithLogger.implOk` | `.wp_proof` | `util/runtime/runtime.go:90` | returns, as the real one does with no panic in flight (`recover()` nil) |
| `validation.IsDNS1123Subdomain.implOk` | `.wp_proof` | `util/validation/validation.go:201` | returns `nil` (`ownSlice_nil`) |
| `validation.IsDomainPrefixedKey.implOk` | `.wp_proof` | `util/validation/validation.go:125` | returns `nil`, an empty `[∗list]` |
| `appsv1.DaemonSet.DeepCopyObject.implOk` | `.wp_proof` | `apps/v1/zz_generated.deepcopy.go:112` | none: the post gives a fresh `l' ↦ v'` with `kd.apps.DaemonSet.own v' 1 d`, the same deep value. A model is a deep copy of the whole object, which is the real function, whose proof is blocked (gaps C5/R4 in the proof file's header). The witness needs the deep-copy proofs of every struct it reaches |
| `corev1.Node.DeepCopyObject.implOk` | `.wp_proof` | `core/v1/zz_generated.deepcopy.go:2789` | none, same reason (R4: `NodeStatus.DeepCopyInto`) |
| `corev1.Pod.DeepCopyObject.implOk` | `.wp_proof` | `core/v1/zz_generated.deepcopy.go:3965` | none, same reason (C5/R4: `ProbeHandler`, `LifecycleHandler`) |
| `apimeta.GetItemsPtr.implOk` | `.wp_proof` | `api/meta/help.go:80` | `implOk_witness`: the model asserts the argument to `*ObjList` (`TypeAssert`), takes `Items`'s address (`StructFieldRef`), converts it to `interface{}` and returns it with `nil`: the post exactly, which is what the real one returns for a `*ObjList` |
| `meta.SetList.implOk_objList` | `.wp_proof_objList` | `api/meta/help.go:294` | none: the post sets `Items` to a fresh non-nil slice of the objects' structs (`deepRep`). A model would copy each `*Obj`'s struct into a new slice. That is possible, but it needs the `deepRep` of `Obj`: a follow-up |
| `labels.LabelSelectorAsSelector.implOk` | `.wp_proof` | `apis/meta/v1/helpers.go:36` | none, and a `dyn` G1 case (the dyn agent's): `selOk sel S` claims the `Empty`/`Matches` methods of the returned `labels.Selector`, whose type it does not fix. The fix pins the type (`internalSelector`, or `nothingSelector` for nil) in the post, in the Spec and in this `implSpec` |
| `conversion.EnforcePtr.implOk` | `.wp_proof` | `conversion/helper.go:27` | `implOk_witness` (2026-12-15, after a spec change): the model `reflect.ValueOf(obj).Elem()`, nil error; see "EnforcePtr" below |

## `storage/feature`'s checker (item 2; a spec change, ledger entry)

`DefaultFeatureSupportChecker_init`'s post was the package fact `checkerInit`: a WP of the interface
method `FeatureSupportChecker.CheckClient` dispatched on whatever the variable held. No body fixed it
(`initpin-opaque-impl.md`). It needs the returned type pinned (the dyn worked example's pattern (b)):
- The init axiom's post is now `∃ p, DefaultFeatureSupportChecker ↦ (*defaultFeatureSupportChecker)(p)`,
  with the witness `DefaultFeatureSupportChecker_init_witness` (generated: it allocates the variable and
  stores a nil `*defaultFeatureSupportChecker`, as `DefaultMutableFeatureGate_init_witness` does).
- `(*defaultFeatureSupportChecker).CheckClient` is trusted: `opaque … CheckClient.impl`.
- The new axiom `storagefeature.defaultFeatureSupportChecker.CheckClient.implOk`
  (`Proof/k8s_io/apiserver/pkg/storage/feature/ImplOk.lean`) says the body returns on the pointer the
  variable holds (`↦□`, the receiver), for a client `checkClientOk` accepts and any feature string.
  Witness `…implOk_witness`: the model returns. The real body (`feature_support_checker.go:113`) starts
  the per-endpoint goroutines or logs an unknown feature, then returns.
- `checkerInit` is the theorem `storagefeature.checkerInit_of_pin`. `wp_initialize'_lb` (generated)
  persists the variable and derives it, so `isPkgInit storage.feature` and `etcd3.New` are unchanged.

**Finding: `checkerInit` was false in every instance** (fixed here). It quantified `CheckClient`'s
feature argument over any `val`, a panic value `PanicV p` included. An application to `Val (PanicV p)`
unwinds to `PanicV p` (`wp_unwind`), yet the fact claimed the call returns `#()` (`▷ Φ #()` gives
`WP … {{ Φ }}`). So `CheckClient(ctx, c, f())` with a panicking `f` got a "no panic" triple through
`wp_bind`. The argument is now `f : GoString` (`Val #f`). The real argument is a `storage.Feature`, a
string, so the fact claims less. This is a slip in this repository's spec, not a Go bug, so it has no
`issues/` entry. Other WP-form facts and posts that quantify call arguments over raw `val`s, with no
`#x` and no `isPanic` premise, may share it: worth a sweep (not done here).

## `EnforcePtr`

The function translates (`reflect.ValueOf`, `Kind`, `IsNil`, `Elem`; Perennial's `Proof/reflect` proves
their specs), but N9b's statement had no model:
- `Value.Elem`'s spec requires `[go.NotLayoutModelled T]` and `go.kindOf (underlying T) = some k`, and its
  linked result `[HasExt reflectExt]`.
- The axiom's post `reflElem v T p` itself requires the kind to exist, and claimed it for every `T`.

No closed model can produce `reflElem` for a `T` without a kind. Fixed 2026-12-15 (helper pinEnforce,
coordinator-E #94 7754372658; ledger "`conversion.EnforcePtr`'s post for every `GoType`"):
- `EnforcePtr.spec`/`implSpec` take `go.layoutModelled T = false` and `∃ k, go.kindOf (underlying T) = some k`;
  the axiom and `wp_proof` take `[HasExt reflectExt]` (the axiom also `include sem in`).
- `runtime.SetZeroValue.spec` takes the same two premises, which its proof passes on.
- The callers discharge them from facts they had: etcd3's `DeleteG`/`GuaranteedUpdateG` from the store's
  `ObjSpec` (`objTy_kind`, `objTy_notLayoutModelled`), `GetList` at `[]objTy` (`rfl`; kind 23 by `simp
  [go.kindOf]`), the k8s etcd3 driver's `driver_zeroOk` (`SetZeroValue` at `objTyD`) from
  `objTyD_kind`/`objTyD_notLayoutModelled`. The Links' `conversion.wp_EnforcePtr`/`runtime.wp_SetZeroValue`
  gain `[HasExt reflectExt]`; every result applying them already had it. No top-level statement changes.
- Witness `conversion.EnforcePtr.implOk_witness` (`ImplOkWitness.lean`, imported by `EnforcePtr.lean`): the
  model is the body's success path without the checks, `reflect.ValueOf(obj).Elem()` and a nil error, proved
  with `reflect.wp_ValueOf_reflPtr` and `reflect.Value.wp_Elem_reflPtr` (Perennial `Proof/reflect/Results.lean`).

The body could now be proved instead of pinned (brief step 1: `ValueOf`, `Kind`, `IsNil`, `Elem` all have
results), which would drop the axiom; not done here (the package is names-only, and translating
`EnforcePtr` brings `fmt.Errorf` into its error paths).

## Not in N9b

`features.init_0_ok` and `DefaultMutableFeatureGate_init` (the `featureGate` translation) moved to the
dyn agent (`p2-pindyn/2026-12-15`).

## 2026-12-23 (#102 item 12)

- `wait.Jitter.implOk` is gone: goose translates `Jitter`, and `wait.Jitter.wp_proof` proves it over its body, from
  `rand.Float64`'s spec and wait's package fact (`waitInit`: `jitterRand` holds `rand.Float64`).
- `audit.GetAuditIDTruncated.implOk` stays an axiom. Its premise lets the context hold any value at the audit key. Go's
  typing makes it true, but the premise does not carry that, so it is not provable as stated. Narrowing
  `k8sctx.k8sCtxOk` to contexts with no `*AuditContext` would prove it, and was refused: real API server requests carry
  one, so the exported k8s specs would lose the case that matters. A spec that gives the `AuditContext`'s contents (its
  lock and event) could be added beside it later.
- The three `DeepCopyObject` axioms have no witness; the reason is in each one's docstring.
