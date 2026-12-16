# #94 `dyn`, helper prod: produced values' types (2026-12-15)

Branch `p2-pindyn-prod/2026-12-15` (off `lean` `88807eec88b`), for the dyn lead's integration branch
`p2-pindyn/2026-12-15`. Design: `/shared/tmp/ps2/dyn/PROPOSAL.md` (approved, coordinator-E #94 7746664961);
ledger entries in `/shared/tmp/ps2/dyn/prod/ledger.md` (the lead merges them).

## `k8s_io.apiserver.pkg.features.init_0_ok` (class C) and its producer `DefaultMutableFeatureGate_init`

- dyn methods: `.Enabled`, `.Set` (of `featureGateOk g`, `g` any value stored in `DefaultMutableFeatureGate`);
  also `unpinned ... k8s.io/apiserver/pkg/features.init.0`.
- Fix (the worked example of the proposal):
  - producer `util/feature.DefaultMutableFeatureGate_init` (generated, `etc/gen-init.py` SPECIAL
    `k8s_io.apiserver.pkg.util.feature`): post `∃ g, ⌜g.ty = ptr featuregate.featureGate.ty⌝ ∗ global ↦ ok g`.
    Go: `featuregate.NewFeatureGate()` returns a `*featureGate` (component-base `cd2c1afd246a`,
    `featuregate/feature_gate.go:352-355`, `:331-349`). Its witness now stores
    `interface.mkOk (ptr featureGate.ty) #null` and proves the equation by `rfl`.
  - the package fact `featureInit` (`storage/etcd3/Base.lean`) carries the equation.
  - consumer: `features`' `init` trusted (`Code/k8s_io/apiserver/pkg/features.toml`, opaque `init.«0».impl` in
    `TrustedCode/k8s_io/apiserver/pkg/features.lean`, `kube_features.go:347-350`); `init_0_ok` replaced by
    `init_0_implOk [features.Assumptions] : ∀ g, {{ ⌜g.ty = ptr featureGate.ty⌝ ∗ global ↦□ ok g }}
    init.«0».impl {{ featureGateOk g }}` (generated: SPECIAL `k8s_io.apiserver.pkg.features`'s
    `opaque_initfn` with `custom`/`apply`, a separate entry after it).
  - `(*featureGate).Enabled` and `Set` trusted (`Code/k8s_io/component_base/featuregate.toml`, opaque bodies in
    `TrustedCode/k8s_io/component_base/featuregate.lean`, `feature_gate.go:947-952` and `:361-363`): goose
    emits `featureGate.TypeAssumptions.ptr_Enabled_unfold`/`ptr_Set_unfold` though `featureGate` itself is an
    axiomatized type. `features.Assumptions` reaches them through `util/feature`'s and featuregate's.
- Translating `featureGate` (E's preference) was considered and not done. Goose's G1 (aliases) does not
  block the two methods (their signatures name no alias; `Set`'s callee `SetWithLogger` takes `klog.Logger`,
  which goose resolves in signatures), and the struct is axiomatized for want of `sync`/`sync/atomic` among
  featuregate's imports (not tried). But `featureGateOk` would then be a
  proof obligation over `Enabled`'s and `Set`'s closures (versioned specs at the emulation version,
  `SetFromMapWithLogger`'s checks, klog) and over the registration (`AddVersioned` of the skipped
  `defaultVersionedKubernetesFeatureGates`): a proof project like etcd's own featuregate-3, not a pin. Follow-up.
- Witness: none. `featureGateOk` is over the opaque `featureOffRaw`/`featureOnRaw` and the opaque methods; a
  model needs a shared reading of the gate (E's option (a)): "witness needs a shared model of
  `featureOffRaw`/`featureOnRaw` and of `featureGate.Enabled`/`Set`".
- New trusted entries (for E): `featureGate.Enabled`, `featureGate.Set`, `features.init.0`.
- Callers adjusted: `Proof/github_com/mit_pdos/etcd_grove/examples/k8s/etcd3/{watchList,noStreaming}.lean`
  (one more `%-` destructing `featureInit`); `Proof/k8s_io/apiserver/pkg/{util/feature,features}/Init.lean`
  regenerated.

## `labels.LabelSelectorAsSelector.wp_proof` (G1): a patch over N9b

N9b converted the axiom to `LabelSelectorAsSelector.implOk` (an opaque body) and owns its files, so this is a
patch, `/shared/tmp/ps2/dyn/prod/labels.patch`, for the lead to apply after N9b.

- dyn methods: `.Empty`, `.Matches` (of `selOk`).
- Fix: `selOk` (`SelDefs.lean`) gains `⌜i.ty = labels.nothingSelector.ty ∨ i.ty = labels.internalSelector.ty⌝`.
  Go (apimachinery `ef23adaea1b3` of the fork): `LabelSelectorAsSelector` (`pkg/apis/meta/v1/helpers.go:36-77`)
  returns `labels.Nothing()` (`sharedNothingSelector`, a `nothingSelector{}`, `pkg/labels/selector.go:113-118`),
  `labels.Everything()` (`sharedEverythingSelector`, an `internalSelector{}`, `:96-98`), `NewSelector().Add(...)`
  (an `internalSelector`), or `nil` with an error (no `selOk` then). The finite disjunction is a case split
  for the gate.
- labels' toml: `nothingSelector.Empty`/`Matches` translated (`return false`), `internalSelector.Matches` trusted
  (opaque body, `TrustedCode/k8s_io/apimachinery/pkg/labels.lean`, `selector.go:422-429`). Not translated with
  its closure: `Requirement.Matches` calls `strconv.ParseInt` and klog, whose imports reorder labels'
  initialization for every importer (checked: `wp_initialize'` gains the clock/reflect extension classes and
  three init steps, the k8s `PkgTable`s change), and its reachable part would have to be proved to give
  `selMatch`. `internalSelector.Empty` was already translated.
- N9b's `implOk` takes `[labels.Assumptions]`, its `wp_proof` a `labels_sem` variable.
- Callers adjusted: the two `daemonSetLister` proofs (one more `%-` destructing `selOk`).
- Witness: N9b's, if any, must return one of the two types (and prove `Matches` over the opaque
  `internalSelector.Matches.impl`: needs a model of it, so likely "witness needs a shared model of
  `internalSelector.Matches`").
- New trusted entry: `labels.internalSelector.Matches`.

## `NewLoggableTxnRequest.wp_proof` (G1)

- dyn method: `.String` (of `txn.stringerOk s`).
- Fix: post `{{ (p : Loc), RET #(interface.mkOk (ptr etcdserverpb.txnRequestStringer.ty) #p); txn.stringerOk
  (interface.mkOk (ptr txnRequestStringer.ty) #p) }}` (inside `stringerOk` the fact is
  `⌜interface.mkOk T #p = GoInterface.ok si⌝`, the receiver's own binder). Go: `return
  &txnRequestStringer{request}` (etcd `8b012706e`, `api/etcdserverpb/raft_internal_stringer.go:81-83`).
- Pin only: `(*txnRequestStringer).String` is names-only (N8 owns etcdserverpb's TrustedCode), so the row stays,
  dyn-typed (`*etcdserverpb.txnRequestStringer.String`, unpinned). N8 follow-up: trust or translate it.
- Callers: `WarnOfExpensiveReadOnlyTxnRequest.wp_proof` unchanged (builds).

## `probing.NewProber.wp_proof` (G1)

- dyn methods: `.Remove`, `.RemoveAll` (of `probing.proberOk p`).
- Fix: post `{{ (l : Loc), RET #(interface.mkOk (ptr probing.prober.ty) #l); probing.proberOk (interface.mkOk
  (ptr prober.ty) #l) }}`. Go: `p := &prober{targets: make(map[string]*status)}; ...; return p` (probing
  `a49e3df8f510`, `prober.go:31-39`).
- Pin only: `prober` is an axiomatized type (its fields need `sync`, `net/http`) and its methods names-only, so
  the rows stay, dyn-typed (`*probing.prober.Remove`/`.RemoveAll`, unpinned). N follow-up: trust the two
  methods with opaque bodies (a witness of `RemoveAll`/`Remove` returning is easy over a model prober).
- Callers: `rafthttp` `TransportStart.lean`/`Transport__Start.lean` unchanged (build).

## `backend.newBoltLoggerZap.wp_proof` (G1): finding, no change

- dyn row: `.?` (the methods of `boltLogger l`, `∀ m ∈ boltLogMethods`: `Debugf`, `Errorf`, `Infof`, `Warningf`).
- The type is already pinned: the post has `⌜∃ lc, l = interface.mkOk (ptr zapBoltLogger.ty) #lc⌝` (batch
  38.1 of `notes/bbolt-proof-plan.md`; Go: `return &zapBoltLogger{...}`, etcd `8b012706e`,
  `server/storage/backend/backend.go:1156-1159`). Two reasons the row stays:
  1. `boltLogger` (`Spec/go_etcd_io/bbolt/Logger.lean`, bbolt's logger contract) is a `match l with | .ok li
     => ...`: the receiver is the match's `li`, about which no fact holds (the gate cannot carry `l = mkOk T v`
     into the alternative); restating `boltLogger` as `∃ li, ⌜l = ok li⌝ ∗ ...` would touch bbolt's proofs.
  2. even recognized, the methods are names-only: `Warningf` is `zapBoltLogger`'s own
     (`backend.go:1169-1171`, calling `SugaredLogger.Warnf`), `Debugf`/`Errorf`/`Infof` are promoted from the
     embedded `*zap.SugaredLogger` (names-only zap). Translating them only moves the claim into zap's
     names-only table entries, hidden in a translated body; pinning needs zap's four `SugaredLogger` methods
     trusted (or a zap model): N follow-up.
