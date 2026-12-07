# d6 step 4a: exact text (draft, read at lean 6610f9a4c0)

I've drafted the step 4a text below for E's review. Nothing was edited and the scan was not run; the axiom reach in §2 comes from grep only. Source is lean @ 6610f9a4c0, and paths are relative to `/shared/tmp/coord-03/lean-read`.

**Five things for E before anything lands:**
- **Three items in the plan's axiom list are wrong.** `InvRest.lean` has no `axiom` declaration now; line 156 only mentions an axiom that was retired. The `wp_proof`s of `applyAll`, `applySnapshot`, `recoverSnapshot` and `backend.Snapshot` are theorems, not axioms. And `backend.Snapshot.spec` does not name `metaTMR` at all.
- **The minimal set touches no Spec file.** Q at its default needs edits only in `CindexBackend.lean`, plus a few proof lines in `SnapApplyOpen.lean` and `SnapSendBranch.lean`. Threading Q through `bootBackendNewM`, `bootIcLaw`, `bootOkK`, `bootstrapContractK` and `snap_create` (I call this 4a′, §1c) only helps once the specs of `bootstrapBackend` also thread it. That means `bootstrapBackend.spec`, `specRestartAt` and `specRestartAtM`, which all take `∀ Ir` and `∀ γB, Ir γB`. That is a4's territory, so I recommend 4a′ lands together with a4.
- **`bootIcLaw` should take Q as a parameter, not a `∀`.** 4b's law reads the authority in `Pk`, so it cannot hold for every Q.
- **4b will hit two places that keep the default.** `srvBeHooked` (`InvApplier.lean:768,775`, inside `isServer`) and `bootOkK`'s `HmetaSnap` (`:537`, so also `applySnapshot.specSnapM`) leave Q at `True`. A backend opened by `applySnapshot` therefore loses the authority.
- **One untested bit of Lean.** `hQ` has a default proof (`:= by exact metaTMR_Q_true`); I don't know of an existing example in the repo. If it fails to elaborate, the fallback is an explicit `hQ` at 6 outside call sites (`Results.lean:763,785`, `BuildLemmas.lean:114,156`, `SnapSendBranch.lean:139,205`).

## 1. Old → new text

### 1a. Core (`Proof/.../etcdserver/CindexBackend.lean`)

**`metaTMR` (:344-350).** Lines 346-349 are unchanged. Append to the docstring: "(d6 step 4a) And the caller's index-indexed resource `Q m.1` (default `True`), which the hooks move up along the stored index (`metaTMR_after_save`'s `hQ`)."
```
-    (m : MetaCI) : IProp GF :=
+    (Q : w64 → IProp GF := fun _ => iprop(True)) (m : MetaCI) : IProp GF :=
 ...
-     ∃ rt : w64, ⌜metaRaftTermOf S = some (m.1, rt) ∧ rt ≠ W64 0⌝)) ∗ Ir)
+     ∃ rt : w64, ⌜metaRaftTermOf S = some (m.1, rt) ∧ rt ≠ W64 0⌝)) ∗ Ir ∗ Q m.1)
```

**New lemma, placed before `metaTMR_after_save`:**
```
/-- (d6 step 4a) The default `Q`'s mover. -/
theorem metaTMR_Q_true :
    ⊢ (□ ∀ a b : w64, ⌜uint.Z a ≤ uint.Z b⌝ -∗ (iprop(True) : IProp GF) ==∗ iprop(True)) := by
  iintro !> %_ %_ %_ _; imodintro; itrivial
```

**`metaTMR_unfold` (:361):**
```
-theorem metaTMR_unfold (cl : Cluster) (π : ApplyPhys) (γ : BNames) (P : BParams) (Ir : IProp GF)
-    (m : MetaCI) :
-    metaTMR (GF := GF) cl π γ P Ir m =
-      iprop((∃ S : Data, … metaRkOk cl π m (metaRaftTermOf S)) ∗ Ir) := by
+theorem metaTMR_unfold (cl : Cluster) (π : ApplyPhys) (γ : BNames) (P : BParams) (Ir : IProp GF)
+    (Q : w64 → IProp GF) (m : MetaCI) :
+    metaTMR (GF := GF) cl π γ P Ir Q m =
+      iprop((∃ S : Data, … metaRkOk cl π m (metaRaftTermOf S)) ∗ Ir ∗ Q m.1) := by
```

**`metaTMR_agree` (:368-372):**
```
-    (st : BSess) (m : MetaCI) (Ir : IProp GF := iprop(True)) :
-    batchLocked (GF := GF) γ P b st ∗ metaTMR cl π γ P Ir m ⊢
+    (st : BSess) (m : MetaCI) (Ir : IProp GF := iprop(True)) (Q : w64 → IProp GF := fun _ => iprop(True)) :
+    batchLocked (GF := GF) γ P b st ∗ metaTMR cl π γ P Ir Q m ⊢
       batchLocked γ P b st ∗ hkOwn γ (hkData P st.S) ∗ ⌜metaIs st.S m⌝ ∗
-        metaRkOk cl π m (metaRaftTermOf st.S) ∗ Ir := by
+        metaRkOk cl π m (metaRaftTermOf st.S) ∗ Ir ∗ Q m.1 := by
```
Because the new conclusion ends in `… ∗ Ir ∗ Q m.1`, the existing patterns `⟨…, #Hrk, HIr⟩` (at :905, :1126 and `SnapSendBranch:185`) bind `HIr : Ir ∗ Q mm.1` and need no change.

**`metaTMR_after_save` (:390-394).** `hk` goes in positionally after `hb`. The `Ir ∗ Q` premise is a single wand argument, so callers keep passing `HIr` whole.
```
     (hb : k ≠ W64 0 → rtm = W64 0 → k = π.m0.1 ∧ mm.1 = k) (Ir : IProp GF := iprop(True)) :
→    (hb : k ≠ W64 0 → rtm = W64 0 → k = π.m0.1 ∧ mm.1 = k)
     (hk : k ≠ W64 0 → uint.Z mm.1 ≤ uint.Z k) (Ir : IProp GF := iprop(True))
     (Q : w64 → IProp GF := fun _ => iprop(True))
     (hQ : ⊢ □ ∀ a b : w64, ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q a ==∗ Q b := by exact metaTMR_Q_true) :
     srvTermPos (GF := GF) cl -∗ hkOwn γ (hkData P S') -∗ metaRkOk cl π mm r -∗
-      (⌜k = W64 0⌝ ∨ □ srvCIPair cl k tm) -∗ Ir ={⊤}=∗ metaTMR cl π γ P Ir (metaAfterSave mm k tm) := by
+      (⌜k = W64 0⌝ ∨ □ srvCIPair cl k tm) -∗ (Ir ∗ Q mm.1) ={⊤}=∗
+        metaTMR cl π γ P Ir Q (metaAfterSave mm k tm) := by
```

**Hook theorems.** Let **[QB]** stand for these two binders:
```
    (Q : w64 → IProp GF := fun _ => iprop(True))
    (hQ : ⊢ □ ∀ a b : w64, ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q a ==∗ Q b := by exact metaTMR_Q_true) :
```

| Theorem | Binder line | Change | Lines with `metaTMR` |
|---|---|---|---|
| `ci_hook_backend_run` | :890 | `(Ir : IProp GF := iprop(True)) :` becomes `… (Ir …)` + [QB] | :896, :900 `… P Ir)` → `… P Ir Q)` |
| `ci_hook_backend` | :965 | same | :971, :974 same |
| `ci_hookFnSpec` | :1027 | same | :1037 same |
| `ci_saveSpec` | :1076 | same | :1082 same |
| `ci_hook_freeze_run` | :1111 | `(hps : s.pending = false) :` becomes `(hps …)` + [QB] | :1116, :1121 `(metaTMR cl γA.ph γ P)` → `(metaTMR cl γA.ph γ P (iprop(True)) Q)` |
| `ci_saveFreeze` | :1184 | same | :1189 same |

The two freeze theorems write `Ir` out as `(iprop(True))` because Q comes after it positionally. If E prefers, they could get a defaulted `Ir` binder instead.

### 1b. Definitions an axiom reaches: all keep the default, all with no textual change

- `bootOk`, `bootOkK` and `bootOkRK`/`bootOkR` (`InvRestart.lean:927,969`) stay as they are.
- In the minimal 4a the following are also unchanged: `srvBeHooked`, `snapOpenK`, `srvMetaSnap`, `srvStopChans`, `snapWalkPost`, `ciObsT`, `mergedImgM`, `srvDiskImageAt`, `bootBackendRowsR*`, `bootBackendNew*`, `bootIcLaw`.
- So are all Spec files: `recoverSnapshot` (:94,119,270,293,394,399,419,424), `EtcdServer__applySnapshot:285`, `EtcdServer__applyAll:282`, `bootstrapBackendRestartAt:162,187,200,321,332`.

In each of these, the default is filled in implicitly. The only text change any axiom reaches is `metaTMR`'s own body: `∗ Ir` becomes `∗ Ir ∗ Q m.1`, which is `∗ True` at the default.

### 1c. 4a′ threading (only if E wants it now; I recommend landing it with a4)

**`bootBackendNewM` (`Spec/.../bootstrapBackendRestartAt.lean:184-187`).** `bootBackendNew_M` stays `rfl`.
```
-    (tg : Option Fs.Ino) (Ir : backend.BNames → IProp GF := fun _ => iprop(True)) : IProp GF :=
+    (tg : Option Fs.Ino) (Ir : backend.BNames → IProp GF := fun _ => iprop(True))
+    (Q : backend.BNames → w64 → IProp GF := fun _ _ => iprop(True)) : IProp GF :=
   backend.newPostKM d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
-    (fun γB => batchLockInv γA (metaTMR cl γA.ph γB d.P (Ir γB))) (bootLeft N) d.be D tg
+    (fun γB => batchLockInv γA (metaTMR cl γA.ph γB d.P (Ir γB) (Q γB))) (bootLeft N) d.be D tg
```

**`bootIcLaw` (:197-200).** Q is a parameter; callers' text is unchanged.
```
-def bootIcLaw (cl : Cluster) (P : BParams) (md : BMode HasLC.hasLC GF) : IProp GF :=
+def bootIcLaw (cl : Cluster) (P : BParams) (md : BMode HasLC.hasLC GF)
+    (Q : BNames → w64 → IProp GF := fun _ _ => iprop(True)) : IProp GF :=
 …
-      (fun γB => batchLockInv (γA.withPh (futPhys π γB)) (metaTMR cl (futPhys π γB) γB P (Ir' γB))) md γB)
+      (fun γB => batchLockInv (γA.withPh (futPhys π γB)) (metaTMR cl (futPhys π γB) γB P (Ir' γB) (Q γB))) md γB)
```

**`bootOkK` (`InvBoot.lean:343`).** Q goes last, after `hw`, so `bootOk := bootOkK … none Rw Lk Ir` stays textually the same and still `rfl`. `HmetaSnap` (:535-537) stays at the default.
```
-    (Ir : backend.BNames → IProp GF := fun _ => iprop(True)) (hw : Option (WalH GF) := none) : IProp GF :=
+    (Ir : backend.BNames → IProp GF := fun _ => iprop(True)) (hw : Option (WalH GF) := none)
+    (Q : backend.BNames → w64 → IProp GF := fun _ _ => iprop(True)) : IProp GF :=
 :580 and :582  (metaTMR γ.cl γA.ph γB d.P (Ir γB))  →  (metaTMR γ.cl γA.ph γB d.P (Ir γB) (Q γB))
```

**`bootstrapContractK` (`FirstContractK.lean:141`).** The `Q γB (W64 0)` premise relies on §7 E (a first start's `m0.1 = 0`).
```
-  iprop(□ ∀ (Lk : TLink GF) (Ir : backend.BNames → IProp GF)
+  iprop(□ ∀ (Lk : TLink GF) (Ir : backend.BNames → IProp GF) (Q : backend.BNames → w64 → IProp GF)
 :160  bootIcLaw γ.cl (bootP (storage.openLimit cfg)) (srvFirstMd KB hKB IC Out gic gout γt i0))
    →  bootIcLaw γ.cl (bootP (storage.openLimit cfg)) (srvFirstMd KB hKB IC Out gic gout γt i0) Q)
 :164  Lk.B ∗ (∀ γB : backend.BNames, Ir γB) }}
    →  Lk.B ∗ (∀ γB : backend.BNames, Ir γB) ∗ (∀ γB : backend.BNames, Q γB (W64 0)) }}
 :172  bootOkK … (some k.i0) (Lk := Lk) (Ir := Ir) (hw := some h) ∗
    →  bootOkK … (some k.i0) (Lk := Lk) (Ir := Ir) (hw := some h) (Q := Q) ∗
```

**`snap_create` (`SnapApplyOpen.lean:63-84`).** `snapOpenK` gains the same `(Q … := fun _ _ => iprop(True))` after `Ir`, with `(metaTMR … (Ir γB) (Q γB))` at :52.
```
     (Ir : backend.BNames → IProp GF := fun _ => iprop(True)) :
→    (Ir : backend.BNames → IProp GF := fun _ => iprop(True))
     (Q : backend.BNames → w64 → IProp GF := fun _ _ => iprop(True)) :
 …   (∀ γB : backend.BNames, Ir γB) -∗
+    (∀ γB : backend.BNames, Q γB π0.m0.1) -∗
 …   W ∗ batchLockInv (γA.withPh (futPhys π0 γB)) (metaTMR cl (futPhys π0 γB) γB P (Ir γB) (Q γB)) ∗
         snapOpenK cl γA π0 P Ir Q γB := by
```

## 2. Axiom reach (grep: every `axiom` under etcd server, storage and examples, by spec text)

| Axiom | Path to `metaTMR` | Text after the change |
|---|---|---|
| `bootstrap.wp_proofOne` (`bootstrapOne.lean:80`) | `specOne` → `bootOk` → `bootOkK` `Hnew`/`HmetaSnap` | unchanged, default implicit |
| `bootstrap.wp_proof_dist` (`bootstrapDist.lean:152`) | `specDist` → `bootOk` | unchanged, default implicit |
| `bootstrap.wp_proofUnserved` (`bootstrapUnserved.lean:91`) | `specUnserved` → `bootOk` | unchanged, default implicit |
| `bootstrap.wp_proofRestart` (`bootstrapRestart.lean:104`) | `specRestart` → `bootstrapRestartContract` → `bootOkR` → `bootOkRK` (`InvRestart:927,969`) | unchanged, default implicit |
| "`InvRest.lean`'s axiom" | none exists at 6610f9a4c0 | — |
| `applyAll` / `applySnapshot` / `recoverSnapshot` / `backend.Snapshot` | theorems (`EtcdServer__applyAll.lean:809`, `EtcdServer__applySnapshot.lean:376`, `recoverSnapshot.lean:1054`, `backend__Snapshot.lean:308`) | Spec text of the first three is unchanged (default implicit); `backend.Snapshot.spec` has no `metaTMR` |

Grep cannot settle one path: `isServer` → `srvFieldsAt` → `srvBeHooked` → `metaTMR`. No axiom's spec names `isServer` directly. The request-side axioms name `isServerReqM`/`isServerReadM`, and I did not follow those down to `srvReqFieldsAtM`. The scan's `mention` lines are the authoritative answer here. Whatever it lists, the reached text is the same `∗ True`.

## 3. `nomention` collection (format as in `etc/tcb-collections/etcd-safe-criterion.txt`)

Suggested name: `etc/tcb-collections/d6-4a-metaTMR.txt`.
```
# d6 step 4a (Q in metaTMR): the axioms whose statements reach metaTMR and the boot definitions that may thread Q,
# definitions unfolded (`nomention`; etc/tcb-report.py --help). Run at 6610f9a4c0 and after the edit; the
# `mention AXIOM NAME` lines must be the same set (at the default Q the reached text gains only `∗ True`).
# `axioms ^$`: no axiom/sorry/opaque entries, only the criterion's.
#   etc/tcb-report.py --collection etc/tcb-collections/d6-4a-metaTMR.txt
roots .
axioms ^$
nomention metaTMR
nomention metaTMR_after_save
nomention bootIcLaw
nomention bootBackendNewM
nomention bootOkK
nomention bootstrapContractK
```
Names match by their last components, so `metaTMR` does not match `metaTMR_after_save` and `bootOkK` does not match `bootOk`. Adding `nomention srvBeHooked` and `nomention bootOkRK` as optional lines would show the paths in §2.

## 4. What breaks, minimal 4a (about 55-75 lines)

- **`CindexBackend.lean`, `metaTMR`, `metaTMR_unfold`, `metaTMR_agree` statements** (≈6 lines): the new binder. `agree`'s `iframe Hr HIr` may need `HIr` split into `Ir` and `Q` (+1).
- **New `metaTMR_Q_true`** (+5 lines).
- **`metaTMR_after_save` proof** (+8-10 lines): intro `⟨HIr, HQ⟩` and `rw [metaAfterSave_fst]`. In the `k = 0` case, frame `HQ` once rewritten. Otherwise use `imod hQ` at `hk h0`.
- **Six hook statements** (≈18 lines): [QB] and `… Ir Q`.
- **Hook proofs** (≈12 lines): the calls at :905, :936-937, :977, :1041, :1044, :1087, :1089, :1126, :1158 and :1194 pass `(Q := Q) (hQ := hQ)`. :936 and :1158 also pass `Hmono` as `hk`. Its shape `k ≠ W64 0 → uint.Z mm.1 ≤ uint.Z k` is exactly what `commit_save_au` and `commit_freeze_au` give.
- **`SnapApplyOpen.lean:92-97`** (`snap_create`'s `iunfold metaTMR`): the goal gains `(fun _ => iprop(True)) π0.m0.1`, so add `itrivial` and maybe `beta_reduce` (+1-2).
- **`SnapApplyOpen.lean:144-149`** (`boot_create`): the `itrivial` branch now faces `True ∗ True` (+1).
- **`SnapSendBranch.lean:192`**: `iframe HIr` against `Ir ∗ Q mm.1` may need splitting (0-2). `:252` is unchanged, because its `-` drops the whole tail.
- **Partial applications such as `metaTMR cl π γ P`** in `rw [show …]` (`NewServerR:2280`, `SnapApplyIsServer:78`, `SnapApplyKV:125`) and every `rfl` (`bootOk`, `bootBackendNew_M`, `bootBackendRowsR_X`): no change expected, since the default fills in the same way on both sides.

If 4a′ goes in too, add roughly 150-300 lines:
- the `bootstrapBackend` Spec triples, each with `∀ Q` and the initial `∀ γB, Q γB m0.1` (or `ms.1`, per §7 D);
- `bootstrapBackend.lean` at :222-234, where Q is split like `Ir0`/`IrN`, and the four `snap_create` calls at :281, :532, :628 and :1526;
- `SnapApplyWalk:344`, which must prove `∀ γB, True`;
- `bootIcLaw`'s users in `CrashContractK` (5), `FirstContractK` (1) and `bootstrapBackend` (6);
- `bootOkK`'s builders in `FirstContractK` and `BootParts`.

### Critical Files for Implementation
- /shared/tmp/coord-03/lean-read/Proof/go_etcd_io/etcd/server/v3/etcdserver/CindexBackend.lean
- /shared/tmp/coord-03/lean-read/Proof/go_etcd_io/etcd/server/v3/etcdserver/SnapApplyOpen.lean
- /shared/tmp/coord-03/lean-read/Proof/go_etcd_io/etcd/server/v3/etcdserver/SnapSendBranch.lean
- /shared/tmp/coord-03/lean-read/Spec/go_etcd_io/etcd/server/v3/etcdserver/bootstrapBackendRestartAt.lean
- /shared/tmp/coord-03/lean-read/Proof/go_etcd_io/etcd/server/v3/etcdserver/InvBoot.lean