# `storage.OpenBackend`, generic in the backend's mode: packet (G1, 2026-11-29)

From: the etcd_safe owner (upamanyus worker, session 3ed02d4d), for coordinator-E.
- **kaashoek's condition 3** (#50, 2026-11-29 00:35Z): the crash variant of `OpenBackend`'s axiom post comes as a packet.
- **coordinator-E's ruling** (#50 01:15:33Z): one axiom, not a second one. Restate `storage.OpenBackend.wp_proof`'s spec generically in the mode, so that its plain instance is today's text word for word and its crash instance is the crash text. The crash instance needs a fresh `axiom`-skill review against Go.

Branch `etcd-safe-g1/2026-11-28`. The axiom keeps its name, `storage.OpenBackend.wp_proof`, so the axiom count is unchanged.

## The spec, restated (`Spec/go_etcd_io/etcd/server/v3/storage/OpenBackend.lean`)

```lean
abbrev storage.OpenBackend.spec : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)] (cfg : ServerConfig) (h : GoInterface) (P : BParams)
    (D : Data) (W Pk K : BNames → IProp GF) (md : BMode HasLC.hasLC GF) (Qc : IProp GF),
  {{ isPkgInit pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' D Qc md ∗ openPre cfg h P D W Pk K }}
    OpenBackend cfg h
  {{ (b : Loc) (γ : BNames), RET #(interface.mkOk (PointerType backend.ty) #b);
      newPostKM γ P W Pk K b D md.tagOf ∗ hooksAt b h ∗ bFile γ path ∗ bPath γ.db path ∗
      openOutM γ P W Pk cfg.UnsafeNoFsync' Qc md }}
```

The vocabulary, by mode (`InvNew.lean`, `InvOpen.lean`):
- `newFileM path noFsync D Qc .plain = fileHolds path D`.
- `newFileM path noFsync D Qc (.crash i0 KB _ _ _)` is `⌜noFsync = false⌝ ∗ onFs (nameAtF path i0) ∗ AU <{ onFs (bbolt.fileHoldsMDurC i0 D) }> @ ⊤ \ ↑(dbNs path), ∅ <{ ⌜True⌝, COMM Qc }> ∗ KB D D`.
- `openOutM … .plain = (⌜noFsync = false⌝ -∗ dbOpts γ.db)`.
- `openOutM … (.crash i0 KB _ _ _) = cmtInvK γ P (W γ) (Pk γ) i0 KB ∗ Qc`.
- `newPostKM … none = newPostK …` (by `rfl`, `newPostK_eq`), and `BMode.plain.tagOf = none`.

## The plain instance is today's text, word for word

`storage.OpenBackend.spec_plain` (`Proof/go_etcd_io/etcd/server/v3/storage/OpenBackendPlain.lean`) is proved from the axiom at `md := .plain`. Its statement is the pre-G1 text:
- **pre:** `fileHolds (backendPathOf cfg.DataDir) D ∗ openPre cfg h P D W Pk K`;
- **post:** `newPostK γ P W Pk K b D ∗ hooksAt b h ∗ bFile ∗ bPath ∗ (⌜cfg.UnsafeNoFsync' = false⌝ -∗ dbOpts γ.db)`.

Its proof is only a `simp only [newFileM, openOutM, BMode.tagOf]` and `newPostK_eq`, so at `.plain` the axiom says exactly what it said before. The two callers (`bootstrapBackend`, `OpenSnapshotBackend`) use the corollary, unchanged otherwise.

## The crash instance (new; needs the fresh review)

At `md := .crash i0 KB hh hKBt hKB` (`KB` timeless, with `kbStepK`):
- **pre:** `UnsafeNoFsync` off; the claim on the backend path's name naming the file `i0`; the caller's atomic update over bbolt's settled durable file of `D` (held in the caller's invariant, committing to `Qc`); `KB D D`; `openPre`.
- **post:** `newPostKM … (some i0)` (the stop channels at the crash tag); `cmtInvK γ … i0 KB` (bbolt's crash record and the payload in the backend's commit invariant); `Qc`.

What it claims, and from what:
- **The same wrapper.** It claims what the proved `backend.New.spec` at the crash mode claims of `New` (`New.wp_proof`, over `newBackend.wp_proof` at the crash mode), behind the same goroutine-and-timeout wrapper as the plain instance. Its post is `New.spec`'s at the crash mode (`newOutM (.crash …) = cmtInvK ∗ Qc`), and its pre is `New.spec`'s plus `openPre`.
- **What remains trusted is the plain instance's trust:** that `OpenBackend` runs `newBackend(cfg, hooks)` in a goroutine, waits for it, and returns its backend, so `New`'s post passes through. The Go wrapper is unchanged and doesn't depend on the mode.
- **Against the plain instance, it claims less in one respect and more in another:**
  - **Less:** no `dbOpts`. The record is now given at bbolt's `Open.specC` commit point, not allocated from `dbOpts`.
  - **More:** the record in `cmtInvK` and the caller's update committed during the open. Both are from the proved `New.spec` (crash), over bbolt's proved `Open.specC` (W6).

## Evidence

- **`backend.New.spec` at the crash mode is proved.**
  - The record is never in a local frame: at bbolt's commit point it goes into the handoff invariant `recInv` (`kvGlue_OpenC`), then into `cmtInvK` in one ghost step (`cmt_alloc_crash`).
  - Both modes share one proof (`newBackend.wp_core`).
- **Full build and `tcb --check`:** see the branch head's commit message.

## Asks

- A fresh `axiom`-skill reviewer: the crash instance against Go (`server/storage/backend.go` `OpenBackend`/`newBackend`, `backend/backend.go` `New`/`newBackend`, bbolt's `Open`), and the plain instance's equality to the old text (`spec_plain`).
- coordinator-E: approval if the review passes (no top-level statement changes).

## Fresh review (2026-11-29, `axiom` skill, independent of the author): **SOUND**

No counterexample. The crash instance claims nothing beyond the proved `backend.New.spec` at the crash mode plus the wrapper the plain instance already trusts.

**The plain instance.** `spec_plain` is word for word the old text, compared against `git diff HEAD`. Its proof only unfolds definitions (`newPostK_eq` is `rfl`). G1 (β)'s vocabulary change doesn't affect it: `newPostK` is exactly the proved `New.spec`'s post at `.plain`.

**The crash instance against `New.spec`, item by item:**
- **Path and namespace:** `bcfg.Path = cfg.BackendPath()` (`server/storage/backend.go:34`), matching `backendPathOf`.
- **`UnsafeNoFsync`:** copied verbatim (`:35`).
- **The update, `Qc`, `KB`:** passed into the goroutine untouched. The goroutine forks at `⊤`, and the caller always receives the result exactly once (unbuffered channel).
- **The post:** equal to `New`'s `newOutM (.crash …)`, minus the goroutine's `threadTok`. Dropping `dbOpts` only weakens it.
- **`openPre` and the bounds:** the same in both modes.

**Attacks tried, all blocked:** a goroutine panic (excluded by `dbOpensOk`/`openMmapOk`), a result leaked or delivered twice, an update committed on the wrong thread or under the wrong mask, a path mismatch, `Qc` at plain, a `KB` that isn't timeless, `dbOpts` in crash mode.

**Fixes (docstrings only), applied:** the axiom's docstring and the spec file's header now describe the mode.

**Pre-existing, unchanged:** `newBackend` passes `cfg.MemoryMlock` to `bcfg.Mlock`, which `openPre` doesn't constrain; `dbOpensOk` covers it.
