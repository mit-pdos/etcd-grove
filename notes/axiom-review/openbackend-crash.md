# `storage.OpenBackend`'s crash variant: packet (G1, 2026-11-29)

From: the etcd_safe owner (upamanyus worker, session 3ed02d4d), for coordinator-E. kaashoek's condition 3
(#50, 2026-11-29 00:35Z): the crash variant of `OpenBackend`'s axiom post comes as a packet, with the
before/after and the direction. **Nothing here is in the code yet.** The axiom is proposed text only. The
proved spec it rests on, `backend.New.specK`, is on `etcd-safe-g1/2026-11-28` (Link: `wp_NewK`).

## What exists today (unchanged)

`storage.OpenBackend.spec` (`Spec/go_etcd_io/etcd/server/v3/storage/OpenBackend.lean`, axiom
`storage.OpenBackend.wp_proof`). `OpenBackend(cfg, hooks)` runs `backend.New` in a goroutine with a
timeout, so the axiom is `New.spec`'s triple behind that wrapper:
- **pre:** `fileHolds (backendPathOf cfg.DataDir) D ∗ openPre cfg h P D W Pk K`;
- **post:** `newPostK γ P W Pk K b D ∗ hooksAt b h ∗ bFile γ path ∗ bPath γ.db path ∗
  (⌜cfg.UnsafeNoFsync' = false⌝ -∗ dbOpts γ.db)`.

The post is `New.spec`'s plus `dbOpts`. (G1 (β) changed the meaning of the vocabulary, not the text:
`newPostK`'s `isStopChans` is now the plain tag's; see "G1 (β) state" in `notes/etcd-dist-d6.md`.)

## Proposed: `storage.OpenBackend.specK`, beside it

The same wrapper around `backend.New.specK` (proved). The text, in the style of `OpenBackend.spec`:

```lean
abbrev storage.OpenBackend.specK : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)] (cfg : ServerConfig) (h : GoInterface)
    (P : BParams) (D : Data) (W Pk K : BNames → IProp GF) (i0 : Fs.Ino) (KB : Data → Data → IProp GF)
    (hKBt : ∀ Dl Dn, Timeless (KB Dl Dn)) (hKB : kbStepK KB) (Qc : IProp GF),
  cfg.UnsafeNoFsync' = false →
  {{ isPkgInit pkg_id.go_etcd_io.etcd.server.v3.storage ∗ openPre cfg h P D W Pk K ∗
      onFs (nameAtF (config.backendPathOf cfg.DataDir') i0) ∗
      AU <{ onFs (bbolt.fileHoldsMDurC i0 D) }> @ ⊤ \ ↑(dbNs (config.backendPathOf cfg.DataDir')), ∅
        <{ ⌜True⌝, COMM Qc }> ∗
      KB D D }}
    OpenBackend cfg h
  {{ (b : Loc) (γ : BNames), RET #(interface.mkOk (PointerType backend.ty) #b);
      newPostKM γ P W Pk K b D (some i0) ∗ cmtInvK γ P (W γ) (Pk γ) i0 KB ∗ hooksAt b h ∗
      bFile γ (config.backendPathOf cfg.DataDir') ∗ bPath γ.db (config.backendPathOf cfg.DataDir') ∗ Qc }}
```

## Before and after, and which way it moves

- **Pre: `fileHolds path D` is replaced by the crash-mode file.**
  - The new pre has three parts: the claim on the name (`nameAtF path i0`); the caller's atomic update over the settled durable file (`fileHoldsMDurC i0 D`, held in the caller's own invariant); and the client's payload `KB D D`.
  - It also needs `UnsafeNoFsync` off: bbolt's `Open.specC` needs a syncing database.
  - `openPre` is unchanged.
- **Post: two changes.**
  - The stop channels are at the crash tag (`newPostKM … (some i0)`).
  - `cmtInvK γ … i0 KB` and the caller's `Qc` are added; `dbOpts` is dropped.
  - Why `cmtInvK`: the backend's commit invariant now holds bbolt's crash record and the payload. The opener's keep reads it (T7's `memberBackend.law`).
  - Why `dbOpts` goes: it was needed only to allocate the record (`dbCrashKeep_new`). bbolt's `Open.specC` now gives the record at its own commit point.
- **Direction.** The post is exactly `New.specK`'s, and the pre is `New.specK`'s plus `openPre` (as in the plain axiom). So it **claims no more of `OpenBackend` than the proved `New.specK` claims of `New`**. What stays trusted is what the plain axiom already trusts: that `OpenBackend`'s goroutine and timeout pass `New`'s post through.
- **Compared with the plain axiom**, it claims less in one respect and more in another:
  - **Less:** no `dbOpts`.
  - **More:** the record and the payload in `cmtInvK` (not stated before), and the caller's update committed at the open.

  Both come from the proved `New.specK`, over bbolt's proved `Open.specC` (W6) and its crash record.

## Evidence

- **`backend.New.specK`** is proved (`New.wp_proofK`, over `newBackend.wp_proofK`):
  - it shares one proof with `New.spec` (`newBackend.wp_core`, generic in the mode);
  - the record is never in a local frame: at bbolt's commit point it goes into a handoff invariant (`recInv`), then into `cmtInvK` in one ghost step (`cmt_alloc_crash`).
  - Link results: `wp_newBackendK`, `wp_NewK` (`storage/backend/Link.lean`).
- **`tcb --check`** is unchanged (no axiom added; the proposal above is not in the code).

## Asks

- coordinator-E: approve the axiom text, or route it to an independent review. Its post is `New.specK`'s, and its pre is `New.specK`'s plus `openPre`. It claims nothing beyond the proved spec, except the wrapper, which the plain axiom already trusts.
- Then: the call site (`bootstrapBackend`'s crash-mode path, B4 / D-B4-5) takes `OpenBackend.specK` when the server runs in crash mode.
