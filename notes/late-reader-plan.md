# mvcc's late readers across `Restore` (`hashByRev`), the plan as built (2026-12-05)

Approved: coordinator-E, #85 7434069829, on the plan #85 7434048819. Order: after `/version`'s item 1, before
`store.hashByRev`'s proof, which retires `axiom mvcc.store.hashByRev.wp_proof`. No trust is involved: `backend.Close`
is proved and needs no `rdTok`.

## The obstacle

`hashByRev` (`kvstore.go:186-191`) calls `s.mu.RUnlock()` while its read transaction `tx` is still held. A reader's
pool slot `idxSlot = idxReader ∗ storeRT` (`storeRT` = `rdTok ∗ bOpen rdOpen` of the current backend) is out under
`s.mu` (`wDep`). `restore_switch` (`RestoreMoves.lean`) proves that no slot is out under `s.mu` (`j = 0`), because
`store.Restore` holds `s.mu` exclusively. Review 3e's F8.

## The accounting (refines the approved plan's "receipt ghost `lateRcpt γ e`")

A **late** reader has given back its index reader and its open share (`readerPool_detach`, before `s.mu.RUnlock`;
`tx.RLock` already took the share), and keeps only the backend's `rdTok` inside `rtHeld`. It must come back once with
its ticket (`readerPool_lateIn`, after `tx.RUnlock`), and must learn there whether a `Restore` has run since.

- **Receipts: a ghost map** `γ.rc : Nat ⇀ PhysNames` (a store-level name, a new `StoreNames` field), auth in the pool.
  At `detach` the reader gets a fresh entry `i ↪ p`, where `p` is the pool's phys names at the time. The entry is the
  late ticket. Its membership in the auth map is the lookup lemma.
- **`poolBody γ o`** gains `M` and its map: for each `i ↦ p'`,
  - `p' = γ.phys` (current): the late slot, `idxReader o.ti γ.idx ∗ storeOpen γ` (the open-share half of `storeRT`);
  - otherwise (stale: a `Restore` has run since): an idle ticket `ownTok γ.tk` the pool keeps for the reader.

  The count becomes `k + j + w + r + #{i | M i = γ.phys} = nReaders`. Stale entries' slots are already among the `k`
  idle ones.
- **`readerPool_lateIn`** with `i ↪ p` and the `rdTok` of `p`'s backend:
  - if `p` is current: `idxReader ∗ storeOpen ∗ rdTok` is an idle slot again, and the reader's late ticket becomes an
    idle ticket (`k + 1`);
  - if stale: drop `rdTok` (the old backend is closed or closing, and its tokens are worth nothing), and take the idle
    ticket the entry kept.

  The entry is deleted either way.
- **`restore_switch`**: every current late entry becomes stale. Its old open share goes out with the idle slots' (see
  below), and its old `idxReader` is dropped. A slot is refilled as idle from the new tokens (`k + l`). `ownTokAuth γ.tk`
  is grown by `l` (`ownTokAuth_add`), and those new tickets go into the stale entries. Then `j = w = 0` holds as
  before, and the late entries have no `wDep`.
- **The switch's post** returns `nReaders - rt` old **open shares** (`storeOpen γ`) instead of whole `storeRT`s: the
  idle slots' old `rdTok`s are dropped, and the late slots have none. This flows through `restoreOnRest`/`rep_back3`
  in `store__Restore.lean` to `storeRTs_shares` → `storageRest` (open shares only). So `KV.Restore.contract`'s text
  stays the same, and so does the server's close assembly (`SnapApplyWalk.lean` ~968-990). Check both in the land
  request.

## Order (riskiest first)

1. `StoreNames.rc`, `storeOpen`/`storeRT` split, `poolBody` with `M`; the pool lemmas (checkout/checkin/retire,
   `_ws`) re-threaded with the map unchanged.
2. `restore_switch` with the stale conversion and the open-share post; `store.Restore`'s proof and
   `restoreOnRest`/`rep_back3` and `storeRTs_shares`' users.
3. `readerPool_detach`, `readerPool_lateIn`.
4. `store.hashByRev.wp_proof` over them (spec unchanged: `storeReaderC` in and out); delete the axiom.
