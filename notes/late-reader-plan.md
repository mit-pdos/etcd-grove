# mvcc's late readers across `Restore` (`hashByRev`), the plan as built (2026-12-05)

Approved: coordinator-E, #85 7434069829, on the plan #85 7434048819. Order: after `/version`'s item 1, before
`store.hashByRev`'s proof, which retires `axiom mvcc.store.hashByRev.wp_proof`. No trust is involved: `backend.Close`
is proved and needs no `rdTok`.

## The obstacle

`hashByRev` (`kvstore.go:186-191`) calls `s.mu.RUnlock()` while its read transaction `tx` is still held. A reader's
pool slot `idxSlot = idxReader ∗ storeRT` (`storeRT` = `rdTok ∗ bOpen rdOpen` of the current backend) is out under
`s.mu` (`wDep`). `restore_switch` (`RestoreMoves.lean`) proves that no slot is out under `s.mu` (`j = 0`), because
`store.Restore` holds `s.mu` exclusively. Review 3e's F8.

## The accounting, as built: epochs (refines the approved plan's "receipt ghost `lateRcpt γ e`")

A **late** reader has handed its index reader and its open share back to the pool (`readerPool_detach`, before
`s.mu.RUnlock`). It keeps what its `tx.RUnlock` will give back (`RD`, the real backend's `rdTok`). It must come back
once with its ticket (`readerPool_lateIn`, after `tx.RUnlock`), and there it learns whether a `Restore` has run since.
The plan first had one receipt per reader. As built, the accounting is per **epoch**: the stretch between two
`Restore`s, one per set of physical names. A restore then touches one count, not every late reader's entry.

- **The epochs' map** `γ.rc : Nat ⇀ GName × PhysNames` (a new last field of `StoreNames`, kept by `withPhys`).
  `lateBody γ o l` (`InvStore.lean`) holds:
  - its auth: `M.insert e (g, γ.phys)`, where `e` is the current epoch (above every key of `M`) and `g` is its
    late readers' token set;
  - `e ↪[γ.rc]□ (g, γ.phys)`, persistent;
  - `ownTokAuth g l`, with `l` the current epoch's late readers, and their `l` slots
    `lateSlot γ o = idxReader o.ti γ.idx ∗ storeOpen γ`;
  - for each past epoch `e' ↦ (g', _)` in `M`, its stash `lateStash γ g' = ∃ a, ownTokAuth g' a ∗ ownToks γ.tk a`.
    These are idle tickets kept for that epoch's `a` readers still out.
- **`poolBody`'s count** is `k + j + w + r + l = nReaders`.
- **`readerPool_detach`** (`ReaderLate.lean`) takes a checked-out reader's `lateSlot` and its `tko` ticket. It gives
  back the deposit (`wDep`, for `s.mu.RUnlock`) and a ticket `lateTicket γ e g = e ↪[γ.rc]□ (g, γ.phys) ∗ ownToks
  g 1`. That moves `j` down and `l` up by one.
- **`readerPool_lateIn γ p e g RD`** takes the ticket, `RD` and `□ (RD ∗ storeOpen (γ.withPhys p) -∗ storeRT
  (γ.withPhys p))`, and returns `ownToks γ.tk 1`:
  - if `e` is still current, `RD` and the slot's open share make a `storeRT`, so the slot is idle again (`k + 1`,
    `l - 1`);
  - otherwise `RD` is dropped (the old backend's), and the ticket is taken out of `e`'s stash.
- **`restore_switch`**, through `lateBody_switch`: the current epoch becomes past, with its stash. `ownTokAuth γ.tk`
  grows by `l`, and the `l` new tickets go into the stash. A fresh epoch `e + 1` starts, with `l = 0`. The late
  slots' open shares go out with the idle slots' (`replicate l (storeOpen γ)`), and their `idxReader`s are dropped.
  The slots are refilled as idle from the new tokens (`k + l`).
- **The switch's post** returns `nReaders - rt` old **open shares** (`storeOpen γ`), not whole `storeRT`s: the idle
  slots' old `rdTok`s are dropped, and the late slots have none. This flows through `restoreOnRest`/`rep_back3` in
  `store__Restore.lean` to `storeRTs_shares` → `storageRest` (open shares only). So `KV.Restore.contract`'s text
  stays the same, and so does the server's close assembly (`SnapApplyWalk.lean` ~968-990). Check both in the land
  request.
- **The walk's open share (step 4).** `keyWalkTx`'s `RLock` handed back only a token for `RUnlock`, and `RUnlock`
  returned the whole `RT`. A late reader needs the open share **before** `RUnlock`, to put it in the pool before
  `s.mu.RUnlock`. So `isKeyBackendG` gained a last parameter `RO`. `RLock` returns `∃ Tok RD, Tok ∗ RO ∗ □ (RD ∗ RO -∗
  RT) ∗ walk ∗ {{Tok}} RUnlock {{RD}}`. The store passes `storeOpen γ`. The real backend passes `bOpen γ rdOpen`:
  its `RLock` takes the share and gives it back, so `RD := rdTok`.

## Order (riskiest first)

1. `StoreNames.rc`, `storeOpen`/`storeRT` split, `poolBody` with `lateBody`; the pool lemmas (checkout/checkin/retire,
   `_ws`) re-threaded with the map unchanged.
2. `restore_switch` with the stale conversion and the open-share post; `store.Restore`'s proof and
   `restoreOnRest`/`rep_back3` and `storeRTs_shares`' users.
3. `readerPool_detach`, `readerPool_lateIn`.
4. `keyWalkTx`'s `RO`; `store.hashByRev.wp_proof` over them (spec unchanged: `storeReaderC` in and out;
   `unsafeHashByRev`'s post gains `err = nil`, `mvccInit` gains `hashRevSec`); delete the axiom. Linked in mvcc's
   `Link.lean`, which discharges `mvcc.api.hashByRev.law`.
