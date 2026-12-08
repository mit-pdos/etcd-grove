# The lease's `Pf` and `ApplyLeasePrimary`: the route (etcd-grove-03, 2026-12-08)

Answers lease-timing #84 7534144892. Read at lean `72c536afc2`, the lease branch `0c0b9109fa` and `d6-r2-wip` `337cd63fc2`.

## What the floor is for
- `notes/lease-stage-b.md` §1.3: the spent record `monoNatLbOwn pf_m j`, which refutes a claim replayed after a restart at image index `i < j`.
- So it matters only when a member boots again after spending a token.

## When that happens today: never
- **Revocable leases never restart.** `srvModeOk` (`MemberDir.lean:103-106`) is a premise of every `NewServer.specCase` and requires `kv.lm ≠ .revocable` at `.stopped` and `.crashed`. `NewServerR.lean:80` and `NewServerCrash.lean:71` repeat it.
- **Theorem A runs at `lmOf d = .none`** (`EtcdBootCOff.lean:78`).
- So no provable deployment needs a persisted floor.

## Why the agreed instance is blocked
- `Pf := srvOutK k` hits `solo`'s plain mode, the `gen` arms' abstract `KbL`, and `applySnapshot`'s plain reopen.
- `Pf` gives only half of the design anyway: refuting a spent record at apply needs the floor's authority, which sits inside `srvKB`.

## The route: P
- **The spent record:** the persistent token entry plus a persistent per-member lessor pin `memberLessor m γl`, under the lease's names, required only when `lm = .revocable`.
- **Promote's spend:**
  - unspent: take the token;
  - spent: the pin says the spender was this boot's lessor, so `□ W γl L c` is already in hand.
- **What stays as it is:**
  - `Pf` stays at its default in every construction.
  - (C)'s floor (`γpf`, `srvOutK`, `srvKB_sync`, `KeepB`'s output) stays in place, unused.
- **What it needs:**
  - one pre conjunct supplying the pin, in `kvMember` (`MemberDir.lean:277`) or `NewServer.specCase`, allocated by the starts;
  - theorem A discharges it trivially, at `.none`;
  - it lands after (B), because it sits next to (B)'s `srvLateFresh` lines.
- **Condition:** Promote's `W` and the claim token must be gated on `lm = .revocable`. In `.none`/`.mono` deployments with restarts, theorem A among them, each boot has a new lessor, so a once-per-member pin can't hold there.
- **When the floor comes back:** when `srvModeOk` admits revocable restarts. That needs (iii) (the `gen` output law exposed) plus a crash-mode snapshot reopen.

## Alternatives, rejected for now
- **(i)** A server-owned floor in the apply thread: 200–400 lines, for the same scope as P.
- **(ii)** `solo` in keep mode: ≥1,500 lines; it reaches the `bootstrap.wp_proof*` axioms; the snapshot reopen is undesigned.
- **(iii)** The `gen` output law exposed in `NewServer.spec`: 350–900 lines; it serves only theorem A (`.none`) and is lost at the first snapshot.
- **(iv)** The floor carried by `bSynced`'s plain mode: 400–800 lines; it moves the fingerprints of the 21 axioms that reach `bSynced`.
