# The snapshot directory's history pin and name-length fact (snapdir-pin, 2026-12-04)

A review by the `axiom` skill of the two snapshot axioms whose *meaning* (not text) branch
`snapdir-pin/2026-12-04` (head `c36019f7bb`) changes. The axioms take the snapshot directory's handle
`snapDirInvH`, whose invariant `snapDirInvK` now has a pin arm and a name-length fact. It builds on the
F1 review (`snapdirown-nodir.md`, the no-directory fact) and does not redo it. The worktree was only
read. Nothing was built and no Lean counterexample was attempted, because no attack reached a provable
triple. The Go facts used were measured on the stock-ext4 configuration (below).

## Axioms reviewed

- `snap.Snapshotter.SaveDBFrom.wp_proof` (`Proof/go_etcd_io/etcd/server/v3/etcdserver/api/snap/Snapshotter__SaveDBFrom.lean`;
  spec `Spec/.../snap/Snapshotter__SaveDBFrom.lean`). Its pre takes `snapDirInvH sd γd img Rm`.
- `snap.Snapshotter.ReleaseSnapDBs.wp_proof` (`Proof/.../snap/Snapshotter__ReleaseSnapDBs.lean:28`; spec
  `Spec/.../snap/Snapshotter__ReleaseSnapDBs.lean`). Its pre takes `snapDirInvH` too.

Both are trust-boundary axioms over names-only translations. Their contract with the invariant is
implicit: a body that realizes them opens `inv snapDirN (snapDirInvK …)` around each file-system step,
and must close it again. So whatever `snapDirInvK` holds, they promise to preserve.

Go at the etcd pin `d60ae05955c4` (`.lake/goose/etcd`): `server/etcdserver/api/snap/db.go:39-98`
(`SaveDBFrom`: `os.CreateTemp(s.dir, "tmp")` at `:42`, `os.Remove` at `:55` and `:63`, `os.Link` at `:62`)
and `snapshotter.go:45-72` (`ReleaseSnapDBs`: `os.Remove(filepath.Join(s.dir, filename))` at `:65`). The
standard library is go1.27.3's: `os/tempfile.go:22-24,48`.

## The changes

All of them are in `Proof/.../api/rafthttp/Net.lean` and `Proof/.../api/snap/Defs.lean`.

1. **`snap.snapDirOwnAt p J h`** is the right at the claim's directory `J` and history `h`.
   `snapDirOwn p` is now `∃ J h, snapDirOwnAt p J h`.
2. **The name-length fact.** `snapDirOwnAt` gains this conjunct:

   `⌜∀ b ∈ .except snapDirNames, ∀ K ⊇ {entries of h below n}, h.valAfter J K b ≠ none → b.length ≤ 255⌝`

   It has the no-directory fact's form: in every crash keeping the committed entries, no claimed name
   that holds something is longer than 255 bytes. It was approved by coordinator-E (#50 7426054433).
3. **The pin.** `snapDirInvK sd γd γk γl γh` now holds the right in this form:

   `∃ J h, snapDirOwnAt … J h ∗ (ghostVar γh ½ (J, h) ∨ snapDirOpen γl)`

   Here `snapDirOpen γl := dghostVar γl DFrac.discard ()` is persistent.
4. **The handles.**
   - `snapDirInvH` (the axioms' handle) is `∃ γk γl γh, inv … ∗ snapDirOpen γl`.
   - `snapDirInvB` is the bare `∃ γk γl γh, inv …`, for the take (`snapDir_takeQ`, which now accepts it).
   - `snapDirPre` is the restart prefix's handle: `inv … ∗ ghostVar γh ½ (J, h) ∗ dghostVar γl (own 1) () ∗
     snapTouchOwn h`.
   - `snapDirKeep` now gives only the bare handle (`snapDirKeep_handle`).
5. **Producers.**
   - `snapDir_init` (first start) allocates the invariant already open: it allocates `γl`, discards it at
     once, and sets the arm to `snapDirOpen`. It gives `snapDirKeep ∗ snapDirInvH`.
   - `snapDir_crash.law` (proved, `SnapDirCrash.lean`) allocates the next generation's invariant pinned:
     fresh `γl'`, `γh'`, with one half of `γh'` in the arm and the other half plus `γl'`'s whole token in
     `snapDirPre`.
   - `snapDirPre_open` (`Net.lean`) persists `γl`'s token, opens the invariant, sets the arm to
     `snapDirOpen` (dropping both halves of `γh`) and gives `snapDirInvH`.
   - `snapDirOpen_excl`: `snapDirOpen γl ∗ dghostVar γl (own 1) () ⊢ False`.

What the axioms' callers see:
- The pre is stronger: a caller must hold the open witness.
- What the axioms promise to preserve is larger: the arm, and the name-length fact.
- The axiom texts did not change.

## Question 1: can a holder of `snapDirInvH` observe or rely on a pinned or lent claim?

### Attack 1a: call an axiom while a restart's prefix holds the pin

The goal is a model where `SaveDBFrom` or `ReleaseSnapDBs` runs concurrently with a pinned prefix of the
same invariant. The prefix's steps rely on the history being `h` from one opening to the next
(`snapPin_open`, `SnapDirSteps.lean`). A concurrent unlink or `CreateTemp` by an axiom would make that
reliance false.

**Fails.** For the same invariant, the axiom's `snapDirOpen γl` and the prefix's `dghostVar γl (own 1)`
are exclusive (`snapDirOpen_excl`, proved from `dghostVar_valid_2`). The two are bound to the same `γl`,
inside one existential with the `inv`. A different invariant on the same directory cannot exist either:
every live invariant holds `osNames J (.except snapDirNames) (DFrac.own 1) h` in the same generation's
file-system ghost state, and two such claims contradict `NamesCoh.disj`.

The old generation's invariant does survive a crash as an Iris assertion, at `hG := ⟨G, atC L⟩`. But an
axiom instance at that `hG` is a WP of the old generation, and no thread of the new one can use it.
Nothing produces `snapDirOpen γl'` for a pinned `γl'` except `snapDirPre_open`, which consumes the
token. I searched every module that mentions `snapDirPre`:
- the only producer of `snapDirPre` is `snapDir_crash.law` (proved);
- `NewServerDistCanonical.lean`'s `srvCrashImageRest` is a draft definition, which no axiom asserts;
- the interim axiom `bootstrap.wp_proofRestart` takes `snapDirPre ∨ snapDirInvH` and returns
  `snapDirInvH`, which its body realizes by running the prefix (`bootstrapSnapshot`'s `TouchDirAll` and
  `RemoveMatchFile`s) and then `snapDirPre_open`.

In Go the exclusion is real. After a crash the restarted process runs `bootstrapSnapshot` before
`NewServer` starts rafthttp, whose snapshot handler is `SaveDBFrom`'s only caller, and before the apply
loop, whose `storage.Release` is `ReleaseSnapDBs`'s only caller. No `SaveDBFrom` or `ReleaseSnapDBs`
runs during a crash restart's prefix.

### Attack 1b: an axiom opens the invariant on the pin arm and concludes a false history equality

Two routes were considered:
- An axiom's body opens the invariant, finds the arm `ghostVar γh ½ (J, h)`, and uses agreement to
  derive `h = h₀` for a stale `h₀`.
- The arm forces the axiom to close at an old `(J, h)` it cannot match, so that its spec is unrealizable.

**Fails both ways.**
- **No agreement is available.** The axioms hold no `ghostVar γh` half. `snapDirInvH` carries only the
  persistent `snapDirOpen γl`, so there is nothing to agree with, and the arm tells its opener nothing
  about `h`. Only `snapPin_open`/`snapDirPre_pin` use agreement, and they are proved lemmas over
  `snapDirPre`, which needs `γl`'s whole token.
- **The arm is never stuck.** A holder of `snapDirOpen γl` can always close the invariant with the right
  disjunct at whatever `(J, h')` the step leaves. So a body that realizes the axioms exists whatever the
  arm is, and the arm adds no proof obligation the Go body cannot meet. In reachable states the arm is
  `snapDirOpen` whenever the witness exists: `snapDir_init` sets it, and `snapDirPre_open` switches it
  in the same update that persists the token.
- **A pin cannot be faked.** Faking one would mean changing `h` while keeping the ghost variable at the
  old value. The ghost variable in the arm is tied to the same `(J, h)` as `snapDirOwnAt`, and changing
  it takes both halves (`ghostVar_update_halves`). The bare take (`snapDir_takeQ`) steps only
  `snapDirBody`, never the claim, and closes the arm as it found it.

### Attack 1c: use `snapDirOpen`'s persistence to get openers concurrent with a pinned prefix

`snapDirOpen` is persistent. A stopped generation's handlers therefore keep it after a graceful stop,
and so can the next generation. Could that yield a pin and an opener at once?

**Fails for the pin.** A pin needs `dghostVar γl (own 1)`. Once `γl` is discarded, no update returns to
`own 1`: `DFrac.discard` is final. A new `γl'` is allocated only by the crash law, for a fresh invariant.
So no graceful route can make a `snapDirPre` on an invariant that already has openers.

The graceful route's own concurrency is real in Go: the stopped generation's handlers run until the
restart driver's drain. That route is not covered by these axioms. It is the separate named `?` law
`bootstrapSnapDirCleanOpen.spec`, over the open handle, which this branch keeps unproved on purpose
(its header gives the reason).

### Attack 1d: a lent claim (`snapPin_open`, `snapPin_shares`)

- `snapPin_open` takes `osNames … (own 1) h` out of the invariant only inside one atomic step
  (`wp_snapPin_step`, `wp_atomic` with mask `⊤ \ snapDirN`), and closes it again in that step. No other
  opener can observe the gap.
- `snapPin_shares` permanently moves half of the invariant's `osPathS` and `osCallPerm` fractions to the
  prefix. The axioms' bodies need only a positive fraction of each, and the half left inside always is
  one.
- The fractions held outside give no write on a claimed name, since that needs `osNames`, which never
  leaves the invariant across a step. A directory operation (`mkdir`) needs the whole call permission,
  which was never whole (`snapdirown-nodir.md`, A1.2). Spreading the fractions only restricts.

**No lent claim is visible to an axiom holder.**

### Observation: `γh = γl` in `snapDir_init`

`snapDir_init` allocates the invariant as `snapDirInvK sd γd γk γl γl`, reusing `γl` as the pin's name.
`ghostVar` is `own γ (Frac.mk …)` and `dghostVar` is `own γ (DFracAgree.mk …)`, two different
cameras, so the two uses of the name do not interact. No one ever owns `ghostVar γl` there: the arm is
`snapDirOpen` from the start.

Even if an unrelated `ghostVar_alloc` happened to return that name in the Frac camera, a proof cannot
choose the name, and the owner could at most put a pin arm back. Openers that hold `snapDirOpen` can
always switch it back to the open arm, and the take preserves it. Not exploitable. A distinct name for
`γh` would read more clearly (cosmetic, not a finding).

## Question 2: does the name-length fact hold of Go's bodies, and can it yield a false conclusion?

### The bodies keep it

The claim is every name of `member/snap` except `db` and `<16 hex>.snap.db` (`snapDirNames`).

- **`SaveDBFrom`** creates one claimed name, `os.CreateTemp(s.dir, "tmp")`'s.
  - That name is `prefix + nextRandom() + suffix`, where `nextRandom()` is
    `strconv.FormatUint(uint64(uint32(runtime_rand())), 10)`, at most 10 digits (`os/tempfile.go:22-24,48`).
  - Retries on `EEXIST` draw another such name, so every claimed name it writes is `tmp` followed by 1
    to 10 digits: at most 13 bytes.
  - Its other steps on the claim are unlinks of that name (`db.go:55,63`).
  - `os.Link` (`:62`) writes the canonical name, which is outside the claim (24 bytes in any case).
- **`ReleaseSnapDBs`** only removes (`snapshotter.go:65`).

A body's new entries are logged above the old committed bound `n`, so the same `n` works after the
call:
- for a `K` that keeps a new create, the name it adds has at most 13 bytes;
- for a `K` that drops it, or keeps an unlink, the name reads as before or as absent;
- by the old fact, every other name has at most 255 bytes.

This is `shortAt_log_remove`/`shortAt_log`'s argument in `SnapDirSteps.lean`, applied to the axioms'
steps. A crash that reverts an uncommitted removal brings back a name that the old fact already covered.

### Measured on the stock-ext4 configuration

Test: `pin/pin_test.go` in the scratch module of `snapdirown-nodir` (a copy of `examples/go.mod` with
the fork at `d60ae05955c4`). The source is in the appendix. It was run with go1.27.3 on an image made by
`fs-config/mkfs-mount.sh`, and `check.sh` reported "is C" (kernel 7.0.0-38-generic, ext4 defaults).

```
=== RUN   TestClaimNamesShort
    pin_test.go:125: mid-copy: 50 claim names, longest 13 bytes; after: []
--- PASS: TestClaimNamesShort (5.00s)
=== RUN   TestNameMaxC
    pin_test.go:153: 255: created; 256: true; CreateTemp(250-byte prefix): ENAMETOOLONG=true
--- PASS: TestNameMaxC (0.05s)
=== RUN   TestLongNameAttack
--- PASS: TestLongNameAttack (0.85s)
PASS
ok  	axrevf1/pin	5.921s
```

| test | what it shows |
|---|---|
| `TestClaimNamesShort` | 50 concurrent `SaveDBFrom`s on 10 indices were held mid-copy by a gated reader, half of which then fail. Every claimed name is `tmp<1-10 digits>`, the longest 13 bytes, with no leftover after the saves. 200 sequential saves and a `ReleaseSnapDBs(150)` then keep the same property after each call. |
| `TestNameMaxC` | In the snapshot directory on the stock-ext4 configuration, a 255-byte name is created and a 256-byte one is refused with `ENAMETOOLONG`, as is `CreateTemp` with a 250-byte prefix. No longer name can exist there, whatever program writes. This matches `TestNoIoErrNameTooLong` (`examples/osfs/semantics/premise_no_io_err.go` (renamed 2026-12-05: `examples/osfs/semantics/assumption_no_io_err.go`)). |
| `TestLongNameAttack` | The attack shape "save, release, list, panic on a name over 255 bytes" does not panic. |

### Can the fact yield a false Go-level conclusion?

**Not found.**
- The fact is pure, about the history `h` of a ghost claim held at `own 1` inside the invariant. It is
  per execution: it is not an entailment from persistent cells about an opaque function of a pointer,
  so the `crossWorld` shape does not apply.
- What a client can derive from it is that every claimed name holding something has at most 255 bytes.
  The derivation goes through the proved `snapPin_cur` (pinned) or by opening the sealed invariant,
  which `etc/import-all.txt` gates. That is true of the stock-ext4 configuration for any program, and for etcd's own writes (13
  bytes and `.touch`) by a wide margin.
- Its one use is to fit `RemoveMatchFile`'s `filepath.Join(sd, name)` within `filepath.Join.spec`'s
  bound. That consequence is true in Go: `Join` of such names does not panic in any case.
- The fact gives the axioms' posts nothing new: neither post mentions the claim, and both return only
  the handle's persistent invariant, which the caller already had.

## Question 3: a counterexample program

None was found. Candidates tried, each with why no triple exists:

1. **A concurrent cleanup and save.** A program would run `SaveDBFrom` (or `ReleaseSnapDBs`)
   concurrently with `TouchDirAll` and `RemoveMatchFile` on `member/snap`, then check that a canonical
   file or a `tmp*` file is where the prefix's pinned history says it is. In Go, `RemoveMatchFile`'s
   `tmp` matcher can delete an in-flight `SaveDBFrom`'s temporary file, which then fails or panics
   later. A triple would need both `snapDirPre` (for the pinned clean, `bootstrapSnapDirClean.spec`) and
   `snapDirInvH` (for the axiom) on one invariant. That is `False` by `snapDirOpen_excl` (1a). With two
   invariants, the claims conflict. With only the open handle, the clean is not the proved spec but the
   graceful `?` law. **No triple.**
2. **A pin used by an axiom holder** to derive a stale history and skip a check. The axiom holder has no
   half to agree with (1b). **No triple.**
3. **A long claimed name.** A program would make a name over 255 bytes in `member/snap`, then call
   `ReleaseSnapDBs` or a prefix, whose model would wrongly assume the name is short. Go refuses the name
   on the stock-ext4 configuration (`ENAMETOOLONG`), and no Go panic follows from a long name in any case. In the logic, creating it
   needs the claim at `own 1` (the invariant's), and the fact itself forbids closing over it. **No
   triple, and no panic.**
4. **Recovering a pin after opening**, to block the axioms. `DFrac.discard` cannot return to `own 1`,
   and an open-witness holder can always close the invariant with the open arm (1b, 1c). **No triple.**

## Docstrings

The axioms' texts are unchanged and remain accurate about Go: the line numbers `db.go:42,55,62,63` and
`snapshotter.go:65` are right at `d60ae05`. They do not yet mention what the branch adds to the
invariant they preserve. Suggested sentences (not applied):

- **`SaveDBFrom.wp_proof`** (after the F1 sentence):

  > (F1 option 2, 2026-12-04) The claim's name-length fact (every name of it holding something, in any
  > crash keeping its committed entries, is at most 255 bytes) holds after the call as before: the one
  > claimed name the body creates is `os.CreateTemp`'s `tmp` and at most 10 decimal digits
  > (`os/tempfile.go:22-24`), at most 13 bytes. The handle carries the prefix's end (`snapDirOpen`), so
  > the body never meets the invariant pinned, and it closes the invariant at its step's history with the
  > open arm (`notes/axiom-review/snapdir-pin.md`).

- **`ReleaseSnapDBs`'s spec**, in the non-canonical bullet:

  > A removal also keeps the claim's name-length fact, and the handle's `snapDirOpen` means the
  > invariant is never pinned during the call (`notes/axiom-review/snapdir-pin.md`).

## Verdict

**Survives** (no counterexample).

- The pin is invisible to the two axioms. Their handle carries `snapDirOpen γl`, which excludes the pin
  token (`snapDirOpen_excl`). They hold no `ghostVar` half to draw agreement from. They can always close
  the invariant with the open arm.
- `snapDirOpen`'s persistence cannot recreate a pin, since a discarded fraction never returns to `own 1`.
  The graceful route, where openers do run concurrently in Go, is the separate `?` law
  `bootstrapSnapDirCleanOpen.spec`, outside these axioms.
- The name-length fact holds of the bodies: only `tmp` plus at most 10 digits is created (measured on
  the stock-ext4 configuration: 13 bytes at most). It is true of the real directory for any program, since the stock-ext4 configuration refuses names over 255
  bytes. It is per execution, and no false Go conclusion follows from it.
- Not tried: a Lean counterexample (no attack reached a triple), and building the branch (not allowed
  in this task).
- Not updated, because the task commits this file only: `notes/audit.md`'s rows for the two axioms and
  the index row in `notes/axiom-review/README.md`.

## Appendix: the Go test (`pin/pin_test.go`)

```go
// Package pin checks, on the real etcd fork at the pin (d60ae05) and the target file-system
// the stock-ext4 configuration, the Go facts the review of the snapshot directory's history pin and name-length
// fact (snapdir-pin, 2026-12-04) rests on.
//
// AXREV_DIR names a directory on the stock-ext4 configuration (default: t.TempDir()).
package pin

import (
	"bytes"
	"errors"
	"io"
	"os"
	"path/filepath"
	"regexp"
	"strings"
	"sync"
	"syscall"
	"testing"

	"go.etcd.io/etcd/client/pkg/v3/fileutil"
	"go.etcd.io/etcd/server/v3/etcdserver/api/snap"
	"go.etcd.io/raft/v3/raftpb"
	"go.uber.org/zap"
)

func base(t *testing.T) string {
	if d := os.Getenv("AXREV_DIR"); d != "" {
		p, err := os.MkdirTemp(d, "pin-")
		if err != nil {
			t.Fatal(err)
		}
		return p
	}
	return t.TempDir()
}

func snapDir(t *testing.T) string {
	sd := filepath.Join(base(t), "member", "snap")
	if err := fileutil.TouchDirAll(zap.NewNop(), sd); err != nil {
		t.Fatal(err)
	}
	return sd
}

// canonical is snap.snapDirNames: the backend's db and the <16 hex>.snap.db names.
var canonical = regexp.MustCompile(`^(db|[0-9a-f]{16}\.snap\.db)$`)

// claimNames lists the names of sd outside snapDirNames: the claim's.
func claimNames(t *testing.T, sd string) []string {
	es, err := os.ReadDir(sd)
	if err != nil {
		t.Fatal(err)
	}
	var out []string
	for _, e := range es {
		if !canonical.MatchString(e.Name()) {
			out = append(out, e.Name())
		}
	}
	return out
}

// gate is a reader that blocks after its first byte until released, so that SaveDBFrom's
// temporary file can be observed while it exists; then it fails or ends.
type gate struct {
	sent    bool
	started chan struct{}
	release chan struct{}
	fail    bool
}

func (g *gate) Read(p []byte) (int, error) {
	if !g.sent {
		g.sent = true
		p[0] = 'x'
		close(g.started)
		return 1, nil
	}
	<-g.release
	if g.fail {
		return 0, errors.New("reader failed")
	}
	return 0, io.EOF
}

// TestClaimNamesShort: every name SaveDBFrom (completing, failing, concurrent) and ReleaseSnapDBs
// leave in, or show in, the claim is `tmp` plus at most 10 decimal digits (<= 13 bytes).
func TestClaimNamesShort(t *testing.T) {
	sd := snapDir(t)
	ss := snap.New(zap.NewNop(), sd)
	tmpName := regexp.MustCompile(`^tmp[0-9]{1,10}$`)
	maxLen := 0
	check := func(when string) {
		for _, n := range claimNames(t, sd) {
			if !tmpName.MatchString(n) {
				t.Fatalf("%s: claim name %q is not tmp<decimal>", when, n)
			}
			if len(n) > maxLen {
				maxLen = len(n)
			}
		}
	}
	// observed while the temporary files exist: 50 saves held mid-copy at once
	var gs []*gate
	var wg sync.WaitGroup
	for i := 0; i < 50; i++ {
		g := &gate{started: make(chan struct{}), release: make(chan struct{}), fail: i%2 == 0}
		gs = append(gs, g)
		wg.Add(1)
		go func(id uint64) {
			defer wg.Done()
			ss.SaveDBFrom(g, id)
		}(uint64(i % 10))
	}
	for _, g := range gs {
		<-g.started
	}
	n := len(claimNames(t, sd))
	check("mid-copy")
	for _, g := range gs {
		close(g.release)
	}
	wg.Wait()
	check("after saves")
	t.Logf("mid-copy: %d claim names, longest %d bytes; after: %v", n, maxLen, claimNames(t, sd))
	for i := uint64(0); i < 200; i++ {
		if _, err := ss.SaveDBFrom(bytes.NewReader([]byte("snapshot")), i); err != nil {
			t.Fatal(err)
		}
		check("after sequential save")
	}
	if err := ss.ReleaseSnapDBs(&raftpb.Snapshot{Metadata: &raftpb.SnapshotMetadata{Index: ptr(uint64(150))}}); err != nil {
		t.Fatal(err)
	}
	check("after release")
	if maxLen > 13 {
		t.Fatalf("longest claim name %d bytes", maxLen)
	}
}

// TestNameMaxC: on the stock-ext4 configuration a name of 255 bytes is created, one of 256 is refused (ENAMETOOLONG), in the
// snapshot directory itself; also through os.CreateTemp with a long prefix.
func TestNameMaxC(t *testing.T) {
	sd := snapDir(t)
	if err := os.WriteFile(filepath.Join(sd, strings.Repeat("a", 255)), nil, 0o600); err != nil {
		t.Fatalf("255: %v", err)
	}
	err := os.WriteFile(filepath.Join(sd, strings.Repeat("a", 256)), nil, 0o600)
	if !errors.Is(err, syscall.ENAMETOOLONG) {
		t.Fatalf("256: %v", err)
	}
	_, err2 := os.CreateTemp(sd, strings.Repeat("t", 250))
	t.Logf("255: created; 256: %v; CreateTemp(250-byte prefix): ENAMETOOLONG=%v", errors.Is(err, syscall.ENAMETOOLONG), errors.Is(err2, syscall.ENAMETOOLONG))
}

// TestLongNameAttack: the attack program's shape, "save, release, list the directory, panic on a
// name over 255 bytes", never panics.
func TestLongNameAttack(t *testing.T) {
	sd := snapDir(t)
	ss := snap.New(zap.NewNop(), sd)
	for i := uint64(0); i < 20; i++ {
		ss.SaveDBFrom(bytes.NewReader([]byte("s")), i)
	}
	ss.ReleaseSnapDBs(&raftpb.Snapshot{Metadata: &raftpb.SnapshotMetadata{Index: ptr(uint64(10))}})
	es, err := os.ReadDir(sd)
	if err != nil {
		t.Fatal(err)
	}
	for _, e := range es {
		if len(e.Name()) > 255 {
			panic("a name over 255 bytes")
		}
	}
}

func ptr[T any](v T) *T { return &v }
```
