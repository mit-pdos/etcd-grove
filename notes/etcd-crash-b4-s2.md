# B4 stage S2: `Unsaved`'s completeness and `bootLen ≤ σ.commit` (agent B4-S2, 2026-12-04)

Off `etcd-crash-b4/2026-12-04` @ 7c267dfb28; Go at `d60ae0595`. Design: `notes/etcd-crash-b4.md` §2, §3.3, §5 S2.

## 1. `wal.Unsaved.spec` completeness: not added (hard stop)

`Unsaved` is proved (`Proof/.../storage/wal/Unsaved.lean`, linked as `wal.wp_Unsaved`). But "a blank WAL
gives `(true, nil)`" is **false in Lean at the spec's precondition**, for two reasons:
- **I/O errors.** Every read's callee spec may fail (`readWALNames.spec`'s error arm; the decoder's `IoE` arm),
  as the extension allows without `NoIoErr` (`premise_no_io_err.go`). Completeness needs `NoIoErr` in the pre
  and error-free specs of the whole read path. None of them exist: `NoIoErrSpecs.lean` has no pread, open or
  readdir step, and nothing above it (`os`, `fileutil`, `bufio`, `readWALNames`, `openWALFiles`, a decoder at
  `IoE = False`). No WAL read has completeness today (`WAL.ReadAll.spec` has an arbitrary error arm either).
  That is 3-5 sessions: class (a), but a stage of its own.
- **The torn first `Save`, in the model.** W1 leaves bytes 8-9 of a frame (the `Type` field) out of its
  as-of-one-moment claim (`storage/wal/W1.lean`, "`W1Bytes`"), so a torn first `Save` can decode a record of
  type 0 with a valid CRC. `Unsaved` returns `(false, nil)` on it after entries, or an error
  ("unexpected block type 0") before them. `unsaved_blank`'s header says as much ("a `Type`-0 head ... which
  `Unsaved` never reaches"). So even with `NoIoErr`, completeness holds only on a **non-torn** blank WAL. That is
  what S3-S5 need: inside `NewServer` no `Save` runs, and S1's `walAreaBlankA` is non-torn. The torn case (S6's
  P6 split) cannot get `(true, nil)` from the spec: it has to follow `Unsaved`'s keep arm or state a narrower
  W1 (one that covers the type bytes on a zeroed frame).

Then the post gains `blank ∧ ¬ torn → b = true ∧ err = nil`, with `NoIoErr` in the pre (ledger line first).

**Go (the watch item): no new finding.** The decoder (`decoder.go` `decodeRecord`) reads a torn frame as
`io.ErrUnexpectedEOF` (plain, or wrapped by `%w`, which `errors.Is` sees) whenever a 512-byte chunk of the frame
is all zero (`isTornEntry`), and the preallocated tail is zero, so a torn first `Save` gives `(true, nil)`. The
type bytes cannot tear on their own in Go: frames are 8-byte aligned, so bytes 8-15 lie in one sector. One case
remains: a tear *inside* a sector (written bytes, then zeros, with no all-zero chunk) gives a CRC or protobuf
error. Then `Unsaved` returns an error, `bootstrap` keeps the WAL, and the restart's `ReadAll` fails on the same
frame: the member does not start. That is the outcome already recorded in
`nonissues/etcd-wal-torn-tail-mid-sector.md` (constructed image, not captured). `Unsaved` adds no new symptom.
I added a paragraph saying so to that file. A transient read error in `Unsaved` keeps a blank WAL
(`bootstrap.go:89-91`), the pre-fix path. `NoIoErr`, an approved premise, excludes it; not filed.

## 2. `bootLen ≤ σ.commit` for saved histories

**Proved, the pure half** (`Proof/.../storage/wal/SavedCommit.lean`, defs tier, used by nothing yet):
`walSavesBoot b H` (every state record's commit is at least `b`) and `walHasState H` (H has a state record) give
`b ≤ (walLastHS H).Commit'` (`walLastHS_savesBoot`), hence `b ≤ σ.commit` for every `walReadAllOk` read
(`walReadAllOk_savesBoot`); `walBlank_not_hasState` makes S6's split exclusive. Case (D) (a snapshot record, no
state record) is `¬ walHasState` and not blank, which is D2's case and not this one.

**Not written: the law that the server's histories satisfy `walSavesBoot bootLen`.** This is a design step that
is false in Lean as placed. The design (§3.3) puts it in raft's API ("`StartNode`'s first `HardState` commits the
boot entries, and the commit is monotone"). Over raft's API, every form (on `raftState`, on `readyGot`'s hard
state) is unprovable, and probably false. Raft's in-memory commit covers the boot log only in **traced**
clusters (`ownLogGhost_boot`: `γ.reTrace ≠ none → |reBoot| ≤ commit`; #33 parity B1: "a bootstrapped node starts
at commit 0"). `NewRawNode.restartSpec` also allows a restart at stored commit 0 with `bootLen ≤ σ.last`. So an
untraced node can save a non-empty hard state below `bootLen`. It holds of etcd's members only because the server
starts them with `StartNode` (in-memory commit `= bootLen`) or restarts them at `bootLen ≤ σ.commit` (G13). Two
routes, both outside S2's files:
- (R-a) **server side:** add a row `⌜walSavesBoot γ.cl.bootLen Hs⌝` to the WAL keep, beside
  `walDanglingValid` (`InvWalCrash.lean`), carried into `srvCrashImageAt`. Prove it at each `Save` from a node
  fact "the hard state is empty or at least `bootLen`".
- (R-b) **raft side:** a per-node commit floor in the node ghost (`StartNode`: `bootLen`; `RestartNode`:
  `σ.rcommit`; kept by `commitTo`), exposed on `readyGot`'s hard state. R-a's row follows from it.
Coordinator's call. It is needed only at S6.

Build: fk-lean1, `--pin 8ca9`, target `Proof.go_etcd_io.etcd.server.v3.storage.wal.SavedCommit` : commit 2249175f08, exit 0, no sorry.

## Coordinator decisions (etcd-grove-03, 2026-12-04)
- **Hard stop 1 (`Unsaved` completeness):** deferred. B4's route goes through the widened `bootstrap.wp_proof_dist`, whose post already covers the blank-WAL path, so S3-S5 don't need it. It's an obligation of #85's proof of `bootstrap` from code (needs `NoIoErr` and error-free read specs); told the #85 lead.
- **Hard stop 2 (`bootLen ≤ σ.commit`):** route **(R-a)**, a `walSavesBoot γ.cl.bootLen Hs` row in the server's WAL keep beside `walDanglingValid`, carried into `srvCrashImageAt`, using this branch's `walReadAllOk_savesBoot`. Not raft ghost state (R-b). Needed at S6 only.
