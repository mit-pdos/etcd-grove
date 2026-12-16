# pinE helper "pipe": `io.Pipe` parametric in the reader's error predicate (#94, 2026-12-16)

Branch `p2-pinE-pipe/2026-12-16` off `p2-pinE` `ec34ec89def`. Ledger entry: the lead appends it
(`/shared/tmp/ps2/pinE/pipe/ledger.md`).

## Why

9bcc8b31a9d gave the opaque `backend.readerStreams r Φ E` its error predicate `E` (default `http.errStrOk`), so that
`io.MultiReader` passes its reader's errors on under the caller's `E` (coordinator-E's ruling (4a), 7777268758). That
cleared MultiReader's rows but made `io.Pipe`'s post visibly claim `readerStreams pr Φ http.errStrOk`: the axiom
claimed `.Error`/`.Is`/`.Unwrap` of every error the pipe's reader returns (rows `dyn io.Pipe.wp_proof
.Error/.Is/.Unwrap`). The claim was true but a pass-through: the pipe returns its own two errors or what the writer
closed with, of which `CloseWithError`'s premise asked `errStrOk`.

## Go evidence (go1.27.3 `src/io/pipe.go`)

Every return of `(*PipeReader).Read` (`:133-135` -> `pipe.read`, `:50-65`):
- `:61` `return nr, nil`;
- `:53`, `:63` `return 0, p.readCloseError()`; `readCloseError` (`:108-114`): `werr` if `rerr == nil && werr != nil`
  (`:110-111`), else `ErrClosedPipe` (`:113`; `errors.New(...)`, `:36`).
- `werr` is stored only by `closeWrite` (`:98-105`, from `(*PipeWriter).CloseWithError`, `:176-178`, and `Close`,
  `:166-168`): the argument, or `EOF` if it is nil (`:99-101`).

So a reader error is `io.EOF`'s value, `io.ErrClosedPipe`'s value, or a non-nil `CloseWithError` argument.

## Changes

- `io.pipeW pw Φ E T c bs` (`Proof/io/Defs.lean`): new parameter `E` (opaque).
- `io.Pipe.spec` (`Spec/io/Pipe.lean`): `∀ E`, premises `□ (∀ e, globalAddr io.EOF ↦□ e -∗ E e)` and
  `□ (∀ e, globalAddr io.ErrClosedPipe ↦□ e -∗ E e)`; post `readerStreams pr Φ E`, `pipeW pw Φ E T`.
- `io.PipeWriter.CloseWithError.spec`: `∀ E`, takes `⌜err = nil⌝ ∨ □ E err` (was `http.errStrOk err`).
- `io.pipeOwnErrs_errStrOk` (new lemma, proved from `io`'s package facts `errors.newVar EOF/ErrClosedPipe`):
  `errStrOk` meets the two premises.
- Caller `Proof/go_etcd_io/etcd/server/v3/etcdserver/newSnapshotReaderCloser.lean`: `E := http.errStrOk`; its spec and
  the `Link` unchanged. Both axioms stay axioms (`io.Pipe.wp_proof`, `io.PipeWriter.CloseWithError.wp_proof`); no
  axiom, `sorry` or top-level statement added or changed.

## Measured (pinone)

`io.Pipe.wp_proof`, `io.PipeWriter.CloseWithError.wp_proof`, `io.MultiReader.wp_proof`: no `dyn`/unpinned
`dyn-typed` finding.
