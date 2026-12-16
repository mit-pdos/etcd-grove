# #94 pinP (helper iow): `io.Pipe`'s `Write` error, the true disjunction (2026-12-16, zeldovich-proving-2)

coordinator-E's ruling #94 7760013850: the `io.Pipe` rows `dyn io.Pipe.wp_proof .Error/.Is/.Unwrap`
(`etc/pin-baseline.txt`) clear only by a true statement of the errors `(*PipeWriter).Write` returns,
not by "every returned error is `ErrClosedPipe`" (helper e2's proposal, `pinP-e2.md`), which is false
of Go. Go sources: `io/pipe.go`, identical in go1.26.11 (Perennial's translation) and go1.27.3.

Nothing found false in the axioms as they stood: the old post (`errStrOk`, with the reader end closed
only by `Close`) was true for every use the model admitted (`pipe-write-errstr.md`); what was missing
is the general statement, which the old one is the `R`-empty case of.

| axiom | rows | outcome |
|---|---|---|
| `io.Pipe.wp_proof` | `dyn .Error`, `dyn .Is`, `dyn .Unwrap` | restated (still an axiom, about the translated body under `[io.Assumptions]`): the writer's `Write` error is `pipeWriteErr R`, the post names no method of it |
| `io.PipeWriter.CloseWithError.wp_proof` | none | unchanged |

## Where the rows came from

Targeted `etc/PinCheck.lean` on `Proof.io.Pipe` before the change: `.Error` via `fmt.stringMethodSpec`
(`io.writerOk`'s clause `fmtErrorOkOrNil err`), `.Is`/`.Unwrap` via `errors.errorWalkNode`
(`http.errStrOk`'s `errTreeOk`, the error predicate `E`), both over the existential type of `err`.

## Go (`io/pipe.go`)

- every error path of `pipe.write` (`:76-96`) returns `p.writeCloseError()` (`:79`, `:92`);
- `writeCloseError` (`:117-123`): `rerr` if `werr == nil && rerr != nil` (`:119-120`), else `ErrClosedPipe` (`:122`);
- `rerr` is the reader's first close error (`onceError.Store`, `:21-28`), stored by `closeRead` (`:67-74`), a nil
  error stored as `ErrClosedPipe` (`:68-70`); the reader's `CloseWithError(err)` is `closeRead(err)` (`:148-150`),
  its `Close` is `CloseWithError(nil)` (`:139-141`);
- `ErrClosedPipe` is `errors.New("io: read/write on closed pipe")` (`:36`), an `*errors.errorString`.

So a non-nil `Write` error is the value of `io.ErrClosedPipe`, or an `e != nil` that the reader end was
closed with (its type whatever the reader passed).

## The restated text (`Spec/io/Pipe.lean`, `Proof/io/Defs.lean`)

```lean
abbrev io.Pipe.spec : Prop :=
  ∀ (Φ : List w8 → Prop) (T : IProp GF) (R : GoInterface → Prop),
  {{ (True : IProp GF) }}
    (App (Val (@! _root_.Perennial.io.Pipe)) (Val #()))
  {{ (pr pw : Loc), RET (PairV #pr #pw);
      io.writerOkErr ⟨go.GoType.PointerType _root_.Perennial.io.PipeWriter.ty, #pw⟩
        (io.pipeW pw Φ T) (io.pipeWriteErr R) ∗
      io.pipeW pw Φ T false [] ∗
      (T -∗ backend.readerStreams
          (interface.mkOk (go.GoType.PointerType _root_.Perennial.io.PipeReader.ty) #pr) Φ ∗
        io.rcCloseOk
          (interface.mkOk (go.GoType.PointerType _root_.Perennial.io.PipeReader.ty) #pr) ∗
        io.rcCloseWithErrOk
          (interface.mkOk (go.GoType.PointerType _root_.Perennial.io.PipeReader.ty) #pr) R) }}

-- the non-nil errors of the pipe's `Write`: `:79, 92, 117-122, 67-71`
def pipeWriteErr (R : GoInterface → Prop) (err : GoInterface) : IProp GF :=
  iprop(globalAddr _root_.Perennial.io.ErrClosedPipe ↦□ err ∨ ⌜err ≠ GoInterface.nil ∧ R err⌝)

-- the reader end's `CloseWithError(e)`, for `R e`: `:148-150`, `:67-74` (`return nil`)
def rcCloseWithErrOk (r : GoInterface) (R : GoInterface → Prop) : IProp GF :=
  iprop(∃ ri : GoInterfaceOk, ⌜r = GoInterface.ok ri⌝ ∗
    □ ∀ e : GoInterface, {{ ⌜R e⌝ }}
      (App (Val #(methods ri.ty go!"CloseWithError" ri.v)) (Val #e))
      {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ }})

-- `io.writerOk w Wr E` without its clause `fmtErrorOkOrNil err`
def writerOkErr (w : GoInterfaceOk) (Wr : Bool → List w8 → IProp GF)
    (E : GoInterface → IProp GF) : IProp GF := ...
```

`R` is the reader end's admissible close errors, chosen by whoever makes the pipe: the "premise the
callers discharge" of the ruling, carried in the pipe's contracts (the reader's `CloseWithError` is
given only for `R` errors, and a `Write` returns only those or `ErrClosedPipe`). The writer's contract
claims nothing of the error's methods (`writerOkErr`), since in the `R` branch its type is the
reader's choice.

Lemmas (theorems, `Proof/io/Defs.lean`):
- `io.writerOkErr_writerOk`: `writerOkErr w Wr E ∗ □ (∀ e, E e -∗ fmtErrorOk e ∗ E' e) ⊢ io.writerOk w Wr E'`;
- `io.pipeWriteErr_ok`: `isPkgInit io ⊢ □ ∀ e, pipeWriteErr (fun _ => False) e -∗ fmtErrorOk e ∗ http.errStrOk e`
  (io's package fact `errors.newVar ErrClosedPipe …`, `errorString_fmtErrorOk`, `errorString_errStrOk`).

## Callers

One: `newSnapshotReaderCloser.wp_proof` (`Proof/go_etcd_io/etcd/server/v3/etcdserver/`). Its reader is
returned to `createMergedSnapshotMessage`, which hands it to `snap.NewMessage` as an `io.ReadCloser`;
nothing in etcd closes it other than through `Close` (`rcCloseOk`: the message's `CloseWithError` and the
exact reader's `Close` call `Close`). So it takes `R := fun _ => False`, and rebuilds the old
`io.writerOk … http.errStrOk` that `backend.snapshot.WriteTo` takes from the two lemmas; it drops the new
`rcCloseWithErrOk`. Its spec is unchanged; no Link, no top-level statement changes. The type of the error
is then fixed (`*errors.errorString`) only at the caller, in theorems, where no row is.

`examples/axiomcx/pipewriteerr`: the package comment and the last test's comment now say that test is
`pipeWriteErr`'s second disjunct (PASS, go1.27.3).

## For the lead

- Ledger entry: `/shared/tmp/ps2/pinP/pinP-iow/ledger.md` (proposed, for E).
- `etc/tcb-baseline.txt` and `etc/tcb-collections/etcd-all-single-process.txt`: `io.Pipe.wp_proof`'s
  fingerprint moves (statement changed; the name is unchanged, no rename).
- `etc/pin-baseline.txt`: the three `dyn io.Pipe.wp_proof` lines go (`--check --update`).
