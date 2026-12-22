# bcrypt's axioms were refutable by reassigning its error variables (found and fixed 2026-12-21)

A bug of our specs, not of Go or etcd (#101 7932950087, approved 7932979271).

**The hole.** `bcrypt.ErrPasswordTooLong` and `bcrypt.ErrMismatchedHashAndPassword` are exported variables, which any
program may assign, and the package's fact (`isPkgInit`) was `True`. So the premises of
`bcrypt.GenerateFromPassword.implOk` held in a program that had set the first to `nil`, where its claim, an error
for every password over 72 bytes, is false:

    bcrypt.ErrPasswordTooLong = nil
    _, err := bcrypt.GenerateFromPassword(make([]byte, 73), 4)
    if err == nil { panic("an error iff len > 72 or cost > 31") }   // panics in Go

This program had a no-panic proof on `lean` (goose-translated, no `sorry`, by the axiom's reviewer). The same held
of `CompareHashAndPassword` with `ErrMismatchedHashAndPassword = nil` as soon as its spec said when it accepts:

    h, _ := bcrypt.GenerateFromPassword([]byte("w-pw2"), 4)
    bcrypt.ErrMismatchedHashAndPassword = nil
    if bcrypt.CompareHashAndPassword(h, []byte("w-pw1")) == nil { panic("w-pw1 is refused") }   // panics in Go

Both run in `examples/premisefix/bcryptkey` (`TestReassignedVariables`). No non-test Go in the translated projects'
sources assigns these variables, so no etcd theorem is known to have been wrong.

**The fix.** The package fact is `bcryptInit` (`Proof/go_etcd_io/etcd/server/v3/auth/Base.lean`): both variables hold
their `errors.New` errors, read-only for good (`errorsNewVar`), proved by the generated initializer. Such a
program's store has no proof any more. A failing `crypto/rand.Reader` broke `GenerateFromPassword`'s claim the same
way: `isPkgInit crypto/rand`, which pins the default reader, is now its premise.

**The pattern to look for.** An axiom about a function that returns an exported package variable needs the
variable pinned, with its value, by the package's fact; `isPkgInit` with a fact `True` says nothing. `↦□` without the
value is not enough: a program can store `nil` before the variable is made read-only.
