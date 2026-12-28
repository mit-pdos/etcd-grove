# The hard condition with etcd's main: main's flag values (2026-12-28)

Coordinator-E's condition (#102, comment 8041764471; `README.md`, "OPEN OBLIGATION"; `notes/real-startup-plan.md`, section 14): before a
top-level theorem runs etcd's main over the ten axioms that take `startCell` of `rafthttp.ConnReadTimeout` and `ConnWriteTimeout`, settle
mechanically that none of their six functions can load either variable through one of main's flag values (`(*flag.durationValue).String`,
through `fmt`) or store one through it (`(*flag.durationValue).Set`).

**Result: met, for the program of examples/etcd and examples/k8s with etcd's main, at the pins of `examples/go.mod` (go1.27.3).** None of the
six functions (`leaseTimeToLive`, `monitorClusterVersions`, `monitorStorageVersion`, `bootstrap`, `addPeerToProber`, `logUnaryRequestStats`)
reaches a function that holds a flag set, a flag or a flag value of any kind, or that loads or stores either variable directly or through
its address. Every control is reported. The check runs in `etc/gates.sh` (section `globalreaders`), with its self-test.

- **Run:** `etc/global-readers/run-rafthttp-flags.sh` (about 40 s); output `flags.txt`.
- **Tool:** `etc/global-readers`, new mode `-carriers` (`carriers.go`, whose header is the argument below) and `-var-stores` (`main.go`).
- **Self-test:** `cd etc/global-readers && go test -run Carrier .` (`testdata/toycarriers`, `testdata/toycarriersleak`); the whole suite still
  passes (`go test .`).

## What is checked, and how

`embed`'s `AddFlags` (`embed/config.go:631-632`) gives the variables' addresses to `fs.DurationVar`, which converts each to a
`*flag.durationValue` and keeps it, as a `flag.Value`, in a `*flag.Flag` of etcdmain's `*flag.FlagSet`. The old run (`etcdmain.txt`) could
not tell where those values go: once the address is in an interface, it counted every load through a `*flag.durationValue` in every
function, and VTA's call graph sends `fmt`'s `p.arg.(Stringer).String()` to `(*flag.durationValue).String`, so all six were reported.

`-carriers` replaces "every function" with "a function that holds such a value", by types:

1. **Carrier types.** The seeds `*flag.durationValue`, `flag.Value`, `flag.boolFlag`, `flags.flagSetter` (`go.etcd.io/etcd/pkg/v3/flags`),
   closed under containment (pointers, slices, arrays, channels, maps, struct fields, tuples, named types). The run lists them: `flag.Flag`,
   `flag.FlagSet`, etcdmain's `config` and `configFlags`, pflag's `FlagSet` and `flagValueWrapper`, cobra's `Command`, ... An interface is a
   carrier only if listed; a function type never is (a closure is followed as a function).
2. **Step 1, the leaks, over everything the program may run.** By Go's static typing, a value of a non-carrier type can hold a carrier
   that exists elsewhere only through an instruction that turns a carrier into a non-carrier: a conversion to an unlisted interface
   (`MakeInterface`, `ChangeInterface`, a `TypeAssert` to an interface), any other conversion (`unsafe.Pointer`, `*flag.durationValue` to
   `*time.Duration`), a carrier passed to a function without a Go body or to `print`/`println`; or a closure that captured one, whose body
   then holds it (step 2 sees that). Step 1 lists every such instruction in the functions reached from `etcdmain.Main`, every package's
   initializer and every `main.main` of the program (the tool's reach, its rule on func parameters included, nothing pruned), and fails on
   any but two kinds:
   - *local*: a converted pointer whose every use is a load through it or a store to it. One: `(*time.Duration)(d).String()` in
     `(*flag.durationValue).String`.
   - *type-only*: a conversion whose every use is as an argument of `reflect.TypeOf`. One: `flag.isZeroValue` (`PrintDefaults`). This is an
     **assumption**, from `reflect.TypeOf`'s documentation ("the reflection Type that represents the dynamic type of i").
   The four interfaces in the seed list are exactly those step 1 found the values converted to in this program; with them it finds no leak.
3. **Step 2, per function.** What it reaches (the tool's reach, unchanged but for one rule): an interface method call whose receiver is
   of a non-carrier type does not go to a method whose receiver is a carrier, since by step 1 that interface never holds one. A reached
   function that holds a value of a carrier type (a parameter, a free variable, an instruction's value, a package variable it names) is
   a hit, as a load is. Any load or store through a flag value needs such a function: a method of a carrier, a field of one, a closure that
   captured one. `-vars` stays on, so loads of the variables and of their addresses are checked as before, and `-var-stores` (new) counts
   stores too: the run finds etcdmain's `config.parse` (`config.go:181`, `:185`) and `newDurationValue` (from `AddFlags`) and no other.

**Controls** (each must be reported, or the run fails): the nine functions known to load the variables (as in `run-rafthttp-timeouts.sh`,
`(*flag.durationValue).String` included), `config.parse` and `(*flag.durationValue).Set` (stores), `etcdmain.newConfig` and
`(*flag.FlagSet).Parse` (hold main's flag set).

**Without each piece, the run fails** (so none is idle): without `-carriers`, all six roots are reported (`etcdmain.txt`); without the cut
below, step 1 reports four leaks in cobra (`(*cobra.Command).HelpFunc$1`, `UsageFunc$1`, `execute`, `Commands`); with VTA's edges alone for
calls of func parameters (`-plain`), step 1 reports pflag's `wrapFlagValue` (from `flag.(*FlagSet).VisitAll`, which VTA lets call pflag's
`AddGoFlagSet$1` closure); without `flag.boolFlag` or `flagSetter` among the seeds, their conversions are leaks.

## The one cut, and what discharges it

`-entry-cut 'etcdmain.Main>(*cobra.Command).Execute'`: step 1 does not follow `Main` into cobra's `rootCmd.Execute`, which `Main` runs only
when its second argument is `gateway` or `grpc-proxy`. That this never happens is proved in Lean, not read: `etcdmain.Main.wp_proof`
(`Proof/go_etcd_io/etcd/server/v3/etcdmain/Main.lean`, `h1`, `h2`) shows that the argument, a `flag.argText`, starts with `-` and takes
neither branch. So the result holds for an execution of `Main` that this proof covers, which is the one a top-level theorem runs.

## What it does not cover

- **Reflection, `unsafe`, assembly, `linkname`**, as for the tool's other questions: a value made by reflection from a pointer
  (`reflect.NewAt`) or by pointer arithmetic is not seen (a value reflect makes from a type, as `isZeroValue` does, is fresh memory). A
  carrier passed to a function without a Go body is a leak, so step 1 would see it.
- **The assumption on `reflect.TypeOf`** (above), and the tool's rule on func parameters (`main.go`'s header), on which step 1 also rests.
- **Precision is by type, not by object**: every flag set of the program is one. That can only add hits; it removes none.
- **The program**: examples/etcd and examples/k8s, with `etcdmain` added explicitly (no example imports it on this branch). The members
  of `examples/k8s/dist` (a Go module of its own) are checked by the same script once that module imports `etcdmain`; until then the run
  says it skips them (they do not run etcd's main). When `p2-realmain`'s `examples/etcd/dist/server/etcdmain.go` lands, its `main.main`
  is among step 1's entries with no change to the script.
- **Only the Go bodies**: this says that the six functions do not touch the variables while they run. That `main` does not store them then
  is the `startCell` discipline's business, in Lean.
- **Pins**: the result is for the source at the pins; the gate reruns it on every landing, so a bump that breaks it fails there.
