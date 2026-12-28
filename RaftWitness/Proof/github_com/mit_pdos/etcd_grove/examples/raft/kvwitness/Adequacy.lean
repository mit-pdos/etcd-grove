/- Lean-first (no Rocq counterpart).

# Adequacy of the store's linearizability test (2026-10-19)

A closed theorem about the operational semantics of `Main()` (`examples/raft/kvwitness/check.go`), with no
Iris in its statement: the program `initialize'(); Main()` -- the store package's
initialization (which initializes its dependencies, raft, lintest, porcupine and `context`
among them, then the package) followed by `Main` -- started from a fresh state (no package
initialized, one thread), for every real execution of fewer than `2^63` steps, never gets
stuck, no thread of it ends in a panic, and the main thread's result, if it has one, is `#()`.

`Main` starts the 3-node raft cluster (`StartCluster`), runs the randomized linearizability test
`Check(kvs, lintest.CounterClock(), 4, 25)` -- random `Put`/`Get`/`Append` traffic from 4
clients, traced with a counter clock, the trace checked by porcupine's translated checker
against the store's model -- and panics unless the answer is `Ok`. So no panic means porcupine
never rejects the store's trace.

It follows from Perennial's `goose_adequacy` (through `examples/lib/etcdstart/Adequacy.lean`'s `init_adequate`), as the register's and the counter's
(`lintest/counter/Adequacy.lean`): the trivial extension (`examples/lib/etcdstart/TrivialExt.lean`; the proofs are generic over the extensions), a
concrete ghost-state bundle `kvGF`, the bounds `N = n + 1` (time receipts) and `T = n + 2`
(threads, `Proof/runtime/Threads.lean`), the package initialization (`Init.lean`; `context`'s
`isClosedchanInit`, which `Main.spec` takes, from `context`'s `isPkgInit`,
`context.isClosedchanInit_of_init`) and `Main`'s spec. This file proves it from `Main.spec`
as a hypothesis (`kv_adequate_of`); `AdequacyLinked.lean` applies it to the linked result
`raft_kvwitness.wp_Main` (`Link.lean`): `kv_adequate`.

The same for `MainWitness()` (2026-10-21, W4: the cluster of two voters and a witness,
`StartClusterWitness([]uint64{1, 2}, 3)`, then the same test): `kv_witness_adequate_of`, from
`MainWitness.spec`, and `raft_kvwitness_adequate` (`AdequacyLinked.lean`).

- **The length bound.** `Main.spec` takes `receiptBound GF ≤ 2^63` (the counter clock does not
  wrap; raft's terms stay below `2^64`), and `goose_adequacy`'s receipt bound `N` must exceed
  the execution's length `n`: `N = n + 1 ≤ 2^63`, so the theorem is about executions of
  `n < 2^63` steps.
- **Non-atomic invariants.** Porcupine's results take `[NaInvG GF]` (iris-lean's camera of
  non-atomic invariants, not in Perennial's `allG`); `kvGF` has a slot for it (11), so the
  instance is concrete and the theorem assumes none.
- **The Go semantics** is a parameter, as in every Perennial result: `GoGlobalContext`,
  `GoLocalContext`, `go.Semantics`, the package assumptions `raft_kvwitness.Assumptions` (every name's
  translated body or Perennial's trusted model, the struct layouts, recursively for the
  imports). These are the theorems' only hypotheses besides `Main`'s spec (in
  `kv_adequate_of`; `AdequacyLinked.lean` discharges it) and the execution's length. (Until the
  2026-11-11 round-3 docs fix, this header also listed `context`'s two method-set facts
  `ErrorStringIsError` and `DeadlineExceededIsError`. They are no longer hypotheses and no longer
  exist; `context.isClosedchanInit` comes from `context`'s package fact, as said above.)
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Adequacy
public import RaftWitness.Proof.github_com.mit_pdos.etcd_grove.examples.raft.kvwitness.Init
public import RaftWitness.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvwitness.Main
public import RaftWitness.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvwitness.MainWitness
public import Proof.runtime.Threads
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.TrivialExt
public import RaftWitness.Proof.github_com.mit_pdos.etcd_grove.examples.raft.kvwitness.TopLevelDefs

@[expose] public section

-- Build speed: the unused-variables linter cost 0.5s of this module's CPU (2026-12-18; notes/STATUS.md,
-- "Build performance (2026-12-18)").
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

/-! ## The ghost-state bundle -/

attribute [local instance] trivialExts trivialExtsSemantics trivialExtsInterp trivialExts_hasReflect trivialExts_hasClock

/-- The functors: the universal camera (`AllG`) at slot 0, then invariants, later credits,
GooseLang's heap, prophecies and package state, and
iris-lean's non-atomic invariants at slot 11 (the counter's). Every other slot is the unit
functor. -/
def kvGF : BundledGFunctors := fun i =>
  match i with
  | 0 => ⟨AllURF⟩
  | 1 => ⟨InvMapF⟩
  | 2 => ⟨constOF CoPsetDisjL⟩
  | 3 => ⟨constOF (DisjointLeibnizSet PosSet)⟩
  | 4 => ⟨Auth.AuthURF (constOF Credit)⟩
  | 5 => ⟨constOF (NaHeapUR Loc val)⟩
  | 6 => ⟨constOF (HeapView proph_id (Agree (DiscreteO (List val))) (GMap proph_id))⟩
  | 7 => ⟨GhostVarF (GMap GoString Bool)⟩
  | 11 => ⟨NaInvF⟩
  | _ => ⟨constOF Unit⟩

/-- The universal camera at slot 0 (not an instance: under a `HeapGS` the `AllG` is the one
it carries, `GooseGlobalGS.gooseAllG`). -/
@[instance_reducible] def kvGF_allG : AllG kvGF := ⟨⟨0, rfl⟩⟩

instance kvGF_gooseGpreS : GooseGpreS kvGF where
  goose_preG_iris := ⟨⟨⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩⟩, ⟨⟨4, rfl⟩⟩⟩
  goose_preG_heap := ⟨⟨5, rfl⟩⟩
  goose_preG_proph := ⟨⟨⟨6, rfl⟩⟩⟩
  goosePreGExts := (⟨kvGF_allG⟩, (), kvGF_allG, PUnit.unit)
  goose_preG_go_state := ⟨@GhostVarG.mk _ _ ⟨7, rfl⟩⟩
  goosePreGAllG := kvGF_allG

/-- iris-lean's camera of non-atomic invariants, at slot 11: the instance the porcupine
results take. -/
instance kvGF_naInvG : NaInvG kvGF := ⟨⟨11, rfl⟩⟩

/-! ## Package initialization's starting point -/

section pkgs
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.kvwitness.Assumptions]

/-- The post-initialization predicate of every package the store (transitively) imports, and
of the store itself: what `ownInitializing` hands out for an initialized package. -/
def pkgInitTable : List (GoString × IProp GF) :=
  [(pkg_id.github_com.mit_pdos.etcd_grove.examples.raft.kvwitness,
      isPkgInit pkg_id.github_com.mit_pdos.etcd_grove.examples.raft.kvwitness),
   (pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.lintest,
      isPkgInit pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.lintest),
   (pkg_id.github_com.anishathalye.porcupine,
      isPkgInit pkg_id.github_com.anishathalye.porcupine),
   (pkg_id.context, isPkgInit pkg_id.context),
   (pkg_id.internal.gomodel, isPkgInit pkg_id.internal.gomodel),
   (pkg_id.github_com.goose_lang.primitive, isPkgInit pkg_id.github_com.goose_lang.primitive),
   (pkg_id.sort, isPkgInit pkg_id.sort),
   (pkg_id.sync, isPkgInit pkg_id.sync),
   (pkg_id.internal.synctest, isPkgInit pkg_id.internal.synctest),
   (pkg_id.internal.race, isPkgInit pkg_id.internal.race),
   (pkg_id.internal.sync, isPkgInit pkg_id.internal.sync),
   (pkg_id.sync.atomic, isPkgInit pkg_id.sync.atomic),
   (pkg_id.encoding.binary, isPkgInit pkg_id.encoding.binary),
   (pkg_id.slices, isPkgInit pkg_id.slices),
   (pkg_id.iter, isPkgInit pkg_id.iter),
   (pkg_id.math.bits, isPkgInit pkg_id.math.bits),
   (pkg_id.«unsafe», isPkgInit pkg_id.«unsafe»),
   (pkg_id.cmp, isPkgInit pkg_id.cmp),
   (pkg_id.math, isPkgInit pkg_id.math),
   (pkg_id.reflect, isPkgInit pkg_id.reflect),
   (pkg_id.internal.reflectcore, isPkgInit pkg_id.internal.reflectcore),
   (pkg_id.io, isPkgInit pkg_id.io),
   (pkg_id.errors, isPkgInit pkg_id.errors),
   (pkg_id.internal.reflectlite, isPkgInit pkg_id.internal.reflectlite),
   (pkg_id.internal.abi, isPkgInit pkg_id.internal.abi),
   (pkg_id.go_etcd_io.raft.v3.raftpb, isPkgInit pkg_id.go_etcd_io.raft.v3.raftpb),
   (pkg_id.google_golang_org.protobuf.proto, isPkgInit pkg_id.google_golang_org.protobuf.proto),
   -- (#37 stage S3b) `proto`'s import since it is the model's, and what raftpb's `PbModel*` call
   (pkg_id.google_golang_org.protobuf.encoding.protowire,
      isPkgInit pkg_id.google_golang_org.protobuf.encoding.protowire),
   (pkg_id.models_lab.pbcodec, isPkgInit pkg_id.models_lab.pbcodec),
   (pkg_id.google_golang_org.protobuf.reflect.protoreflect,
      isPkgInit pkg_id.google_golang_org.protobuf.reflect.protoreflect),
   (pkg_id.google_golang_org.protobuf.runtime.protoimpl,
      isPkgInit pkg_id.google_golang_org.protobuf.runtime.protoimpl),
   (pkg_id.google_golang_org.protobuf.internal.impl,
      isPkgInit pkg_id.google_golang_org.protobuf.internal.impl),
   (pkg_id.google_golang_org.protobuf.internal.pragma,
      isPkgInit pkg_id.google_golang_org.protobuf.internal.pragma),
   -- (2026-12-28) `impl`'s import (the generated `String()`s)
   (pkg_id.google_golang_org.protobuf.encoding.prototext,
      isPkgInit pkg_id.google_golang_org.protobuf.encoding.prototext),
   (pkg_id.fmt, isPkgInit pkg_id.fmt),
   (pkg_id.internal.fmtsort, isPkgInit pkg_id.internal.fmtsort),
   (pkg_id.math.rand, isPkgInit pkg_id.math.rand),
   (pkg_id.internal.byteorder, isPkgInit pkg_id.internal.byteorder),
   (pkg_id.go_etcd_io.raft.v3, isPkgInit pkg_id.go_etcd_io.raft.v3),
   (pkg_id.go_etcd_io.raft.v3.tracker, isPkgInit pkg_id.go_etcd_io.raft.v3.tracker),
   (pkg_id.go_etcd_io.raft.v3.quorum, isPkgInit pkg_id.go_etcd_io.raft.v3.quorum),
   (pkg_id.internal.stringslite, isPkgInit pkg_id.internal.stringslite),
   (pkg_id.internal.strconv, isPkgInit pkg_id.internal.strconv),
   (pkg_id.strconv, isPkgInit pkg_id.strconv),
   (pkg_id.strings, isPkgInit pkg_id.strings),
   (pkg_id.internal.bytealg, isPkgInit pkg_id.internal.bytealg),
   (pkg_id.unicode.utf8, isPkgInit pkg_id.unicode.utf8),
   (pkg_id.unicode, isPkgInit pkg_id.unicode),
   (pkg_id.go_etcd_io.raft.v3.confchange, isPkgInit pkg_id.go_etcd_io.raft.v3.confchange),
   (pkg_id.math.big, isPkgInit pkg_id.math.big),
   (pkg_id.crypto.rand, isPkgInit pkg_id.crypto.rand),
   (pkg_id.crypto.internal.rand, isPkgInit pkg_id.crypto.internal.rand),
   (pkg_id.crypto.internal.fips140.drbg, isPkgInit pkg_id.crypto.internal.fips140.drbg),
   (pkg_id.crypto.internal.sysrand, isPkgInit pkg_id.crypto.internal.sysrand),
   (pkg_id.crypto.internal.fips140, isPkgInit pkg_id.crypto.internal.fips140),
   (pkg_id.crypto.internal.fips140deps.godebug, isPkgInit pkg_id.crypto.internal.fips140deps.godebug),
   (pkg_id.crypto.internal.boring, isPkgInit pkg_id.crypto.internal.boring),
   (pkg_id.crypto.internal.boring.sig, isPkgInit pkg_id.crypto.internal.boring.sig),
   (pkg_id.hash, isPkgInit pkg_id.hash),
   (pkg_id.bytes, isPkgInit pkg_id.bytes),
   (pkg_id.time, isPkgInit pkg_id.time),
   (pkg_id.os, isPkgInit pkg_id.os),
   (pkg_id.io.fs, isPkgInit pkg_id.io.fs),
   (pkg_id.syscall, isPkgInit pkg_id.syscall),
   (pkg_id.internal.poll, isPkgInit pkg_id.internal.poll),
   (pkg_id.internal.syscall.unix, isPkgInit pkg_id.internal.syscall.unix),
   (pkg_id.internal.oserror, isPkgInit pkg_id.internal.oserror),
   (pkg_id.internal.testlog, isPkgInit pkg_id.internal.testlog),
   (pkg_id.log, isPkgInit pkg_id.log),
   (pkg_id.internal.filepathlite, isPkgInit pkg_id.internal.filepathlite)]

/-- `get_is_pkg_init` for the store's program: a package's entry in `pkgInitTable`. -/
def getIsPkgInit (s : GoString) : IProp GF :=
  ((pkgInitTable (GF := GF)).lookup s).getD iprop(True)

-- the table's lookups, one per imported package (Perennial reflect-s05's errors imports
-- internal/reflectlite and internal/abi: past the default budget)
set_option maxHeartbeats 800000 in
theorem getIsPkgInit_kv :
    GetIsPkgInitProp pkg_id.github_com.mit_pdos.etcd_grove.examples.raft.kvwitness (getIsPkgInit (GF := GF)) := by
  repeat' (first | exact True.intro | apply And.intro | rfl)

end pkgs

/-! ## The closed theorem -/

section adequacy
variable [go_gctx : GoGlobalContext]

/-- `Main`'s spec at `kvGF`, for every `HeapGS` (hence every local context), every semantics
and every package assumptions: what `Main.wp_proof` gives, the hypothesis of
`kv_adequate_of`. -/
abbrev kvMainSpec : Prop :=
  ∀ [hG : HeapGS HasLC.hasLC kvGF] [go.Semantics]
    [github_com.mit_pdos.etcd_grove.examples.raft.kvwitness.Assumptions],
    raft_kvwitness.Main.spec (GF := kvGF) (hG := hG)

/-- **Porcupine never rejects the store's trace**, from `Main`'s spec (`wp_Main`, at every
`HeapGS` of `kvGF` and every semantics): every real execution of `kvProgram` (the store package's initialization,
then `Main()`) from a fresh state -- no package initialized (`IsInit`), one live thread -- of
`n < 2^63` steps: if the main thread has finished, its result is `#()`; no thread is stuck
(each is a value or can step); no thread has ended in a panic. `Main` panics unless porcupine
answers `Ok` on the trace of the randomized test against the 3-node cluster (see the file
header), so porcupine answered `Ok` in every interleaving and every choice of the scheduler.

Parametric in the Go semantics: any `go.Semantics` at the state's local context, any package
assumptions (the translated bodies behind the store's and its imports' names) and the model of
`log.New`. No instance is assumed for the ghost state: the
bundle `kvGF` provides iris-lean's non-atomic invariants (`NaInvG`). -/
theorem kv_adequate_of [lctx : GoLocalContext] [sem : go.Semantics]
    [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.kvwitness.Assumptions]
    (wp_Main : kvMainSpec)
    (hfips : crypto.fips140.godebugFips140 = go!"" ∨ crypto.fips140.godebugFips140 = go!"off")
    (σ : state) (g : GlobalState) (Hlctx : σ.goState.goLctx = lctx) (Hinit : IsInit σ)
    (Hthreads : σ.threads = 1)
    (n : Nat) (Hn : n < 2 ^ 63) (κs : List Observation) (t2 : List Expr) (σ2 : CfgState)
    (Hsteps : RealNsteps n ([kvProgram], ((σ, g) : CfgState)) κs (t2, σ2)) :
    (∀ v t2', t2 = Val v :: t2' → v = #()) ∧
    (∀ e2, e2 ∈ t2 → RealNotStuck e2 σ2) ∧
    (∀ e2, e2 ∈ t2 → ¬ UnrecoveredPanic e2) := by
  refine init_adequate (GF := kvGF) github_com.mit_pdos.etcd_grove.examples.raft.kvwitness.initialize' ((@! github_com.mit_pdos.etcd_grove.examples.raft.kvwitness.Main) #())
    (fun v => v = #()) (fun p h => intoVal_ne_PanicV () p h.symm) σ g ⟨trivial, trivial, trivial, trivial⟩ ⟨trivial, trivial, trivial, trivial⟩ Hlctx Hinit
    Hthreads n κs t2 σ2 Hsteps fun hG HN _ => ?_
  letI : HeapGS .hasLC kvGF := heapWith hG lctx
  have Hbound : receiptBound kvGF ≤ 2 ^ 63 := by rw [HN]; omega
  unfold progOk0
  refine ⟨_, _, github_com.mit_pdos.etcd_grove.examples.raft.kvwitness.wp_initialize' hfips _ getIsPkgInit_kv, ?_⟩
  iintro #Hpkg -
  ihave #Hcc : context.isClosedchanInit (GF := kvGF) $$ []
  · iapply context.isClosedchanInit_of_init
    iPkgInit
  wp_apply (wp_Main Hbound) $$ [Hpkg Hcc]
  · iframe #
  ipureintro
  rfl

/-- `MainWitness`'s spec at `kvGF`, the hypothesis of `kv_witness_adequate_of`. -/
abbrev kvMainWitnessSpec : Prop :=
  ∀ [hG : HeapGS HasLC.hasLC kvGF] [go.Semantics]
    [github_com.mit_pdos.etcd_grove.examples.raft.kvwitness.Assumptions],
    raft_kvwitness.MainWitness.spec (GF := kvGF) (hG := hG)

/-- **Porcupine never rejects the trace of the store with a witness**, from `MainWitness`'s
spec: `kv_adequate_of` for `kvProgramWitness` (the store package's initialization, then
`MainWitness()`: the cluster of the voters `1`, `2` and the witness `3` in raft's static mode,
the same randomized test, and a panic unless porcupine answers `Ok`). -/
theorem kv_witness_adequate_of [lctx : GoLocalContext] [sem : go.Semantics]
    [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.kvwitness.Assumptions]
    (wp_MainWitness : kvMainWitnessSpec)
    (hfips : crypto.fips140.godebugFips140 = go!"" ∨ crypto.fips140.godebugFips140 = go!"off")
    (σ : state) (g : GlobalState) (Hlctx : σ.goState.goLctx = lctx) (Hinit : IsInit σ)
    (Hthreads : σ.threads = 1)
    (n : Nat) (Hn : n < 2 ^ 63) (κs : List Observation) (t2 : List Expr) (σ2 : CfgState)
    (Hsteps : RealNsteps n ([kvProgramWitness], ((σ, g) : CfgState)) κs (t2, σ2)) :
    (∀ v t2', t2 = Val v :: t2' → v = #()) ∧
    (∀ e2, e2 ∈ t2 → RealNotStuck e2 σ2) ∧
    (∀ e2, e2 ∈ t2 → ¬ UnrecoveredPanic e2) := by
  refine init_adequate (GF := kvGF) github_com.mit_pdos.etcd_grove.examples.raft.kvwitness.initialize' ((@! github_com.mit_pdos.etcd_grove.examples.raft.kvwitness.MainWitness) #())
    (fun v => v = #()) (fun p h => intoVal_ne_PanicV () p h.symm) σ g ⟨trivial, trivial, trivial, trivial⟩ ⟨trivial, trivial, trivial, trivial⟩ Hlctx Hinit
    Hthreads n κs t2 σ2 Hsteps fun hG HN _ => ?_
  letI : HeapGS .hasLC kvGF := heapWith hG lctx
  have Hbound : receiptBound kvGF ≤ 2 ^ 63 := by rw [HN]; omega
  unfold progOk0
  refine ⟨_, _, github_com.mit_pdos.etcd_grove.examples.raft.kvwitness.wp_initialize' hfips _ getIsPkgInit_kv, ?_⟩
  iintro #Hpkg -
  ihave #Hcc : context.isClosedchanInit (GF := kvGF) $$ []
  · iapply context.isClosedchanInit_of_init
    iPkgInit
  wp_apply (wp_MainWitness Hbound) $$ [Hpkg Hcc]
  · iframe #
  ipureintro
  rfl

end adequacy

end EtcdGrove
end Perennial

#print axioms Perennial.EtcdGrove.kv_adequate_of
#print axioms Perennial.EtcdGrove.kv_witness_adequate_of
