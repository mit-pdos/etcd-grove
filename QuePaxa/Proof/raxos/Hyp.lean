/-
**The port's hypotheses about libraries with no spec here** (notes/dsv-quepaxa.md, "Hypotheses";
the coordinator's rule for missing model pieces: a spec that is not proved here is a hypothesis,
named after the lab's spec, never an axiom or trusted code). The lab proved each of these of its
own models (`Harness/Proof/{grpc,sync}`); here they are `Prop`s the kit's statement will take as
premises, to be discharged when each piece comes as one shared change:

* **protobuf** is no longer a hypothesis (quepaxa-port, notes/quepaxa-plain-plan.md §8 step 5
  item 7): `proto.Marshal`/`proto.Unmarshal` of `client.ClientBatch` are the main tree's
  `proto.MarshalPb.spec`/`UnmarshalPb.spec` at its registration `pbClientBatchC`
  (`QuePaxa/Proof/raxos/proto/client/PbClientBatch.lean`, axioms 1-2 of the plan's §9), bundled as
  `PbSpecs` and built in the top-level proof. `qpCodec` (`msg.marshalPre`, `msg.unmarshalPre`) is
  the gRPC hypotheses' codec of the `Consensus` messages.
* **gRPC** is no longer a hypothesis (quepaxa-port, notes/quepaxa-plain-plan.md §8 step 5, the switch):
  the main tree's specs over its model `models/grpc` (`Spec/google_golang_org/grpc/`), bundled as
  `GrpcSpecs` and built in the top-level proof from their linked proofs and trust-boundary axioms.
* **math/rand** (the lab's `Harness/Proof/math/rand.lean`): `math.rand.Seed.spec` (names only at
  Perennial 47ec64a9d), the class `RandHyp`. (Until 2026-11-24, math-rand-isinit, also the
  package-level `Intn`: Perennial proves it now, `Dsverify/Proof/math/rand/IntnPos.lean`.)
* **`strconv.Atoi`** is no longer a hypothesis: its value spec and the class `AtoiSpec` are in
  `AtoiSpec.lean` (imported here, so the proofs see them), proved in `AtoiProof.lean` over
  Perennial's translation.
* **`sync.Map`** is no longer a hypothesis (quepaxa-port, notes/quepaxa-plain-plan.md §8 step 5):
  the main tree's `syncMapOwn` (`Proof/sync/MapDefs.lean`) and specs
  (`Spec/sync/Map__{Load,Store,Delete}.lean`), bundled as `MapSpecs` and built in the top-level proof;
  since 2026-12-16 all proved over Perennial's Go model of `sync.Map` (axioms 11-17 of the plan's §9
  retired, `notes/axiom-review/pinP2-syncmap.md`).


**dsv-fix4** (mit-pdos/etcd-grove#49 fix 4; `PbHyp` since dsv-fix6, after its review in fix 4 refuted it and `Msg.lean`'s representation was narrowed: an owned message's `state` unset or its type's own `MessageInfo`, `stateOk`; a shared message's runtime fields in a sealed invariant) no longer a statement premise: `PbHyp` (until quepaxa-port item 7, which replaced it by the main tree's specs, `PbSpecs`), `RandHyp`, `UtcHyp`, `SortHyp` and `PrintlnHyp` are built in the top-level proof from per-function trust-boundary axioms (`Dsverify/Proof/google_golang_org/protobuf/proto/{Marshal,Unmarshal}.lean` until item 7, `math/rand/Seed.lean`, `time/Time__UTC.lean`, `sort/Ints.lean`, `fmt/Println.lean`); `GrpcHyp`, `GrpcWorldHyp` and the vocabulary `QpVocab` stayed premises until the switch to the main tree's gRPC (quepaxa-port, plan §8 step 5), which removed them.
-/
module

public import QuePaxa.Proof.raxos.Msg
public import QuePaxa.Proof.raxos.proto.client.PbClientBatch
public import QuePaxa.Proof.raxos.replica.src.PerTypeConsensus
public import Proof.google_golang_org.grpc.Init
public import Net.Proof.models_lab.pbcodec.Codec
public import GooseLang.Ext.Net.Proto
public import Net.Proof.net.Base
public import Perennial.Proof.context.Base
public import Proof.math.rand.Base
public import Perennial.Proof.fmt.Base
public import Net.Proof.models_lab.Errors
public import QuePaxa.Proof.raxos.AtoiSpec
public import Spec.sync.Map__Load
public import Spec.google_golang_org.grpc.ClientConn__Invoke
public import Spec.google_golang_org.grpc.Dial
public import Spec.google_golang_org.grpc.WithInsecure
public import Spec.google_golang_org.grpc.NewServer
public import Spec.google_golang_org.grpc.Server__RegisterService
public import Spec.google_golang_org.grpc.Server__Serve
public import Spec.sync.Map__Store
public import Spec.sync.Map__Delete
public import Spec.google_golang_org.protobuf.proto.MarshalPb
public import Spec.google_golang_org.protobuf.proto.UnmarshalPb

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.raxos.hyp

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open models_lab (errAny)
open models_lab.pbcodec (PbCodec)

/-! ## protobuf -/

section pb
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- The codec of QuePaxa's messages (`Msg.lean`): what the program marshals and unmarshals. -/
def qpCodec : PbCodec GF := ⟨msg.marshalPre, msg.unmarshalPre⟩

/-- **The protobuf specs** (the main tree's, over registered message types at their wire content,
`Proof/google_golang_org/protobuf/proto/InvProto.lean`; quepaxa-plain plan §8 step 5 item 7):
`proto.Marshal`/`proto.Unmarshal`, and `client.ClientBatch`'s proved contract `PbCodecOk pbClientBatchC`
(`QuePaxa/Proof/raxos/proto/client/PbClientBatch.lean`; #37 S5, 2026-12-03: until then its registration
`pbClientBatchC_reg`, through `pbRegistryOk`), at which the program calls them. Not a premise: built in the
top-level proof from their proofs and `pbClientBatchC_codecOk_linked`. -/
class PbSpecs [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    (GF : BundledGFunctors) [hG : HeapGS HasLC.hasLC GF] [go.Semantics] : Prop where
  MarshalPb : EtcdGrove.proto.MarshalPb.spec (GF := GF) (hG := hG)
  UnmarshalPb : EtcdGrove.proto.UnmarshalPb.spec (GF := GF) (hG := hG)
  cbOk : EtcdGrove.PbCodecOk (msg.pbClientBatchC (GF := GF))

end pb

/-! ## math/rand -/

section rand
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **Hypothesis** `Seed(seed)`: nothing (the lab's model's). -/
abbrev math.rand.Seed.spec : Prop :=
  ∀ (seed : w64),
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.rand }}
      (App (Val (@! Perennial.math.rand.Seed)) (Val #seed))
    {{ RET #(); True }}

/-- The `math/rand` hypotheses (the lab's model's specs; Perennial proves `Intn`, no longer here,
and leaves `Seed` names only).
Only the package-level functions: QuePaxa's `rand.New(rand.NewSource(..))`/`(*Rand).Intn` run only
in asynchronous mode (`isAsynchronous`), which the deployment never sets (`Proposer/Slots.lean`), so
no spec of them is assumed. -/
class RandHyp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    (GF : BundledGFunctors) [hG : HeapGS HasLC.hasLC GF] [go.Semantics] : Prop where
  Seed : math.rand.Seed.spec (GF := GF) (hG := hG)

end rand

/-! ## time.Time.UTC -/

namespace time

section utc
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `t.UTC()`: some `Time` (the lab's `Time.wp_UTC`). Discharged by Perennial's `time.Time.wp_UTC`
(`QuePaxa/Proof/time/Time__UTC.lean`). -/
abbrev Time.UTC.spec : Prop :=
  ∀ (t : Perennial.time.Time),
    {{ (True : IProp GF) }}
      (App (Val (t @!! Perennial.time.Time.ty @!! go!"UTC")) (Val #()))
    {{ (t' : Perennial.time.Time), RET #t'; True }}

end utc

end time

/-- The `time.Time.UTC` hypothesis. -/
class UtcHyp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    (GF : BundledGFunctors) [hG : HeapGS HasLC.hasLC GF] [go.Semantics] : Prop where
  UTC : time.Time.UTC.spec (GF := GF) (hG := hG)

/-! ## sort.Ints -/

namespace sort

section ints
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `sort.Ints(x)`: the slice's elements permuted into ascending signed order (the lab's
`wp_Ints`). Discharged by Perennial's `sort.wp_Ints` (`QuePaxa/Proof/sort/Ints.lean`). -/
abbrev Ints.spec : Prop :=
  ∀ (data : GoSlice) (xs : List w64),
    {{ isPkgInit (PROP := IProp GF) pkg_id.sort ∗
        "Hxs" ∷ data ↦* xs ∗
        "%Hlength_bound" ∷ ⌜xs.length ≤ 2 ^ 62⌝ }}
      (App (Val (@! Perennial.sort.Ints)) (Val #data))
    {{ (xs' : List w64), RET #();
        "Hxs" ∷ data ↦* xs' ∗
        "%Hperm" ∷ ⌜xs ≡ₚ xs'⌝ ∗
        "%Hsorted" ∷ ⌜∀ (i j : Nat) (xi xj : w64), xs'[i]? = some xi → xs'[j]? = some xj →
          i < j → sint.Z xi ≤ sint.Z xj⌝ }}

end ints

end sort

/-- The `sort.Ints` hypothesis. -/
class SortHyp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    (GF : BundledGFunctors) [hG : HeapGS HasLC.hasLC GF] [go.Semantics] : Prop where
  Ints : sort.Ints.spec (GF := GF) (hG := hG)

/-! ## fmt.Println -/

namespace fmt

section println
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- An operand `Println` may format: `nil` or a well-formed basic value (`fmt.ArgWf`: Go calls no
method of it), or an error whose `Error()` returns some string (`models_lab.errAny`: Go's `%v` of
an `error` calls its `Error()`) and that is not a `fmt.Formatter` (whose `Format` Go would call
first). -/
def printOk (x : GoInterface) : IProp GF :=
  iprop(⌜∀ ii, x = interface.ok ii → Perennial.fmt.ArgWf ii⌝ ∨
    (models_lab.errAny x ∗
      ⌜∀ ii, x = interface.ok ii → go.typeSetContains ii.ty Perennial.fmt.Formatter.ty = false⌝))

instance printOk_persistent (x : GoInterface) : Persistent (printOk (GF := GF) x) := by
  unfold printOk; infer_instance

/-- **Hypothesis** `fmt.Println(a...)` of operands `printOk` allows returns, giving the slice
back; the output is not modelled, nor the results (the lab's `wp_Println_ok`, proved there over
its own model of `fmt`; Perennial leaves `fmt.Println`/`Fprintln` untranslated and has no spec).
Discharge: Perennial translates `Fprintln`/`doPrintln` and proves this from its `printArg` (as
`Printf`'s spec, with `argOk` under `%v`). -/
abbrev Println.spec : Prop :=
  ∀ (arg : GoSlice) (xs : List GoInterface) (dq : DFrac),
    {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗ □ ([∗list] x ∈ xs, printOk x) ∗ arg ↦*{dq} xs }}
      (App (Val (@! Perennial.fmt.Println)) (Val #arg))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err); arg ↦*{dq} xs }}

end println

end fmt

/-- The `fmt.Println` hypothesis. -/
class PrintlnHyp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    (GF : BundledGFunctors) [hG : HeapGS HasLC.hasLC GF] [go.Semantics] : Prop where
  Println : fmt.Println.spec (GF := GF) (hG := hG)


/-! ## `sync.Map` -/

/-- **The `sync.Map` specs** (the main tree's, over its fixed ownership `EtcdGrove.syncMapOwn`,
`Proof/sync/MapDefs.lean`; quepaxa-plain plan §9 axioms 15-17, `Spec/sync/Map__{Load,Store,Delete}.lean`):
not a premise, built in the top-level proof from their trust-boundary axioms. -/
class MapSpecs [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    (GF : BundledGFunctors) [hG : HeapGS HasLC.hasLC GF] [go.Semantics] : Prop where
  Load : EtcdGrove.sync.Map.Load.spec (GF := GF) (hG := hG)
  Store : EtcdGrove.sync.Map.Store.spec (GF := GF) (hG := hG)
  Delete : EtcdGrove.sync.Map.Delete.spec (GF := GF) (hG := hG)

/-! ## gRPC (the main tree's specs) -/

/-- **The gRPC specs** (the main tree's, over its model `models/grpc`: `Spec/google_golang_org/grpc/`;
quepaxa-plain plan §8 step 5): not a premise, built in the top-level proof from their linked proofs
and trust-boundary axioms (`ClientConn.Invoke`, `Server.Serve`, `NewClient`'s and `exitIdleMode`'s
under `Dial`), and that grpc may use the six message models of the `Consensus` service (`Codecs`, proved:
`replica/src/ConsensusCodecOkLinked.lean`). -/
class GrpcSpecs [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] [HasExt netExt]
    (GF : BundledGFunctors) [hG : HeapGS HasLC.hasLC GF] [go.Semantics] [Net.NetProtoGS]
    [google_golang_org.grpc.peer.Assumptions] : Prop where
  Invoke : EtcdGrove.grpc.ClientConn.Invoke.spec (GF := GF) (hG := hG)
  Dial : EtcdGrove.grpc.Dial.spec (GF := GF) (hG := hG)
  WithInsecure : EtcdGrove.grpc.WithInsecure.spec (GF := GF) (hG := hG)
  NewServer : EtcdGrove.grpc.NewServer.spec (GF := GF) (hG := hG)
  RegisterService : EtcdGrove.grpc.Server.RegisterService.spec (GF := GF) (hG := hG)
  Serve : EtcdGrove.grpc.Server.Serve.spec (GF := GF) (hG := hG)
  Codecs : Perennial.raxos.msg.ConsensusCodecs GF

end Perennial.raxos.hyp
