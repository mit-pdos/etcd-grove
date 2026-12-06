/-
# remote: the slot library (`notes/remote-port-plan.md`, §4)

What crosses a connection of `examples/lib/remote`, over the net extension's protocol library
(`GooseLang/Ext/Net/Proto.lean`):

* **The service** (`RSvc`) of a node's address: its wire (`RWire`, `notes/etcd-dist-plan.md`, §28):
  which Go values describe its inputs and outputs (`ivAt x i`, `ovAt v o`: persistent, and may read
  memory, e.g. a slice with `↦*□` of its elements) and their bytes (`encIn i`, `encOut o`, over the
  model values); the answers that are not outputs, fixed Go values (`unkAns i v`: an input's unknown
  output, for `Do`'s store; none for a report), with their bytes `encUnk v`; and **the update a slot hands to the far side** (`upd i Φ`: whatever the far side
  needs to answer `i` with an output `o` and `Φ o`, the dialer's continuation). Two kinds:
  - **a store** (`RBase`, `RBase.svc`): a deterministic base store `B` (txnlin's `linkv.PendSpec`:
    `step`, `isWrite`; a read does not change the state, `reads_stay`), the base state's predicate
    `sysState st` over the global ghost state (the same proposition at every node), the mask `Eop` of
    the invariants the far side's operation may have open at its linearization point, and the unknown
    output `unk i` of each input (a fixed Go value); the update is `slotUpd R i Φ` (below). Its wire is
    a service's (`ivAt`, `ovAt`, owned: a Go value with slices describes its model value through
    memory); a store whose values are fixed is `RVals.toR` (`ivAt x i := ⌜x = iv i⌝`). `Do` calls one.
  - **a report** (`reportSvc W P Q`): the far side runs a loop on the input `i`, given `P i` by the
    dialer, and answers an output `o` with `Q i o`, the loop's postcondition, persistent or not; the
    update is `P i ∗ ∀ o, Q i o -∗ Φ o`, and there are no unknown answers. `Report` calls one.
* **The update of a store** `lin R i Φ`: the linearization point of the base operation `i`, an atomic
  update from `⊤ ∖ Eop` to `∅` that takes `sysState st` to `sysState (step (mi i) st).1` (the model input of
  `i`) and gives `Φ` of the step's output; it may be aborted, so a far side may hand it on as an atomic
  update (the kv workload's, to etcd: `notes/specs-only/ledger.md`, 2026-11-25, "`remote.lin` cannot
  abort"). A far side opens it by `lin_acc` (the state, with the abort and the commit). `linF R i Φ`,
  its one-shot form (it commits and cannot abort; `lin_linF`), is what a far side that steps its state
  itself uses; a read's `□ linF` is a `lin` (`linF_read_lin`), so for a read `□ lin` and `□ linF` are
  the same.
* **The slot of a connection** (the lab's spec (R), one slot per connection): after its `Dial`, the
  dialer registers its connection `cn` with ghost names `γ` and the input `i` in the slot map
  (`slotOf cn γ i`, persistent), whose invariant (`mapInv`) keeps every registered connection's
  dialer `connFresh cn false`, so a connection gets one slot (`slot_register`). The slot's invariant
  (`slotInv`, at `slotN cn`) holds the update `S.upd i Φ` until the connection's acceptor claims it
  with its own `connFresh cn true` (exclusive, `connFresh_excl`), which stays in the invariant: the
  update is handed out at most once (`slot_claim`). The acceptor keeps half of the slot's monotone
  list `γ.d` (`runTok`), and once its operation answered `o` with `Φ o`, it puts `Φ o` in the slot
  and the list at `[o]` (`slot_done`, giving `doneLb γ o`); the dialer, with its token `γ.t`, takes
  `Φ o` out (`slot_take`).
* **The protocols** of a node's address (`svcAddr S a`; a store's `remoteAddr R a`): `reqP` (what a
  dialer writes: the frame of `encIn i` for the input of its slot) and `repP` (what an acceptor
  writes: the frame of `encUnk v`, `v` an answer to the slot's input that is not an output,
  `unkAns i v`, or of `encOut o`, `o` an output the slot has recorded, `doneLb γ o`). Both are persistent; a
  reader that read a whole frame gets the frame the writer meant (`req_read`, `rep_read`, by
  `frame_prefix_eq`).
* **The codec**: `wireOk S cd`, `cd`'s encodings and decodings are `S`'s (all `Report` and the
  serving side use); a store's `codecOk R cd` adds `IsRead`, `Unknown` and `IsUnknown`
  (`codecOk_wireOk`); a fixed-value store's `codecOkV`, over its values, gives it (`codecOk_ofValues`).
* **The far side's operation**: `svcOp S tok op`, given `S.ivAt x i` and `S.upd i Φ`, `op(sys, x)`
  returns a value describing an output `o` (`S.ovAt v o`) with `Φ o`, or an answer `unkAns i v`. A store's `opMaybe R tok op`: given
  `R.ivAt x i` and `slotUpd R i Φ` (a write's `lin R i Φ`, committed at most once; a read's `□ lin R i Φ`, which it
  may fire zero or more times, each firing giving `Φ` of its output: the read form), `op(sys, x)` either returns
  a value describing an output `o` with `Φ o`, or returns `unk i` (a write's update may have fired, may fire later, or never:
  the lab's `opAwpMaybe`); `opMaybe_svcOp`. A report's `reportOp W P Q tok op`: `op(sys, x)`, given `W.ivAt x i` and
  `P i`, returns a value describing an output `o` with `Q i o`; `reportOp_svcOp`.
-/
module

public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.Wire
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.PendModel
public import Perennial.Ghost.MonoList
public import Perennial.Ghost.GhostMap
public import Perennial.Ghost.Token
public import Iris.BI.Lib.Atomic

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace github_com.mit_pdos.etcd_grove.examples.lib.remote

/-! ## The far side's store -/

section base
variable [GooseExts]

/-- **The wire of a service** (see the file header; `notes/etcd-dist-plan.md`, §28): which Go values
describe its inputs and outputs, and their bytes. `ivAt x i`: the Go value `x` describes the input
`i`; `ovAt v o`: `v` describes the output `o`; both persistent, and may read memory (a slice with
`↦*□` of its elements): several Go values may describe one model value (a decoded copy and the
sender's). `ovRcv v o`: `v`, a value the receiving side's `DecOut` returns, describes `o` (by default
`ovAt`; a wire whose two sides use different Go types, the far side encoding one and the dialer
decoding another, sets it apart: K10-9). The bytes are functions of the model values (`encIn i`,
`encOut o`). The fixed-value wire (`x = iv i`) is `RWire.ofValues`. -/
structure RWire (GF : BundledGFunctors) (I O : Type) where
  ivAt : GoInterface → I → IProp GF
  ovAt : GoInterface → O → IProp GF
  ivAt_persistent : ∀ x i, Persistent (ivAt x i)
  ovAt_persistent : ∀ v o, Persistent (ovAt v o)
  ovRcv : GoInterface → O → IProp GF := ovAt
  ovRcv_persistent : ∀ v o, Persistent (ovRcv v o) := by intros; infer_instance
  encIn : I → List w8
  encOut : O → List w8
  encIn_len : ∀ i, (encIn i).length < 2 ^ 63
  encOut_len : ∀ o, (encOut o).length < 2 ^ 63

instance RWire.ivAt_pers {GF : BundledGFunctors} {I O : Type} (W : RWire GF I O) (x : GoInterface)
    (i : I) : Persistent (W.ivAt x i) := W.ivAt_persistent x i
instance RWire.ovAt_pers {GF : BundledGFunctors} {I O : Type} (W : RWire GF I O) (v : GoInterface)
    (o : O) : Persistent (W.ovAt v o) := W.ovAt_persistent v o
instance RWire.ovRcv_pers {GF : BundledGFunctors} {I O : Type} (W : RWire GF I O) (v : GoInterface)
    (o : O) : Persistent (W.ovRcv v o) := W.ovRcv_persistent v o

/-- **The fixed-value wire**: an input `i` is the Go value `iv i`, an output `o` the value `ov o`,
their bytes those of the values (a report whose values are fixed, e.g. a string in, a bool out). -/
@[reducible] def RWire.ofValues {GF : BundledGFunctors} {I O : Type} (iv : I → GoInterface) (ov : O → GoInterface)
    (encIn : I → List w8) (encOut : GoInterface → List w8) (encIn_len : ∀ i, (encIn i).length < 2 ^ 63)
    (encOut_len : ∀ v, (encOut v).length < 2 ^ 63) : RWire GF I O where
  ivAt x i := iprop(⌜x = iv i⌝)
  ovAt v o := iprop(⌜v = ov o⌝)
  ivAt_persistent _ _ := BI.pure_persistent _
  ovAt_persistent _ _ := BI.pure_persistent _
  encIn := encIn
  encOut o := encOut (ov o)
  encIn_len := encIn_len
  encOut_len o := encOut_len (ov o)

/-- A node's service (see the file header): its wire, the answers to an input `i` that are not
outputs (`unkAns i v`: fixed Go values, a store's unknown output) and their bytes (`encUnk v`), and
the update a slot hands to the far side for `i` and the dialer's continuation `Φ`. -/
structure RSvc (GF : BundledGFunctors) (I O : Type) extends RWire GF I O where
  unkAns : I → GoInterface → Prop
  encUnk : GoInterface → List w8
  encUnk_len : ∀ v, (encUnk v).length < 2 ^ 63
  upd : I → (O → IProp GF) → IProp GF
  /-- What the dialer's `DecOut` returns on an unknown answer's bytes (`encUnk v`, `unkAns i v`), as
  the receiving side describes it (persistent; by default an answer that is not an output: the
  value itself, for a store whose unknown output is a fixed Go value). A store whose unknown output
  holds memory (kvremote's `Output{Err: true}`, whose decoding has fresh slices) sets it, as `ovRcv`
  for the outputs. -/
  unkRcv : I → GoInterface → IProp GF := fun i v => iprop(⌜unkAns i v⌝)
  unkRcv_persistent : ∀ i v, Persistent (unkRcv i v) := by intros; infer_instance

instance RSvc.unkRcv_pers {GF : BundledGFunctors} {I O : Type} (S : RSvc GF I O) (i : I)
    (v : GoInterface) : Persistent (S.unkRcv i v) := S.unkRcv_persistent i v

/-- **The far side's base store** (see the file header), over its wire (`toRWire`: which Go values
describe its inputs and outputs, `ivAt x i`/`ovAt v o`/`ovRcv v o`, persistent and possibly reading
memory, and their bytes `encIn i`/`encOut o`, functions of the model values). The store's inputs are
the wire's `I`; the base store `B` and the pending-writes model read them as the model's `J`, through
`mi` (the identity for a store whose model is written over its wire inputs: the default). The unknown
output of an input is a fixed Go value `unk i`, its bytes `encUnk (unk i)`. `good` is what every
state the far side holds satisfies (`sysState_good`; by default nothing): the model need agree with
`B` only at such states (`PendDec`). A store whose inputs and outputs are fixed Go values is
`RVals.toR` (the `⌜x = iv i⌝` instance). -/
structure RBase (GF : BundledGFunctors) (St J I O : Type) extends RWire GF I O where
  B : EtcdGrove.linkv.PendSpec St J O
  mi : I → J := by exact fun i => i
  sysState : St → IProp GF
  good : St → Prop := fun _ => True
  sysState_good : ∀ st, sysState st ⊢ iprop(⌜good st⌝) := by
    intro _; exact Iris.BI.pure_intro trivial
  Eop : CoPset
  unk : I → GoInterface
  encUnk : GoInterface → List w8
  encUnk_len : ∀ v, (encUnk v).length < 2 ^ 63
  reads_stay : ∀ j st, B.isWrite j = false → (B.step j st).1 = st
  /-- The outputs the far side may answer to `j` at `st` (its state then steps to `(B.step j st).1`
  whatever the answer). By default the step's output: a store whose answer is a function of its
  state. A store whose answer is relational sets it (etcd's range sorted by a target other than the
  key, whose ties Go's `sort.Sort` orders in any way, `txn.srvRangeOk`). -/
  ansOk : J → St → O → Prop := fun j st o => o = (B.step j st).2
  /-- What the dialer's `DecOut` returns on the unknown output's bytes (`encUnk (unk i)`), persistent:
  by default that value itself; the unknown output `unk i` is one (`unkRcv_unk`). An owned store sets
  it (kvremote: a boxed `Output` holding the unknown output's model, whose slices `DecOut` allocates). -/
  unkRcv : I → GoInterface → IProp GF := fun i v => iprop(⌜v = unk i⌝)
  unkRcv_persistent : ∀ i v, Persistent (unkRcv i v) := by intros; infer_instance
  unkRcv_unk : ∀ i, ⊢ unkRcv i (unk i) := by intro _; exact Iris.BI.pure_intro rfl

instance RBase.unkRcv_pers {GF : BundledGFunctors} {St J I O : Type} (R : RBase GF St J I O) (i : I)
    (v : GoInterface) : Persistent (R.unkRcv i v) := R.unkRcv_persistent i v

/-- **A store whose inputs and outputs are fixed Go values** (the `⌜x = iv i⌝` instance of `RBase`,
`RVals.toR`): an input `i` is the Go value `iv i`, an output `o` the value `ov o`, an input's unknown
output `unk i`; the bytes are those of the values (`encOut`, on outputs and unknown outputs alike).
**A twin**, kept for the pure users' existing proofs: to be retired when those proofs move to
the owned forms (coordinator-E, #84 7454673676). -/
structure RVals (GF : BundledGFunctors) (St J I O : Type) where
  B : EtcdGrove.linkv.PendSpec St J O
  mi : I → J := by exact fun i => i
  sysState : St → IProp GF
  good : St → Prop := fun _ => True
  sysState_good : ∀ st, sysState st ⊢ iprop(⌜good st⌝) := by
    intro _; exact Iris.BI.pure_intro trivial
  Eop : CoPset
  iv : I → GoInterface
  ov : O → GoInterface
  unk : I → GoInterface
  encIn : I → List w8
  encOut : GoInterface → List w8
  reads_stay : ∀ j st, B.isWrite j = false → (B.step j st).1 = st
  encIn_len : ∀ i, (encIn i).length < 2 ^ 63
  encOut_len : ∀ v, (encOut v).length < 2 ^ 63

/-- A value a fixed-value store may answer: an output, or an input's unknown output. -/
def RVals.outOk {GF : BundledGFunctors} {St J I O : Type} (R : RVals GF St J I O) (v : GoInterface) :
    Prop :=
  (∃ o, v = R.ov o) ∨ (∃ i, v = R.unk i)

/-- **The fixed-value store** (the `⌜x = iv i⌝` instance): its wire is `RWire.ofValues`, its unknown
outputs' bytes those of the values. -/
abbrev RVals.toR {GF : BundledGFunctors} {St J I O : Type} (R : RVals GF St J I O) :
    RBase GF St J I O where
  toRWire := RWire.ofValues R.iv R.ov R.encIn R.encOut R.encIn_len R.encOut_len
  B := R.B
  mi := R.mi
  sysState := R.sysState
  good := R.good
  sysState_good := R.sysState_good
  Eop := R.Eop
  unk := R.unk
  encUnk := R.encOut
  encUnk_len := R.encOut_len
  reads_stay := R.reads_stay

/-- The bytes `Do`'s second prophecy says (its values: a count `n`, then the bytes, each as a
`uint64`): the first `n` values after the count, as bytes. -/
def prophBytes : List w64 → List w8
  | [] => []
  | n :: t => (t.take (uint.nat n)).map (fun x => W8 (uint.Z x))

theorem prophBytes_eq (l : List w8) (n : w64) (r : List w64) (hn : uint.nat n = l.length) :
    prophBytes (n :: (l.map (fun b => W64 (uint.Z b)) ++ r)) = l := by
  simp only [prophBytes, hn]
  rw [List.take_left' (by simp)]
  rw [List.map_map]
  conv => rhs; rw [← List.map_id l]
  apply List.map_congr_left
  intro b _
  simp only [Function.comp_apply, id_eq]
  word

/-- A list of distinct numbers below `N` has at most `N` elements. -/
theorem nodup_lt_length : ∀ (N : Nat) (ks : List Nat), ks.Nodup → (∀ k ∈ ks, k < N) →
    ks.length ≤ N
  | 0, [], _, _ => Nat.le_refl _
  | 0, k :: _, _, h2 => absurd (h2 k List.mem_cons_self) (Nat.not_lt_zero _)
  | N + 1, ks, h1, h2 => by
    by_cases hN : N ∈ ks
    · have hl := List.length_erase_of_mem hN
      have ih := nodup_lt_length N (ks.erase N) (h1.erase N) (fun k hk => by
        rw [h1.mem_erase_iff] at hk
        have := h2 k hk.2
        omega)
      have : 0 < ks.length := List.length_pos_of_mem hN
      omega
    · have ih := nodup_lt_length N ks h1 (fun k hk => by
        have := h2 k hk
        have : k ≠ N := fun h => hN (h ▸ hk)
        omega)
      omega

end base

/-! ## Ghost names, namespaces -/

/-- The slot map's ghost name, and the call budgets (`budUnit`): `bud a` is the budget of the node at
`a` (`some N`: at most `N` calls; `none`: unbounded), `budTok a k` the ghost name of its `k`-th call's
token. -/
class RemoteGS where
  slots : GName
  bud : GoString → Option Nat
  budTok : GoString → Nat → GName

/-- A slot's ghost names: its monotone list (nothing, or the output recorded) and the dialer's
token. -/
structure SlotNames where
  d : GName
  t : GName
deriving DecidableEq

instance SlotNames.countable : Pos.Countable SlotNames :=
  .ofInjective (fun γ : SlotNames => Pos.Countable.encode (γ.d, γ.t))
    (fun a b h => by
      have h' := Pos.encode_inj h
      cases a; cases b; simp only [Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'; rfl)

/-- How many attempts `Do` makes for a read (`ReadTries`): the call budget an operation needs. -/
def readTries : Nat := 3

def remoteN : Namespace := nroot.@"remote"
def mapN : Namespace := remoteN.@"map"
def slotN (cn : Nat) : Namespace := (remoteN.@"slot").@cn

/-! ## The vocabulary -/

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [Gg : GooseGlobalGS hlc GF]

include Gg

attribute [local instance] GooseGlobalGS.gooseInvGS

variable [π : NetProtoGS] [ρ : RemoteGS]
variable {St J I O : Type} [Pos.Countable I] [Pos.Countable O] (R : RBase GF St J I O)
  (S : RSvc GF I O)

/-- **What `lin`'s commit at `st` gives the far side**: once it has its answer `o`, valid at `st`
(`R.ansOk`), `Φ o`. Persistent: a read's update may be fired several times, each firing kept by a
persistent update of the far side's client (etcd's `kv.Get`, `COMM □ Q σ`), and the answer is chosen
after the firing (etcd sorts a range after reading it: `txn.srvRangeOk`). -/
def ansFor (i : I) (st : St) (Φ : O → IProp GF) : IProp GF :=
  iprop(□ ∀ o, ⌜R.ansOk (R.mi i) st o⌝ ={⊤ \ R.Eop}=∗ Φ o)

instance ansFor_persistent (i : I) (st : St) (Φ : O → IProp GF) :
    Persistent (ansFor R i st Φ) := by
  unfold ansFor; infer_instance

/-- **`lin`'s one-shot form**: it commits and cannot abort (see the file header). -/
def linF (i : I) (Φ : O → IProp GF) : IProp GF :=
  iprop(|={⊤ \ R.Eop, ∅}=> ∃ st, R.sysState st ∗
    (R.sysState (R.B.step (R.mi i) st).1 ={∅, ⊤ \ R.Eop}=∗ ansFor R i st Φ))

/-- **The linearization point of the base operation `i`** (see the file header): an atomic update
that steps the state, its answer chosen after the commit (`ansFor`). (Until 2026-12-06 the commit
took the answer, `linA`, which it gives: `lin_linA`.) -/
def lin (i : I) (Φ : O → IProp GF) : IProp GF :=
  iprop(AU <{ ∃∃ (st : St), R.sysState st }> @ ⊤ \ R.Eop, ∅
    <{ R.sysState (R.B.step (R.mi i) st).1, COMM ansFor R i st Φ }>)

/-- **`lin` committed with its answer** (`lin`'s form until 2026-12-06): for a far side whose answer
exists at its linearization point (`lin_linA`). -/
def linA (i : I) (Φ : O → IProp GF) : IProp GF :=
  iprop(AU <{ ∃∃ (st : St), R.sysState st }> @ ⊤ \ R.Eop, ∅
    <{ ∀∀ (o : O), ⌜R.ansOk (R.mi i) st o⌝ ∗ R.sysState (R.B.step (R.mi i) st).1, COMM Φ o }>)

omit π ρ [Pos.Countable I] [Pos.Countable O] in
/-- **Opening `lin`**: the far side gets the state `st` and either closes it unchanged, getting `lin`
back (the abort), or steps it, getting `ansFor` (the commit). -/
theorem lin_acc (i : I) (Φ : O → IProp GF) :
    lin R i Φ ⊢ |={⊤ \ R.Eop, ∅}=> ∃ st, R.sysState st ∗
      ((R.sysState st ={∅, ⊤ \ R.Eop}=∗ lin R i Φ) ∧
        (R.sysState (R.B.step (R.mi i) st).1 ={∅, ⊤ \ R.Eop}=∗ ansFor R i st Φ)) := by
  unfold lin
  iintro H
  ihave H := aupd_aacc $$ H
  unfold atomic_acc
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down] at H
  imod H with ⟨%st, Hs, H⟩
  imodintro
  iexists st
  iframe Hs
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexact H

omit π ρ [Pos.Countable I] [Pos.Countable O] in
/-- **`lin` gives its one-shot form** `linF` (its commit; the abort is dropped). -/
theorem lin_linF (i : I) (Φ : O → IProp GF) : lin R i Φ ⊢ linF R i Φ := by
  unfold linF
  iintro H
  ihave H := lin_acc R i Φ $$ H
  imod H with ⟨%st, Hs, H⟩
  imodintro
  iexists st
  iframe Hs
  icases H with ⟨-, H⟩
  iexact H

omit π ρ [Pos.Countable I] [Pos.Countable O] in
/-- **`lin` gives `linA`**: commit, then answer at once. -/
theorem lin_linA (i : I) (Φ : O → IProp GF) : lin R i Φ ⊢ linA R i Φ := by
  iintro H
  unfold linA
  iauintro
  unfold atomic_acc
  ihave H := lin_acc R i Φ $$ H
  imod H with ⟨%st, Hs, H⟩
  imodintro
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists st
  iframe Hs
  isplit
  · icases H with ⟨H, -⟩
    iexact H
  · icases H with ⟨-, H⟩
    iintro %o ⟨%ho, Hs⟩
    imod H $$ Hs with #Ha
    iunfold ansFor at Ha
    iapply Ha $$ %o %ho

/-- **`linF` at a store answering its step's output** (the default `ansOk`): the commit at
`(R.B.step j st).2`, `linF`'s form before relational answers. **A twin**, kept for the far sides'
existing proofs of the 9 parts (`lin_linFD`). **To be retired**, together with `RVals`/`PendDecV`,
once the 9 parts move to the relational form (`linF`, `PendDec`): coordinator-E, issue 84
comment 7456369126. -/
def linFD (i : I) (Φ : O → IProp GF) : IProp GF :=
  iprop(|={⊤ \ R.Eop, ∅}=> ∃ st, R.sysState st ∗
    (R.sysState (R.B.step (R.mi i) st).1 ={∅, ⊤ \ R.Eop}=∗ Φ (R.B.step (R.mi i) st).2))

omit π ρ [Pos.Countable I] [Pos.Countable O] in
/-- `lin` gives `linFD` at a store whose step's output is an answer (by default, `rfl`). -/
theorem lin_linFD (i : I) (Φ : O → IProp GF)
    (hdet : ∀ j st, R.ansOk j st (R.B.step j st).2 := by intro _ _; rfl) :
    lin R i Φ ⊢ linFD R i Φ := by
  unfold linFD
  iintro H
  ihave H := lin_linF R i Φ $$ H
  unfold linF
  imod H with ⟨%st, Hs, H⟩
  imodintro
  iexists st
  iframe Hs
  iintro Hs
  imod H $$ Hs with #Ha
  iunfold ansFor at Ha
  iapply Ha $$ %_ %(hdet (R.mi i) st)

omit π ρ [Pos.Countable I] [Pos.Countable O] in
/-- **A read's update, persistently, is an atomic update**: aborting it fires it at the same state
(`reads_stay`), and drops what the firing gave. -/
theorem linF_read_lin {i : I} {Φ : O → IProp GF} (hw : R.B.isWrite (R.mi i) = false) :
    □ linF R i Φ ⊢ lin R i Φ := by
  unfold lin
  iintro #H
  iauintro
  unfold atomic_acc
  unfold linF
  imod H with ⟨%st, Hs, Hc⟩
  imodintro
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists st
  iframe Hs
  isplit
  · iintro Hs
    imod Hc $$ [Hs] with -
    · rw [R.reads_stay (R.mi i) st hw]
      iexact Hs
    imodintro
    itrivial
  · iintro Hs
    iapply Hc $$ Hs

/-- **The update a slot hands to the far side**: a write's `lin` (committed at most once); a read's `lin`
persistently, which the far side may fire zero or more times (a read leaves the state unchanged,
`reads_stay`), each firing giving `Φ` of its output (the read form; `notes/specs-only/ledger.md`,
2026-11-22, "`remote.opMaybe`'s read form"). -/
def slotUpd (i : I) (Φ : O → IProp GF) : IProp GF :=
  if R.B.isWrite (R.mi i) then lin R i Φ else iprop(□ lin R i Φ)

omit π ρ in
theorem slotUpd_write {i : I} {Φ : O → IProp GF} (h : R.B.isWrite (R.mi i) = true) :
    slotUpd R i Φ = lin R i Φ := by
  simp [slotUpd, h]

omit π ρ in
theorem slotUpd_read {i : I} {Φ : O → IProp GF} (h : R.B.isWrite (R.mi i) = false) :
    slotUpd R i Φ = iprop(□ lin R i Φ) := by
  simp [slotUpd, h]

/-- **A store's service** (§28): its wire; its answers that are not outputs are its inputs' unknown
outputs; its update `slotUpd`. -/
abbrev RBase.svc : RSvc GF I O where
  toRWire := R.toRWire
  unkAns i v := v = R.unk i
  encUnk := R.encUnk
  encUnk_len := R.encUnk_len
  upd := slotUpd R
  unkRcv := R.unkRcv
  unkRcv_persistent := R.unkRcv_persistent

/-- The connection `cn` has the slot `γ`, for the input `i` (persistent). -/
def slotOf (cn : Nat) (γ : SlotNames) (i : I) : IProp GF :=
  ghostMapElem ρ.slots cn DFrac.discard (γ, i)

/-- The acceptor's share of a claimed slot. -/
def runTok (γ : SlotNames) : IProp GF := monoListAuthOwn (A := O) γ.d (1 : Qp).half []

/-- The slot `γ` recorded the output `o` (persistent). -/
def doneLb (γ : SlotNames) (o : O) : IProp GF := monoListLbOwn γ.d [o]

/-! ### Call budgets

The node at `a` has the budget `ρ.bud a`: `some N` (at most `N` calls) or `none` (unbounded). Each call
to it (each slot, one per connection) carries one of the dialer's units (`budUnit a`: the token of a
call number `k < N`, exclusive), which the far side gets with the update (`svcOp`). The far side
counts the calls it served (`budUsed a n`, from `budUsed_zero`): a unit more is a call more, at most
`N` (`budUsed_add`). The units are made at the start (`mapCtx_alloc`), `N` for each budgeted address;
the orchestrator spends `readTries` per operation (`Do`), so `Check`'s `ops` operations per client
need `ops * readTries` (`notes/remote-port-plan.md`, "Call budgets"). -/

/-- One call to the node at `a`, within its budget. -/
def budUnit (a : GoString) : IProp GF :=
  match ρ.bud a with
  | none => iprop(True)
  | some N => iprop(∃ k, ⌜k < N⌝ ∗ token (GF := GF) (ρ.budTok a k))

/-- `n` calls to the node at `a`. -/
def budUnits (a : GoString) : Nat → IProp GF
  | 0 => iprop(True)
  | n + 1 => iprop(budUnit a ∗ budUnits a n)

/-- The far side's count of the calls to `a` it served: `n`, each with its unit. -/
def budUsed (a : GoString) (n : Nat) : IProp GF :=
  match ρ.bud a with
  | none => iprop(True)
  | some N => iprop(∃ ks : List Nat, ⌜ks.length = n ∧ ks.Nodup ∧ ∀ k ∈ ks, k < N⌝ ∗
      [∗list] k ∈ ks, token (GF := GF) (ρ.budTok a k))

/-- The slot's states: the update and the call's unit, unclaimed; claimed (the acceptor's
`connFresh` in it); answered `o`, with `Φ o` or, once the dialer took it, the dialer's token. -/
def slotBody (a : GoString) (cn : Nat) (γ : SlotNames) (i : I) (Φ : O → IProp GF) : IProp GF :=
  iprop((S.upd i Φ ∗ budUnit a ∗ monoListAuthOwn (A := O) γ.d 1 []) ∨
    (connFresh (Gg := Gg) cn true ∗
      (monoListAuthOwn (A := O) γ.d (1 : Qp).half [] ∨
        ∃ o : O, monoListAuthOwn γ.d 1 [o] ∗ (Φ o ∨ token γ.t))))

/-- The slot's invariant (persistent). -/
def slotInv (a : GoString) (cn : Nat) (γ : SlotNames) (i : I) (Φ : O → IProp GF) : IProp GF :=
  inv (slotN cn) (slotBody S a cn γ i Φ)

/-- The slot map: the registered connections, each with its dialer's fresh token. -/
def mapInv : IProp GF :=
  iprop(∃ M : GMap Nat (SlotNames × I), ghostMapAuth ρ.slots 1 M ∗
    [∗map] cn ↦ _v ∈ M, connFresh (Gg := Gg) cn false)

/-- The slot map's invariant (persistent). -/
def mapCtx : IProp GF := inv mapN (mapInv (Gg := Gg) (I := I))

/-- What a dialer of `a` writes: the frame of its slot's input (the slot holding the update and
the call's unit). -/
def reqP (a : GoString) : Proto GF := fun cn W =>
  iprop(∃ (γ : SlotNames) (i : I) (Φ : O → IProp GF), ⌜W = frame (S.encIn i)⌝ ∗ slotOf cn γ i ∗
    slotInv S a cn γ i Φ)

/-- What an acceptor writes: the frame of an answer to the slot's input that is not an output, or
of an output the slot recorded. -/
def repP : Proto GF := fun cn W =>
  iprop(∃ (γ : SlotNames) (i : I), slotOf cn γ i ∗
    ((∃ v, ⌜S.unkAns i v ∧ W = frame (S.encUnk v)⌝) ∨ ∃ o, ⌜W = frame (S.encOut o)⌝ ∗ doneLb (O := O) γ o))

/-- The node at `a` serves calls of the service `S`: its address's protocols are `reqP` and `repP`
(persistent). -/
def svcAddr (a : GoString) : IProp GF := addrProto (Gg := Gg) a (reqP S a) (repP S)

/-- The node at `a` serves calls of the store `R`. -/
abbrev remoteAddr (a : GoString) : IProp GF := svcAddr (RBase.svc R) a

instance svcAddr_persistent a : Persistent (svcAddr S a) := by
  unfold svcAddr; infer_instance

instance remoteAddr_persistent a : Persistent (remoteAddr R a) := by
  unfold remoteAddr; infer_instance

instance slotOf_persistent cn γ i : Persistent (slotOf (Gg := Gg) (I := I) cn γ i) := by
  unfold slotOf; infer_instance
instance doneLb_persistent γ o : Persistent (doneLb (Gg := Gg) γ (O := O) o) := by
  unfold doneLb; infer_instance
instance slotInv_persistent a cn γ i Φ : Persistent (slotInv S a cn γ i Φ) := by
  unfold slotInv; infer_instance
instance mapCtx_persistent : Persistent (mapCtx (Gg := Gg) (I := I)) := by
  unfold mapCtx; infer_instance
instance reqP_persistent a cn W : Persistent (reqP S a cn W) := by
  unfold reqP; infer_instance
instance repP_persistent cn W : Persistent (repP S cn W) := by
  unfold repP; infer_instance

end defs

/-! ## The laws -/

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF]

include Gg

attribute [local instance] GooseGlobalGS.gooseInvGS

variable [π : NetProtoGS]
variable {I O : Type} [Pos.Countable I] [Pos.Countable O] (S : RSvc GF I O)

/-- Fresh tokens for the call numbers below `N`. -/
theorem bud_toks_alloc (N : Nat) :
    ⊢ |==> ∃ g : Nat → GName, [∗list] k ∈ List.range N, token (GF := GF) (g k) := by
  induction N with
  | zero =>
    imod token_alloc (GF := GF) with ⟨%γ, -⟩
    imodintro
    iexists fun _ => γ
    rw [List.range_zero]
    iapply BigSepL.bigSepL_nil.2
    iempintro
  | succ N ih =>
    imod ih with ⟨%g, H⟩
    imod token_alloc (GF := GF) with ⟨%γ, Ht⟩
    imodintro
    iexists fun k => if k = N then γ else g k
    rw [List.range_succ]
    iapply BigSepL.bigSepL_snoc.2
    isplitl [H]
    · iapply (BigSepL.bigSepL_mono (Φ := fun _ k => token (GF := GF) (g k)) ?_) $$ H
      intro k x hx
      have hxN : x ≠ N := by
        have := List.mem_range.1 (List.mem_of_getElem? hx)
        omega
      simp only [hxN, ↓reduceIte]
      exact .rfl
    · simp only [↓reduceIte]
      iexact Ht

/-- Fresh tokens for the call numbers below `N` of each of the distinct addresses `addrs`. -/
theorem bud_alloc (N : Nat) : ∀ addrs : List GoString, addrs.Nodup →
    ⊢ |==> ∃ f : GoString → Nat → GName,
      [∗list] a ∈ addrs, [∗list] k ∈ List.range N, token (GF := GF) (f a k)
  | [], _ => by
    imod bud_toks_alloc (GF := GF) N with ⟨%g, -⟩
    imodintro
    iexists fun _ => g
    iapply BigSepL.bigSepL_nil.2
    iempintro
  | a :: t, hnd => by
    have ha : a ∉ t := (List.nodup_cons.1 hnd).1
    imod bud_alloc N t (List.nodup_cons.1 hnd).2 with ⟨%f, H⟩
    imod bud_toks_alloc (GF := GF) N with ⟨%g, Hg⟩
    imodintro
    iexists fun b => if b = a then g else f b
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hg]
    · simp only [↓reduceIte]
      iexact Hg
    · iapply (BigSepL.bigSepL_mono
        (Φ := fun _ b => iprop([∗list] k ∈ List.range N, token (GF := GF) (f b k))) ?_) $$ H
      intro k x hx
      have hxa : x ≠ a := fun h => ha (h ▸ List.mem_of_getElem? hx)
      simp only [hxa, ↓reduceIte]
      exact .rfl

/-- The tokens of call numbers below `N` of `a`, whose budget is `N`: as many units. -/
theorem budUnits_of_toks [ρ : RemoteGS] (a : GoString) (N : Nat) (h : ρ.bud a = some N) :
    ∀ ks : List Nat, (∀ k ∈ ks, k < N) →
      ([∗list] k ∈ ks, token (GF := GF) (ρ.budTok a k)) ⊢ budUnits (Gg := Gg) a ks.length
  | [], _ => by
    iintro -
    simp only [List.length_nil, budUnits]
    itrivial
  | k :: ks, hks => by
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨Hk, H⟩
    simp only [List.length_cons, budUnits]
    isplitl [Hk]
    · simp only [budUnit, h]
      iexists k
      iframe Hk
      ipureintro; exact hks k List.mem_cons_self
    · iapply budUnits_of_toks a N h ks (fun k' hk' => hks k' (List.mem_cons_of_mem _ hk')) $$ H

/-- The slot map, empty, and the call budgets: `N` for each of the distinct addresses `addrs`, none
for the others, with the units of `addrs`. -/
theorem mapCtx_alloc (E : CoPset) (addrs : List GoString) (N : Nat) (hnd : addrs.Nodup) :
    ⊢ |={E}=> ∃ ρ : RemoteGS, ⌜∀ a, ρ.bud a = if a ∈ addrs then some N else none⌝ ∗
      mapCtx (Gg := Gg) (ρ := ρ) (I := I) ∗ [∗list] a ∈ addrs, budUnits (Gg := Gg) (ρ := ρ) a N := by
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := SlotNames × I) with ⟨%γ, H⟩
  imod bud_alloc (GF := GF) N addrs hnd with ⟨%f, Hb⟩
  let ρ : RemoteGS := ⟨γ, fun a => if a ∈ addrs then some N else none, f⟩
  imod inv_alloc mapN E (mapInv (Gg := Gg) (ρ := ρ) (I := I)) $$ [H] with #Hinv
  · inext
    unfold mapInv
    iexists ∅
    iframe H
    iapply BigSepM.bigSepM_empty.2
    itrivial
  imodintro
  iexists ρ
  isplitr
  · ipureintro; intro a; rfl
  unfold mapCtx
  iframe Hinv
  iapply (BigSepL.bigSepL_mono
    (Φ := fun _ a => iprop([∗list] k ∈ List.range N, token (GF := GF) (f a k))) ?_) $$ Hb
  intro k x hx
  have hb : ρ.bud x = some N := by
    show (if x ∈ addrs then some N else none) = some N
    rw [if_pos (List.mem_of_getElem? hx)]
  have := budUnits_of_toks (Gg := Gg) (ρ := ρ) x N hb (List.range N)
    (fun k hk => List.mem_range.1 hk)
  rw [List.length_range] at this
  exact this

variable [ρ : RemoteGS]

/-- The far side starts its count of the calls to `a` at none. -/
theorem budUsed_zero (a : GoString) : ⊢ budUsed (Gg := Gg) a 0 := by
  cases h : ρ.bud a with
  | none =>
    simp only [budUsed, h]
    itrivial
  | some N =>
    simp only [budUsed, h]
    iexists []
    isplitr
    · ipureintro; simp
    iapply BigSepL.bigSepL_nil.2
    iempintro

/-- **A call more**: the far side's count, with one more call's unit, counts one more, and stays
within the budget. -/
theorem budUsed_add (a : GoString) (n : Nat) :
    ⊢ budUsed (Gg := Gg) a n -∗ budUnit (Gg := Gg) a -∗
      budUsed (Gg := Gg) a (n + 1) ∗ ⌜∀ N, ρ.bud a = some N → n + 1 ≤ N⌝ := by
  cases h : ρ.bud a with
  | none =>
    simp only [budUsed, budUnit, h]
    iintro - -
    isplitl
    · itrivial
    · ipureintro
      first | trivial | (intro N hN; cases hN) | simp
  | some N =>
    simp only [budUsed, budUnit, h]
    iintro ⟨%ks, %hks, Hks⟩ ⟨%k, %hk, Hk⟩
    by_cases hin : k ∈ ks
    · ihave Hk' := BigSepL.bigSepL_mem (Φ := fun k => token (GF := GF) (ρ.budTok a k)) hin $$ Hks
      iexfalso
      iapply token_exclusive $$ Hk Hk'
    · have hnd : (k :: ks).Nodup := List.nodup_cons.2 ⟨hin, hks.2.1⟩
      have hlt : ∀ k' ∈ k :: ks, k' < N := by
        intro k' hk'
        rcases List.mem_cons.1 hk' with rfl | hk'
        · exact hk
        · exact hks.2.2 k' hk'
      have hlen := nodup_lt_length N (k :: ks) hnd hlt
      isplitl
      · iexists k :: ks
        isplitr
        · ipureintro
          exact ⟨by simp [hks.1], hnd, hlt⟩
        iapply BigSepL.bigSepL_cons.2
        iframe Hk Hks
      · ipureintro
        intro N' hN'
        cases hN'
        simp only [List.length_cons, hks.1] at hlen
        exact hlen

/-- An unbounded address's units are free. -/
theorem budUnits_none (a : GoString) (h : ρ.bud a = none) : ∀ n, ⊢ budUnits (Gg := Gg) a n
  | 0 => by
    simp only [budUnits]
    itrivial
  | n + 1 => by
    simp only [budUnits]
    isplitl []
    · simp only [budUnit, h]
      itrivial
    · iapply budUnits_none a h n

omit π in
theorem budUnits_succ (a : GoString) (n : Nat) :
    budUnits (Gg := Gg) a (n + 1) = iprop(budUnit (Gg := Gg) a ∗ budUnits (Gg := Gg) a n) := rfl

/-- Units split. -/
theorem budUnits_split (a : GoString) (m : Nat) : ∀ n,
    budUnits (Gg := Gg) a (n + m) ⊢ budUnits (Gg := Gg) a n ∗ budUnits (Gg := Gg) a m
  | 0 => by
    simp only [Nat.zero_add, budUnits]
    iintro H
    isplitr
    · itrivial
    · iexact H
  | n + 1 => by
    rw [show n + 1 + m = (n + m) + 1 by omega]
    simp only [budUnits]
    iintro ⟨Hu, H⟩
    ihave ⟨Hn, Hm⟩ := budUnits_split a m n $$ H
    iframe Hu Hn Hm

/-- Fewer units. -/
theorem budUnits_le (a : GoString) {m n : Nat} (h : m ≤ n) :
    budUnits (Gg := Gg) a n ⊢ budUnits (Gg := Gg) a m := by
  iintro H
  rw [show n = m + (n - m) by omega]
  ihave ⟨Hm, -⟩ := budUnits_split a (n - m) m $$ H
  iexact Hm

theorem slotOf_agree (cn : Nat) (γ γ' : SlotNames) (i i' : I) :
    ⊢ slotOf (Gg := Gg) cn γ i -∗ slotOf cn γ' i' -∗ ⌜γ = γ' ∧ i = i'⌝ := by
  unfold slotOf
  iintro H1 H2
  icases ghostMapElem_agree $$ H1 H2 with %h
  ipureintro
  exact Prod.mk.inj h

/-- **Register a connection** (its dialer, once its `Dial` succeeded): its slot, holding the
update, and the dialer's token. -/
theorem slot_register (E : CoPset) (hE : ↑mapN ⊆ E) (a : GoString) (cn : Nat) (i : I)
    (Φ : O → IProp GF) :
    ⊢ mapCtx (Gg := Gg) (I := I) -∗ connFresh (Gg := Gg) cn false -∗ S.upd i Φ -∗
      budUnit (Gg := Gg) a ={E}=∗
      ∃ γ, slotOf cn γ i ∗ slotInv S a cn γ i Φ ∗ token γ.t := by
  iintro #Hm Hf HL Hu
  imod mono_list_own_alloc (GF := GF) ([] : List O) with ⟨%γd, Hd, -⟩
  imod token_alloc (GF := GF) with ⟨%γt, Ht⟩
  unfold mapCtx
  iinv Hm with Hi Hclose
  iunfold mapInv at Hi
  icases Hi with ⟨%M, >Ha, >Hfs⟩
  -- `cn` is not registered: its dialer's fresh token is ours
  have hnone : M.lookup cn = none ∨ ∃ v, M.lookup cn = some v := by
    cases M.lookup cn with
    | none => exact .inl rfl
    | some v => exact .inr ⟨v, rfl⟩
  rcases hnone with hnone | ⟨v, hv⟩
  · imod ghost_map_insert_persist cn (⟨γd, γt⟩, i) hnone $$ Ha with ⟨Ha, #He⟩
    imod Hclose $$ [Ha Hfs Hf] with -
    · inext
      unfold mapInv
      iexists M.insert cn (⟨γd, γt⟩, i)
      iframe Ha
      iapply (BigSepM.bigSepM_insert (by rw [gmap_get?_eq]; exact hnone)).2
      iframe Hf Hfs
    imod inv_alloc (slotN cn) _ (slotBody S a cn ⟨γd, γt⟩ i Φ) $$ [HL Hu Hd] with #Hs
    · inext
      unfold slotBody
      ileft
      iframe HL Hu Hd
    imodintro
    iexists ⟨γd, γt⟩
    unfold slotOf slotInv
    iframe He Hs Ht
  · ihave Hf' := BigSepM.bigSepM_lookup (by rw [gmap_get?_eq]; exact hv) $$ Hfs
    iexfalso
    iapply connFresh_excl cn false $$ [Hf Hf']
    iframe Hf Hf'

/-- **Claim a slot** (the connection's acceptor, with its fresh token and a later credit): the
update, the call's unit, and the acceptor's share. -/
theorem slot_claim (E : CoPset) (hE : ↑(slotN cn) ⊆ E) (a : GoString) (γ : SlotNames) (i : I)
    (Φ : O → IProp GF) :
    ⊢ slotInv S a cn γ i Φ -∗ connFresh (Gg := Gg) cn true -∗ £ 1 ={E}=∗
      S.upd i Φ ∗ budUnit (Gg := Gg) a ∗ runTok (Gg := Gg) (O := O) γ := by
  iintro #Hs Hf Hlc
  unfold slotInv
  iinv Hs with Hb Hclose
  imod (lc_fupd_elim_later (PROP := IProp GF) (E := E \ ↑(slotN cn)) (P := slotBody S a cn γ i Φ)) $$ Hlc Hb with Hb
  iunfold slotBody at Hb
  icases Hb with (⟨HL, Hu, Hd⟩ | ⟨Hf', -⟩)
  · ihave ⟨Hd1, Hd2⟩ := (monoListAuthOwn_fractional (GF := GF) γ.d ([] : List O)).fractional
      (1 : Qp).half (1 : Qp).half |>.1 $$ [Hd]
    · rw [Qp.half_add_half]; iexact Hd
    imod Hclose $$ [Hf Hd1] with -
    · inext
      unfold slotBody
      iright
      iframe Hf
      ileft
      iexact Hd1
    imodintro
    unfold runTok
    iframe HL Hu Hd2
  · iexfalso
    iapply connFresh_excl cn true $$ [Hf Hf']
    iframe Hf Hf'

/-- **Answer a slot** (its acceptor, with the output `o`, `Φ o` and a later credit): the slot records `o`. -/
theorem slot_done (E : CoPset) (hE : ↑(slotN cn) ⊆ E) (a : GoString) (γ : SlotNames) (i : I)
    (Φ : O → IProp GF) (o : O) :
    ⊢ slotInv S a cn γ i Φ -∗ runTok (Gg := Gg) (O := O) γ -∗ Φ o -∗ £ 1 ={E}=∗
      doneLb (Gg := Gg) γ o := by
  iintro #Hs Hr HΦ Hlc
  unfold slotInv runTok
  iinv Hs with Hb Hclose
  imod (lc_fupd_elim_later (PROP := IProp GF) (E := E \ ↑(slotN cn)) (P := slotBody S a cn γ i Φ)) $$ Hlc Hb with Hb
  iunfold slotBody at Hb
  icases Hb with (⟨-, -, Hd⟩ | ⟨Hf, (Hd | ⟨%o', Hd, -⟩)⟩)
  · icases monoListAuthOwn_agree (GF := GF) γ.d _ _ _ _ $$ Hr Hd with %h
    exfalso
    have h1 := h.1
    simp only [Qp.le_iff, Qp.val_add, Qp.val_half, Qp.val_one] at h1
    grind
  · ihave Hd := (monoListAuthOwn_fractional (GF := GF) γ.d ([] : List O)).fractional
      (1 : Qp).half (1 : Qp).half |>.2 $$ [Hr Hd]
    · iframe Hr Hd
    rw [Qp.half_add_half]
    imod monoListAuthOwn_update [o] (List.nil_prefix) $$ Hd with ⟨Hd, #Hlb⟩
    imod Hclose $$ [Hf Hd HΦ] with -
    · inext
      unfold slotBody
      iright
      iframe Hf
      iright
      iexists o
      iframe Hd
      ileft
      iexact HΦ
    imodintro
    unfold doneLb
    iexact Hlb
  · icases monoListAuthOwn_agree (GF := GF) γ.d _ _ _ _ $$ Hr Hd with %h
    exfalso
    have h1 := h.1
    simp only [Qp.le_iff, Qp.val_add, Qp.val_half, Qp.val_one] at h1
    grind

/-- **Take a slot's answer** (its dialer, with its token, the slot's record of `o` and a later
credit): `Φ o`. -/
theorem slot_take (E : CoPset) (hE : ↑(slotN cn) ⊆ E) (a : GoString) (γ : SlotNames) (i : I)
    (Φ : O → IProp GF) (o : O) :
    ⊢ slotInv S a cn γ i Φ -∗ token (GF := GF) γ.t -∗ doneLb (Gg := Gg) γ o -∗ £ 1 ={E}=∗ Φ o := by
  iintro #Hs Ht #Hlb Hlc
  unfold slotInv doneLb
  iinv Hs with Hb Hclose
  imod (lc_fupd_elim_later (PROP := IProp GF) (E := E \ ↑(slotN cn)) (P := slotBody S a cn γ i Φ)) $$ Hlc Hb with Hb
  iunfold slotBody at Hb
  icases Hb with (⟨-, -, Hd⟩ | ⟨Hf, (Hd | ⟨%o', Hd, (HΦ | Ht')⟩)⟩)
  · icases mono_list_auth_lb_valid (GF := GF) γ.d _ _ _ $$ Hd Hlb with %h
    exfalso
    have := List.prefix_nil.mp h.2
    simp at this
  · icases mono_list_auth_lb_valid (GF := GF) γ.d _ _ _ $$ Hd Hlb with %h
    exfalso
    have := List.prefix_nil.mp h.2
    simp at this
  · icases mono_list_auth_lb_valid (GF := GF) γ.d _ _ _ $$ Hd Hlb with %h
    have ho : o = o' := by
      have := h.2
      rw [List.cons_prefix_cons] at this
      exact this.1
    subst ho
    imod Hclose $$ [Hf Hd Ht] with -
    · inext
      unfold slotBody
      iright
      iframe Hf
      iright
      iexists o
      iframe Hd
      iright
      iexact Ht
    imodintro
    iexact HΦ
  · iexfalso
    iapply token_exclusive $$ Ht Ht'

/-- A dialer's request, read whole by the acceptor: the frame of the slot's input. -/
theorem req_read (a : GoString) (cn : Nat) (bd : List w8) (hbd : bd.length < 2 ^ 63) :
    protoPrefix (reqP (Gg := Gg) S a) cn (frame bd) ⊢
      ∃ (γ : SlotNames) (i : I) (Φ : O → IProp GF), ⌜bd = S.encIn i⌝ ∗ slotOf (Gg := Gg) cn γ i ∗
        slotInv S a cn γ i Φ := by
  unfold protoPrefix
  iintro (%h | ⟨%ext, %hext, #HP⟩)
  · exfalso
    have := congrArg List.length h
    simp [frame_length] at this
  · unfold reqP
    icases HP with ⟨%γ, %i, %Φ, %he, #Hso, #Hs⟩
    subst he
    iexists γ, i, Φ
    iframe Hso Hs
    ipureintro
    exact frame_prefix_eq hbd (S.encIn_len i) hext

/-- An acceptor's reply, read whole by the dialer of the slot `γ` of `i`: the frame of an answer to
`i` that is not an output, or of an output the slot recorded. -/
theorem rep_read (cn : Nat) (γ : SlotNames) (i : I) (bd : List w8) (hbd : bd.length < 2 ^ 63) :
    ⊢ slotOf (Gg := Gg) cn γ i -∗ protoPrefix (repP (Gg := Gg) S) cn (frame bd) -∗
      ((∃ v, ⌜S.unkAns i v ∧ bd = S.encUnk v⌝) ∨ ∃ o, ⌜bd = S.encOut o⌝ ∗ doneLb (Gg := Gg) γ o) := by
  unfold protoPrefix
  iintro #Hso (%h | ⟨%ext, %hext, #HP⟩)
  · exfalso
    have := congrArg List.length h
    simp [frame_length] at this
  · unfold repP
    icases HP with ⟨%γ', %i', #Hso', (⟨%v, %Hv⟩ | ⟨%o, %he, #Hlb⟩)⟩
    · obtain ⟨Hu, he⟩ := Hv
      subst he
      icases slotOf_agree cn γ γ' i i' $$ Hso Hso' with %h
      obtain ⟨rfl, rfl⟩ := h
      ileft
      ipureintro
      exact ⟨v, Hu, frame_prefix_eq hbd (S.encUnk_len v) hext⟩
    · subst he
      icases slotOf_agree cn γ γ' i i' $$ Hso Hso' with %h
      obtain ⟨rfl, rfl⟩ := h
      iright
      iexists o
      iframe Hlb
      ipureintro
      exact frame_prefix_eq hbd (S.encOut_len o) hext

end laws

/-! ## The codec, the far side's operation -/

section ops
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [ρ : RemoteGS]
variable {St J I O : Type} [Pos.Countable I] [Pos.Countable O] (R : RBase GF St J I O)
  (S : RSvc GF I O)

/-- `cd`'s functions compute `S`'s encodings and decodings (persistent): all the serving side and
`Report` use of a codec (§28). `EncIn` of a value describing `i` (`S.ivAt x i`, which may read memory)
gives `i`'s bytes; `EncOut` of a value describing an output `o` gives `o`'s. A decoder may refuse
an encoding; when it accepts, it returns a value describing the model value encoded (`DecOut`: as the
receiving side describes it, `S.ovRcv`). An answer that
is not an output (`S.unkAns i v`) is a fixed value: its bytes are `S.encUnk v`, and its decoding
returns a value the receiving side describes as unknown (`S.unkRcv i`: by default `v` itself). -/
def wireOk (cd : remote.Codec) : IProp GF :=
  iprop((∀ (x : GoInterface) (i : I), {{ S.ivAt x i }} (App (Val #cd.EncIn') (Val #x))
      {{ (b : GoSlice), RET #b; b ↦* S.encIn i }}) ∗
    (∀ (i : I) (b : GoSlice) (dq : DFrac), {{ b ↦*{dq} S.encIn i }} (App (Val #cd.DecIn') (Val #b))
      {{ (x : GoInterface) (ok : Bool), RET (PairV #x #ok); ⌜ok = true⌝ -∗ S.ivAt x i }}) ∗
    (∀ (v : GoInterface) (o : O), {{ S.ovAt v o }} (App (Val #cd.EncOut') (Val #v))
      {{ (b : GoSlice), RET #b; b ↦* S.encOut o }}) ∗
    (∀ (o : O) (b : GoSlice) (dq : DFrac), {{ b ↦*{dq} S.encOut o }} (App (Val #cd.DecOut') (Val #b))
      {{ (x : GoInterface) (ok : Bool), RET (PairV #x #ok); ⌜ok = true⌝ -∗ S.ovRcv x o }}) ∗
    (∀ (i : I) (v : GoInterface), ⌜S.unkAns i v⌝ -∗ {{ True }} (App (Val #cd.EncOut') (Val #v))
      {{ (b : GoSlice), RET #b; b ↦* S.encUnk v }}) ∗
    (∀ (i : I) (v : GoInterface) (b : GoSlice) (dq : DFrac), ⌜S.unkAns i v⌝ -∗
      {{ b ↦*{dq} S.encUnk v }} (App (Val #cd.DecOut') (Val #b))
      {{ (x : GoInterface) (ok : Bool), RET (PairV #x #ok); ⌜ok = true⌝ -∗ S.unkRcv i x }}))

instance wireOk_persistent (cd : remote.Codec) : Persistent (wireOk (hG := hG) S cd) := by
  unfold wireOk; infer_instance

/-- `cd`'s functions compute the store `R`'s encodings and decodings (its service's wire triples,
`wireOk`), which inputs are reads (`IsRead` of a value describing `i`), an input's unknown output
(`Unknown`), and which answers are unknown ones (`IsUnknown`: `false` on a value the dialer's
`DecOut` returns for an output, `true` on one it returns for an unknown output, `R.unkRcv i`, which the
unknown output `unk i` is, `unkRcv_unk`) (persistent). -/
def codecOk (cd : remote.Codec) : IProp GF :=
  iprop(wireOk (RBase.svc (Gg := hG.goose_globalGS) R) cd ∗
    (∀ (x : GoInterface) (i : I), {{ R.ivAt x i }} (App (Val #cd.IsRead') (Val #x))
      {{ RET #(!R.B.isWrite (R.mi i)); True }}) ∗
    (∀ (x : GoInterface) (i : I), {{ R.ivAt x i }} (App (Val #cd.Unknown') (Val #x))
      {{ RET #(R.unk i); True }}) ∗
    (∀ (v : GoInterface) (o : O), {{ R.ovRcv v o }} (App (Val #cd.IsUnknown') (Val #v))
      {{ RET #false; True }}) ∗
    (∀ (i : I) (v : GoInterface), {{ R.unkRcv i v }} (App (Val #cd.IsUnknown') (Val #v))
      {{ RET #true; True }}))

instance codecOk_persistent (cd : remote.Codec) : Persistent (codecOk (hG := hG) R cd) := by
  unfold codecOk; infer_instance

/-- A store's codec is its service's (the wire's triples, §28). -/
theorem codecOk_wireOk (cd : remote.Codec) :
    codecOk (hG := hG) R cd ⊢ wireOk (RBase.svc (Gg := hG.goose_globalGS) R) cd := by
  unfold codecOk
  iintro ⟨#H, -⟩
  iexact H

/-- **A fixed-value store's codec** (the `⌜x = iv i⌝` instance's, over its values): `cd`'s functions
compute `R`'s encodings and decodings, which inputs are reads, the unknown outputs, and which outputs
are unknown ones (persistent). A decoder may refuse an encoding; when it accepts, it returns the value
encoded. It gives `codecOk R.toR` (`codecOk_ofValues`).
**A twin**, kept for the pure users' existing proofs: to be retired when those proofs move to
the owned forms (coordinator-E, #84 7454673676). -/
def codecOkV (R : RVals GF St J I O) (cd : remote.Codec) : IProp GF :=
  iprop((∀ i : I, {{ True }} (App (Val #cd.EncIn') (Val #(R.iv i)))
      {{ (b : GoSlice), RET #b; b ↦* R.encIn i }}) ∗
    (∀ (i : I) (b : GoSlice) (dq : DFrac), {{ b ↦*{dq} R.encIn i }} (App (Val #cd.DecIn') (Val #b))
      {{ (x : GoInterface) (ok : Bool), RET (PairV #x #ok); ⌜ok = true → x = R.iv i⌝ }}) ∗
    (∀ v : GoInterface, ⌜R.outOk v⌝ -∗ {{ True }} (App (Val #cd.EncOut') (Val #v))
      {{ (b : GoSlice), RET #b; b ↦* R.encOut v }}) ∗
    (∀ (v : GoInterface) (b : GoSlice) (dq : DFrac), ⌜R.outOk v⌝ -∗
      {{ b ↦*{dq} R.encOut v }} (App (Val #cd.DecOut') (Val #b))
      {{ (x : GoInterface) (ok : Bool), RET (PairV #x #ok); ⌜ok = true → x = v⌝ }}) ∗
    (∀ i : I, {{ True }} (App (Val #cd.IsRead') (Val #(R.iv i)))
      {{ RET #(!R.B.isWrite (R.mi i)); True }}) ∗
    (∀ i : I, {{ True }} (App (Val #cd.Unknown') (Val #(R.iv i)))
      {{ RET #(R.unk i); True }}) ∗
    (∀ o : O, {{ True }} (App (Val #cd.IsUnknown') (Val #(R.ov o))) {{ RET #false; True }}) ∗
    (∀ i : I, {{ True }} (App (Val #cd.IsUnknown') (Val #(R.unk i))) {{ RET #true; True }}))

instance codecOkV_persistent (R : RVals GF St J I O) (cd : remote.Codec) :
    Persistent (codecOkV (hG := hG) R cd) := by
  unfold codecOkV; infer_instance

omit ρ in
/-- **The fixed-value instance's codec**: `codecOkV R` is `R.toR`'s `codecOk`. -/
theorem codecOk_ofValues (R : RVals GF St J I O) (cd : remote.Codec) :
    codecOkV (hG := hG) R cd ⊢ codecOk R.toR cd := by
  unfold codecOkV codecOk wireOk
  simp only [RWire.ofValues]
  iintro ⟨#H1, #H2, #H3, #H4, #H5, #H6, #H7, #H8⟩
  isplitr
  · isplitr
    · iintro %x %i !> %Φ %Hx HΦ
      subst Hx
      wp_apply H1 $$ %i [] as %b Hb
      iapply HΦ $$ Hb
    isplitr
    · iintro %i %b %dq !> %Φ Hb HΦ
      wp_apply H2 $$ %i %b %dq [Hb] as %x %ok %Hx
      · iexact Hb
      iapply HΦ
      iintro %h
      ipureintro; exact Hx h
    isplitr
    · iintro %v %o !> %Φ %Hv HΦ
      subst Hv
      wp_apply H3 $$ %(R.ov o) %(Or.inl ⟨o, rfl⟩) [] as %b Hb
      iapply HΦ $$ Hb
    isplitr
    · iintro %o %b %dq !> %Φ Hb HΦ
      wp_apply H4 $$ %(R.ov o) %b %dq %(Or.inl ⟨o, rfl⟩) [Hb] as %x %ok %Hx
      · iexact Hb
      iapply HΦ
      iintro %h
      ipureintro; exact Hx h
    isplitr
    · iintro %i %v %Hv !> %Φ - HΦ
      subst Hv
      wp_apply H3 $$ %(R.unk i) %(Or.inr ⟨i, rfl⟩) [] as %b Hb
      iapply HΦ $$ Hb
    · iintro %i %v %b %dq %Hv !> %Φ Hb HΦ
      subst Hv
      wp_apply H4 $$ %(R.unk i) %b %dq %(Or.inr ⟨i, rfl⟩) [Hb] as %x %ok %Hx
      · iexact Hb
      iapply HΦ
      iintro %h
      ipureintro; exact Hx h
  isplitr
  · iintro %x %i !> %Φ %Hx HΦ
    subst Hx
    wp_apply H5 $$ %i []
    iapply HΦ
    ipureintro; trivial
  isplitr
  · iintro %x %i !> %Φ %Hx HΦ
    subst Hx
    wp_apply H6 $$ %i []
    iapply HΦ
    ipureintro; trivial
  isplitr
  · iintro %v %o !> %Φ %Hv HΦ
    subst Hv
    wp_apply H7 $$ %o []
    iapply HΦ
    ipureintro; trivial
  · iintro %i %v !> %Φ %Hv HΦ
    subst Hv
    wp_apply H8 $$ %i []
    iapply HΦ
    ipureintro; trivial

/-- **The far side's operation** `op` over the system `sys` (its resource `tok sys`) for the
service `S` at `a`: given a value `x` describing the input `i`, the update of `i` and the call's
unit (`budUnit a`), it returns a value describing an output with `Φ` of it, or an answer to `i`
that is not an output (see the file header). -/
def svcOp (a : GoString) (tok : GoInterface → IProp GF) (op : GoFunc) : IProp GF :=
  iprop(∀ (sys x : GoInterface) (i : I) (Φ : O → IProp GF),
    {{ tok sys ∗ S.ivAt x i ∗ S.upd i Φ ∗ budUnit (Gg := hG.goose_globalGS) a }}
      (App (App (Val #op) (Val #sys)) (Val #x))
    {{ (v : GoInterface), RET #v; tok sys ∗ ((∃ o, S.ovAt v o ∗ Φ o) ∨ ⌜S.unkAns i v⌝) }})

instance svcOp_persistent (a : GoString) (tok : GoInterface → IProp GF) (op : GoFunc) :
    Persistent (svcOp (hG := hG) S a tok op) := by
  unfold svcOp; infer_instance

/-- **The far side's operation** `op` over the system `sys` (its resource `tok sys`) at `a`: given
a value `x` describing the input `i`, the update of `i` and the call's unit (`budUnit a`), it either
committed it and returns a value describing the step's output with `Φ` of it, or returns `i`'s
unknown output (see the file header). -/
def opMaybe (a : GoString) (tok : GoInterface → IProp GF) (op : GoFunc) : IProp GF :=
  iprop(∀ (sys x : GoInterface) (i : I) (Φ : O → IProp GF),
    {{ tok sys ∗ R.ivAt x i ∗ slotUpd (Gg := hG.goose_globalGS) R i Φ ∗
        budUnit (Gg := hG.goose_globalGS) a }}
      (App (App (Val #op) (Val #sys)) (Val #x))
    {{ (v : GoInterface), RET #v; tok sys ∗ ((∃ o, R.ovAt v o ∗ Φ o) ∨ ⌜v = R.unk i⌝) }})

instance opMaybe_persistent (a : GoString) (tok : GoInterface → IProp GF) (op : GoFunc) :
    Persistent (opMaybe (hG := hG) R a tok op) := by
  unfold opMaybe; infer_instance

/-- A store's operation is its service's. -/
theorem opMaybe_svcOp (a : GoString) (tok : GoInterface → IProp GF) (op : GoFunc) :
    opMaybe (hG := hG) R a tok op ⊢ svcOp (RBase.svc (Gg := hG.goose_globalGS) R) a tok op := by
  unfold opMaybe svcOp
  iintro #H
  iexact H

/-- **A fixed-value store's operation** (over its values; gives `opMaybe R.toR`,
`opMaybe_ofValues`).
**A twin**, kept for the pure users' existing proofs: to be retired when those proofs move to
the owned forms (coordinator-E, #84 7454673676). -/
def opMaybeV (R : RVals GF St J I O) (a : GoString) (tok : GoInterface → IProp GF) (op : GoFunc) :
    IProp GF :=
  iprop(∀ (sys : GoInterface) (i : I) (Φ : O → IProp GF),
    {{ tok sys ∗ slotUpd (Gg := hG.goose_globalGS) R.toR i Φ ∗ budUnit (Gg := hG.goose_globalGS) a }}
      (App (App (Val #op) (Val #sys)) (Val #(R.iv i)))
    {{ (v : GoInterface), RET #v; tok sys ∗ ((∃ o, ⌜v = R.ov o⌝ ∗ Φ o) ∨ ⌜v = R.unk i⌝) }})

instance opMaybeV_persistent (R : RVals GF St J I O) (a : GoString) (tok : GoInterface → IProp GF)
    (op : GoFunc) : Persistent (opMaybeV (hG := hG) R a tok op) := by
  unfold opMaybeV; infer_instance

/-- **The fixed-value instance's operation**: `opMaybeV R` is `R.toR`'s `opMaybe`. -/
theorem opMaybe_ofValues (R : RVals GF St J I O) (a : GoString) (tok : GoInterface → IProp GF)
    (op : GoFunc) : opMaybeV (hG := hG) R a tok op ⊢ opMaybe R.toR a tok op := by
  unfold opMaybeV opMaybe
  simp only [RVals.toR, RWire.ofValues]
  iintro #H %sys %x %i %Φ
  iintro !> %Φr ⟨Htok, %Hx, Hu, Hb⟩ HΦr
  subst Hx
  wp_apply H $$ %sys %i [Htok Hu Hb] as %v ⟨Htok, Hv⟩
  · iframe Htok Hu Hb
  iapply HΦr
  iframe Htok Hv

/-! ### Reports -/

/-- **A report** (see the file header): the far side's loop, run on the input `i` with `P i` from
the dialer (what the orchestrator established before the call: a permission, a witness), answers an
output `o` with `Q i o`, its postcondition (persistent or not); the slot hands it
`P i ∗ ∀ o, Q i o -∗ Φ o`, and there is no answer but an output. -/
abbrev reportSvc (W : RWire GF I O) (P : I → IProp GF) (Q : I → O → IProp GF) : RSvc GF I O where
  toRWire := W
  unkAns _ _ := False
  encUnk _ := []
  encUnk_len _ := by simp
  upd i Φ := iprop(P i ∗ ∀ o, Q i o -∗ Φ o)

/-- **The far side's loop** `op` over the system `sys` (its resource `tok sys`) meets the report
`P`, `Q`: run on a value `x` describing `i`, with `P i`, it returns a value describing an output
`o`, with `Q i o`. -/
def reportOp (W : RWire GF I O) (P : I → IProp GF) (Q : I → O → IProp GF)
    (tok : GoInterface → IProp GF) (op : GoFunc) : IProp GF :=
  iprop(∀ (sys x : GoInterface) (i : I),
    {{ tok sys ∗ W.ivAt x i ∗ P i }} (App (App (Val #op) (Val #sys)) (Val #x))
    {{ (v : GoInterface), RET #v; tok sys ∗ ∃ o, W.ovAt v o ∗ Q i o }})

instance reportOp_persistent (W : RWire GF I O) (P : I → IProp GF) (Q : I → O → IProp GF)
    (tok : GoInterface → IProp GF) (op : GoFunc) :
    Persistent (reportOp (hG := hG) W P Q tok op) := by
  unfold reportOp; infer_instance

/-- A report's loop is its service's operation (at any address; the call's unit is dropped). -/
theorem reportOp_svcOp (W : RWire GF I O) (P : I → IProp GF) (Q : I → O → IProp GF) (a : GoString)
    (tok : GoInterface → IProp GF) (op : GoFunc) :
    reportOp (hG := hG) W P Q tok op ⊢ svcOp (reportSvc W P Q) a tok op := by
  unfold reportOp svcOp
  iintro #H %sys %x %i %Φ
  iintro !> %Φr ⟨Htok, #Hx, ⟨HP, HQ⟩, -⟩ HΦr
  wp_apply H $$ %sys %x %i [Htok HP] as %v ⟨Htok, ⟨%o, #Ho, Hq⟩⟩
  · iframe Htok Hx HP
  iapply HΦr
  iframe Htok
  ileft
  iexists o
  iframe Ho
  iapply HQ $$ Hq

end ops

end github_com.mit_pdos.etcd_grove.examples.lib.remote
end Perennial
