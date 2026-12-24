/-
`client/v3/concurrency`'s software transactional memory (`stm.go`): the vocabulary of
`Spec/go_etcd_io/etcd/client/v3/concurrency/{NewSTM,mkSTM,runSTM,stm__*,stmSerializable__*,
readSet__*,writeSet__*,...}.lean`. Lean-first (no Rocq counterpart). See `decisions.md`, "STM: a
higher-order closure spec, aborts as panics, what each isolation level gives".

**The protocol.** `NewSTM(client, apply, opts...)` runs the user's closure `apply` against an
`STM` (an interface: `Get`, `Put`, `Rev`, `Del`; `commit` and `reset` internal) that buffers
the attempt's reads (`rset`: key ↦ the `*GetResponse` of its get) and writes (`wset`: key ↦ a
put or a delete), then commits the attempt with one transaction: `If(conflicts...)`,
`Then(writes...)` (and, for the serializable levels, `Else(gets of the read keys...)`, whose
responses become the next attempt's prefetched reads). A failed commit starts a new attempt.
The conflicts (`ConflictsOk`) are, per isolation level: `SerializableSnapshot` (`0`): every read
key still has the mod revision it was read with (`isKeyCurrent`), and every written key has a
mod revision at most `first()` (the least header revision of the reads); `Serializable` (`1`) and
`RepeatableReads` (`2`): the read keys' mod revisions; `ReadCommitted` (`3`): none. The
serializable levels read at the first read's revision (`WithRev`, serializable gets), the other
two at the member's latest (serializable gets).

**The model.** An attempt's state is `STMSt`: its reads (`ReadM`: the response's header
revision, the revision `rev` of the state the get read, and the key's key-value there) and
writes (`WriteM`). Each read carries `readFact`: etcd's state at `rev` has that key-value. A
commit's success gives `stmOutcome`: a revision `R`, the state `s` the transaction ran on
(etcd's at `R - 1` if it wrote, at `R` otherwise: `txnStates`), the state `s'` it left (etcd's at
`R`), and `STMCommitted`: `s'` is `s` with the writes applied, and (all levels but
`ReadCommitted`) every read is `s`'s key-value of its key (`ReadsAgree`, from the comparisons and
the mod-revision history law `etcdState_modrev_det`).

**The STM's state** (`stmState V lvl pfx p st`, exclusive): the fields of the `*stm` (or of the
`*stmSerializable`'s embedded `stm`, and its `prefetch`) holding the attempt `st`, for the
client's prefix `pfx` (`isEtcdSTMClient`). `stmStale` is the state before `reset` (after `mkSTM`
the read and write sets are nil maps; after a failed `stmSerializable.commit` the read set is the
prefetch map). `stmMethods V lvl pfx p` (persistent) are the triples of the interface's methods,
which `mkSTM` proves for both implementations.

**The closure** (`applySpec V pfx apply Q`, persistent): for any STM (any level, any state) with
`stmMethods`, `apply` returns an error or `nil` with the attempt's state, and `nil` means the
attempt's state satisfies `Q`. `NewSTM` returns, on `nil`, a committed attempt's state `st`
with `Q st` and `stmOutcome`.

**The caller's update** (`stmUpdate`, `InvTxnUpdate.lean`). An attempt may commit and its reply be
lost, so what the caller owns of etcd's current state changes when etcd commits, not when `NewSTM`
returns: the caller gives `Pre` and, for every attempt with `Q`, an atomic update from `Pre` to
`Post` of the step the commit makes (`stmStep`). `Pre` passes from an attempt to the next while the
comparisons fail (which leaves the state unchanged).

**Aborts.** `stm.fetch` and the commits `panic(stmError{err})` on a client error, which
`runSTM`'s deferred function recovers into the returned error (`with_defer_recover:`). A panic is
an outcome of Perennial's GooseLang (`PanicV`): the specs of `fetch`, the commits, `Get`, `Rev` and
the closure say what they return or that they abort (`stmRet`: the panic `stmAbort err`,
`err ≠ nil`), and `runSTM`'s proof follows the abort to its deferred `recover()`; see
`decisions.md`.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.concurrency.InvTxnUpdate

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace concurrency

open Iris Iris.BI go_etcd_io.etcd.client.v3.concurrency go_etcd_io.etcd.api.v3

/-! ## Isolation levels -/

/-- `SerializableSnapshot` -/
abbrev isoSS : w64 := W64 0
/-- `Serializable` -/
abbrev isoS : w64 := W64 1
/-- `RepeatableReads` -/
abbrev isoRR : w64 := W64 2
/-- `ReadCommitted` -/
abbrev isoRC : w64 := W64 3

/-- The levels `mkSTM` supports (it panics on any other). -/
def isoValid (lvl : w64) : Prop := lvl = isoSS ∨ lvl = isoS ∨ lvl = isoRR ∨ lvl = isoRC

/-- The levels whose STM is a `*stmSerializable` (the others' is a `*stm`). -/
def isoSer (lvl : w64) : Bool := decide (lvl = isoSS ∨ lvl = isoS)

/-! ## The model: an attempt's reads and writes -/

/-- A read (one entry of the read set, a `*GetResponse` of a single-key get): the response
header's revision `hdr` (what `first()` takes the least of), the revision `rev` of the state the
get read, and the key's key-value there (`none`: absent). -/
structure ReadM where
  hdr : w64
  rev : w64
  kv : Option EtcdKv

/-- What a read returns (`respToValue`): the key's value, `""` if absent. -/
def ReadM.value (e : ReadM) : GoString := match e.kv with | some v => v.value | none => []

/-- The key's mod revision as read, `0` if absent (what `isKeyCurrent` compares). -/
def ReadM.modRev (e : ReadM) : w64 := match e.kv with | some v => v.modRev | none => W64 0

/-- A write (one entry of the write set): a put of a value with a lease (`0`: none), or a
delete. -/
inductive WriteM where
  | put (val : GoString) (lease : w64)
  | del

/-- What `Get` returns for a written key: the value put, `""` for a delete. -/
def WriteM.val : WriteM → GoString
  | .put v _ => v
  | .del => []

/-- The operation of the commit's `Then` for the write of `k`. -/
def WriteM.op (k : GoString) : WriteM → TxnOp
  | .put v l => .put k v l
  | .del => .delete (opDeleteModel k [])

/-- An attempt's reads and writes (the read set and the write set), and the number `n` of keys its
calls named so far (`Get(keys...)` counts its keys, `Put`, `Rev`, `Del` one each; 2026-10-30: the
size of the commit's request is bounded by it, `STMSizeOk`). -/
structure STMSt where
  reads : GMap GoString ReadM
  writes : GMap GoString WriteM
  n : Nat := 0

/-- A fresh attempt (after `reset`). -/
def STMSt.empty : STMSt := { reads := ∅, writes := ∅, n := 0 }

/-! ### The size of an attempt (2026-10-30, `notes/decisions.md`, "The STM's sizes")

`commit` sends one transaction with the read set's comparisons, the write set's comparisons and
operations, and (serializable levels) a get per read key: its request fits a gRPC message when
every key and value is at most `stmKeyMax` bytes and the attempt names at most `stmCallMax` keys
(`stmCallMax * (3 * stmKeyMax + 2 * wireSlack) ≤ 2 ^ 30`). -/

/-- The longest key or value an STM call may take: `2 ^ 20` bytes. -/
def stmKeyMax : Nat := 2 ^ 20

/-- The most keys an attempt's calls may name: `2 ^ 8`. -/
def stmCallMax : Nat := 2 ^ 8

/-- **A call naming the keys `ks` with the values `vs` fits the attempt `st`**: the count stays
within `stmCallMax`, every key and value within `stmKeyMax`. -/
def STMCallOk (st : STMSt) (ks vs : List GoString) : Prop :=
  st.n + ks.length ≤ stmCallMax ∧ (∀ k ∈ ks, k.length ≤ stmKeyMax) ∧
    ∀ v ∈ vs, v.length ≤ stmKeyMax

/-- **The attempt's sizes** (kept by `stmState`): its count within `stmCallMax`, and keys `rk` (the
read keys) and `wk` (the written keys), `rk.length + wk.length ≤ n`, each within `stmKeyMax`, as the
written values. -/
def STMSizeOk (st : STMSt) : Prop :=
  st.n ≤ stmCallMax ∧ ∃ rk wk : List GoString, rk.length + wk.length ≤ st.n ∧
    (∀ k, (st.reads !! k).isSome → k ∈ rk) ∧ (∀ k, (st.writes !! k).isSome → k ∈ wk) ∧
    (∀ k ∈ rk, k.length ≤ stmKeyMax) ∧ (∀ k ∈ wk, k.length ≤ stmKeyMax) ∧
    ∀ k w, st.writes !! k = some w → w.val.length ≤ stmKeyMax

/-- **What `stmState` keeps of an attempt**: its sizes, and that its puts attach leases of `P` (the client's view's
`lease`). -/
def STMStOk (P : w64 → Prop) (st : STMSt) : Prop :=
  STMSizeOk st ∧ ∀ (k v : GoString) (l : w64), st.writes !! k = some (.put v l) → P l

/-- The key-value of `k` in the state `s` (`none`: absent). -/
def kvAt (s : List EtcdKv) (k : GoString) : Option EtcdKv := s.find? (fun v => decide (v.key = k))

/-- The mod revision of `k` in `s`, `0` if absent (what a `ModRevision(k)` comparison reads). -/
def modRevAt (s : List EtcdKv) (k : GoString) : w64 := ((kvAt s k).map EtcdKv.modRev).getD (W64 0)

/-- `ks` lists the keys of `m`, each once (a `for range` over a map's order). -/
def MapKeysList {V : Type} (m : GMap GoString V) (ks : List GoString) : Prop :=
  ks.Nodup ∧ ∀ k, k ∈ ks ↔ (m !! k).isSome

/-- Entries of `reads` added: `(k, e)` in order (a later one for the same key wins). -/
def readsAdd (reads : GMap GoString ReadM) (l : List (GoString × ReadM)) : GMap GoString ReadM :=
  l.foldl (fun m ke => GMap.insert ke.1 ke.2 m) reads

/-! ## The commit's comparisons and operations -/

/-- `isKeyCurrent(k, resp)`: `ModRevision(k) = ` the mod revision read (`0`: absent). -/
def readCmp (k : GoString) (e : ReadM) : CmpModel := compareM (cmpKeyM .mod k) .eq (.num e.modRev)

/-- `writeSet.cmps(rev)`'s comparison of `k`: `ModRevision(k) < rev`. -/
def writeCmp (rev : w64) (k : GoString) : CmpModel := compareM (cmpKeyM .mod k) .lt (.num rev)

/-- `readSet.first()`: the least header revision of the reads (signed), `math.MaxInt64 - 1` if
there is none (or if all are larger). -/
def FirstOk (reads : GMap GoString ReadM) (f : w64) : Prop :=
  sint.Z f ≤ 2 ^ 63 - 2 ∧ (∀ k e, reads !! k = some e → sint.Z f ≤ sint.Z e.hdr) ∧
    (f = W64 (2 ^ 63 - 2) ∨ ∃ k e, reads !! k = some e ∧ f = e.hdr)

/-- `readSet.cmps()`: one `readCmp` per read, in the map's order. -/
def ReadCmpsOk (reads : GMap GoString ReadM) (ms : List CmpModel) : Prop :=
  ∃ ks, MapKeysList reads ks ∧ ms = ks.filterMap (fun k => (reads !! k).map (readCmp k))

/-- `writeSet.cmps(rev)`: one `writeCmp rev` per written key, in the map's order. -/
def WriteCmpsOk (writes : GMap GoString WriteM) (rev : w64) (ms : List CmpModel) : Prop :=
  ∃ ks, MapKeysList writes ks ∧ ms = ks.map (writeCmp rev)

/-- `writeSet.puts()`: one operation per write, in the map's order. -/
def WriteOpsOk (writes : GMap GoString WriteM) (ops : List TxnOp) : Prop :=
  ∃ ks, MapKeysList writes ks ∧ ops = ks.filterMap (fun k => (writes !! k).map (WriteM.op k))

/-- **The conflicts** (`s.conflicts()`, `mkSTM`'s closure) of the level `lvl` for the reads and
writes: `SerializableSnapshot`, the reads' comparisons and the writes' against `first() + 1`;
`Serializable`, `RepeatableReads`, the reads'; `ReadCommitted`, none. -/
def ConflictsOk (lvl : w64) (reads : GMap GoString ReadM) (writes : GMap GoString WriteM)
    (ms : List CmpModel) : Prop :=
  (lvl = isoSS ∧ ∃ f m1 m2, FirstOk reads f ∧ ReadCmpsOk reads m1 ∧
      WriteCmpsOk writes (f + W64 1) m2 ∧ ms = m1 ++ m2) ∨
    ((lvl = isoS ∨ lvl = isoRR) ∧ ReadCmpsOk reads ms) ∨
    (lvl = isoRC ∧ ms = [])

/-- Every read is the key-value of its key in the state `s`. -/
def ReadsAgree (reads : GMap GoString ReadM) (s : List EtcdKv) : Prop :=
  ∀ k e, reads !! k = some e → kvAt s k = e.kv

/-- **A committed attempt** (pure): the commit's transaction ran at revision `R` on `s` (sorted,
under `pfx`) and left `s'`: `s'` is `s` with the writes' operations applied (in the write set's
order); `R` is at least `lo` if the transaction had an operation (it is then linearizable); all
levels but `ReadCommitted`: every read is `s`'s key-value of its key; `SerializableSnapshot`:
every written key's mod revision in `s` is at most `first()`. -/
def STMCommitted (pfx : GoString) (lvl lo : w64) (st : STMSt) (R : w64) (s s' : List EtcdKv)
    (ops : List TxnOp) : Prop :=
  EtcdStateWf pfx s ∧ s' = (runOps R s ops).1 ∧ WriteOpsOk st.writes ops ∧
    (ops ≠ [] → sint.Z lo ≤ sint.Z R) ∧ 0 < sint.Z R ∧ sint.Z R < 2 ^ 63 - 1 ∧
    (lvl ≠ isoRC → ReadsAgree st.reads s) ∧
    (lvl = isoSS → ∃ f, FirstOk st.reads f ∧
      ∀ k, (st.writes !! k).isSome → sint.Z (modRevAt s k) < sint.Z (f + W64 1))

/-- The reads grow from `reads` to `reads'`, by keys of `ks` only (an entry, once there, stays). -/
def ReadsGrow (reads reads' : GMap GoString ReadM) (ks : List GoString) : Prop :=
  (∀ k e, reads !! k = some e → reads' !! k = some e) ∧
    (∀ k, (reads' !! k).isSome → (reads !! k).isSome ∨ k ∈ ks)

/-- What `Get(keys...)` did, from `st` to `st'`, returning `v`: the writes are unchanged, the
reads grow (by keys of `keys` only); for no key `""`; otherwise `v` is, for some key `k` of
`keys`, its write's value, or (not written) its read's value; the count grows by the keys. -/
def GetPost (ks : List GoString) (st : STMSt) (v : GoString) (st' : STMSt) : Prop :=
  st'.writes = st.writes ∧ ReadsGrow st.reads st'.reads ks ∧ st'.n = st.n + ks.length ∧
    (ks = [] → v = []) ∧
    (ks ≠ [] → ∃ k ∈ ks, (∃ w, st.writes !! k = some w ∧ v = w.val) ∨
      (st.writes !! k = none ∧ ∃ e, st'.reads !! k = some e ∧ v = e.value))

/-- What `Rev(k)` did, from `st` to `st'`, returning `r`: the writes are unchanged, the reads
grow (by `k` only) and hold `k`, read with mod revision `r` (`0`: absent); the count grows by one. -/
def RevPost (k : GoString) (st : STMSt) (r : w64) (st' : STMSt) : Prop :=
  st'.writes = st.writes ∧ ReadsGrow st.reads st'.reads [k] ∧ st'.n = st.n + 1 ∧
    ∃ e, st'.reads !! k = some e ∧ r = e.modRev

/-- The options of `Put(k, v, opts...)` the STM supports: `OpPut` does not panic and the
operation is a put of `k` with `v` (no `WithIgnoreValue`/`WithIgnoreLease`; a lease allowed). -/
def PutOptsOk (k v : GoString) (gs : List (OpFull → OpFull)) : Prop :=
  ¬ (opPutModel k v gs).putPanics ∧
    txnOpOf (opPutModel k v gs) = some (.put k v (opPutModel k v gs).leaseID)

/-- The options a `*stm`'s gets use (`getOpts`): none (`stmSerializable`'s first read, after a
failed commit), `WithSerializable()` (`RepeatableReads`, `ReadCommitted`), or
`WithRev(S), WithSerializable()` (the serializable levels after the first read). -/
def ReadOptsOk (gs : List (OpFull → OpFull)) : Prop :=
  gs = [] ∨ gs = [withSerializableM] ∨ ∃ S, gs = [withRevM S, withSerializableM]

/-- The options of the level `lvl`'s gets. -/
def GetOptsOk (lvl : w64) (gs : List (OpFull → OpFull)) : Prop :=
  if isoSer lvl then gs = [] ∨ ∃ S, gs = [withRevM S, withSerializableM]
  else gs = [withSerializableM]

/-! ## Options -/

/-- `stmOptions`, as the options change it: the isolation level and the keys to prefetch (the
context is any context, `stmOptionsOwn`). -/
structure STMOpts where
  iso : w64
  prefetch : List GoString

/-- What `NewSTM` starts from: `&stmOptions{ctx: c.Ctx()}`. -/
def STMOpts.init : STMOpts := { iso := W64 0, prefetch := [] }

/-- `WithIsolation(lvl)` -/
def withIsoM (lvl : w64) (o : STMOpts) : STMOpts := { o with iso := lvl }

/-- `WithPrefetch(keys...)` -/
def withPrefetchM (ks : List GoString) (o : STMOpts) : STMOpts :=
  { o with prefetch := o.prefetch ++ ks }

/-- The options' transformers applied in order (`NewSTM`'s loop). -/
def stmOptsFold (gs : List (STMOpts → STMOpts)) (o : STMOpts) : STMOpts :=
  gs.foldl (fun o g => g o) o

theorem stmOptsFold_take_succ (gs : List (STMOpts → STMOpts)) (o : STMOpts) (n : Nat)
    (g : STMOpts → STMOpts) (h : gs[n]? = some g) :
    stmOptsFold (gs.take (n + 1)) o = g (stmOptsFold (gs.take n) o) :=
  foldl_apply_take_succ gs o n g h

section addrs
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

/-- The `stm` of the STM `p` of level `lvl`: `p` itself for a `*stm`, the embedded field for a
`*stmSerializable`. -/
def stmBase (lvl : w64) (p : Loc) : Loc :=
  if isoSer lvl then structFieldRef stmSerializable go!"stm" p else p

/-- The STM `p` of level `lvl` as an `STM` interface value. -/
def stmIface (lvl : w64) (p : Loc) : GoInterfaceOk :=
  interface.mk (go.GoType.PointerType (if isoSer lvl then stmSerializable.ty else stm.ty)) #p

/-- **The STM's abort** with the client error `err`: the panic of `panic(stmError{err})` (the
`stmError` converted to `interface{}`), by `stm.fetch` and the commits, which `runSTM`'s deferred
function recovers. -/
def stmAbort (err : GoInterface) : val := PanicV #(interface.mkOk stmError.ty #(stmError.mk err))

/-- `r` is the STM's abort with a client error. -/
def stmAborted (r : val) : Prop := ∃ err, err ≠ GoInterface.nil ∧ r = stmAbort err

end addrs

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [EM : EtcdModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.concurrency.Assumptions]

/-- The `*stmOptions` `p` holds `o` (owned): its level, its prefetch keys (an owned slice, with
its capacity: `WithPrefetch` appends), and some context.
The context has no outgoing metadata (`metadata.outgoingCtxOkC`). -/
def stmOptionsOwn (p : Loc) (o : STMOpts) : IProp GF :=
  iprop(∃ (ctx : GoInterfaceOk) (cs : context.ContextDesc (IProp GF)) (sl : GoSlice),
    p ↦ ({ iso' := o.iso, ctx' := GoInterface.ok ctx, prefetch' := sl } : stmOptions) ∗
    sl ↦* o.prefetch ∗ ownSliceCap GoString sl (DFrac.own 1) ∗ context.isContext ctx cs ∗
    metadata.outgoingCtxOkC ctx)

/-- The `STMOption` closure `f` changes options modelled by `o` into `g o`. -/
def stmOptSpec (f : GoFunc) (g : STMOpts → STMOpts) : IProp GF :=
  iprop(□ ∀ (p : Loc) (o : STMOpts),
    {{ stmOptionsOwn p o }} (App (Val #f) (Val #p)) {{ RET #(); stmOptionsOwn p (g o) }})

instance stmOptSpec_persistent (f : GoFunc) (g : STMOpts → STMOpts) :
    Persistent (stmOptSpec (GF := GF) f g) := by
  unfold stmOptSpec; infer_instance

/-- The `[]STMOption` slice `sl` (read-only) holds closures with the transformers `gs`. -/
def stmOptsAt (sl : GoSlice) (gs : List (STMOpts → STMOpts)) : IProp GF :=
  iprop(∃ fs : List GoFunc, sl ↦*□ fs ∗ ⌜fs.length = gs.length⌝ ∗
    □ ∀ (i : Nat) (f : GoFunc) (g : STMOpts → STMOpts), ⌜fs[i]? = some f⌝ -∗
      ⌜gs[i]? = some g⌝ -∗ stmOptSpec f g)

instance stmOptsAt_persistent (sl : GoSlice) (gs : List (STMOpts → STMOpts)) :
    Persistent (stmOptsAt (GF := GF) sl gs) := by
  unfold stmOptsAt; infer_instance

/-! ## The client -/

/-- **The client, as an STM uses it** (persistent), whose callers see etcd's current state through
the view `V`: its `KV` answers transactions, running their caller's update (`isEtcdTxnKVU`, the
commit), and read transactions (`isEtcdReadTxnKV`, the gets), for the prefix
`pfx`; its `ctx` field holds a context (`client.Ctx()`, `NewSTM`'s default).
The context has no outgoing metadata (`metadata.outgoingCtxOkC`). -/
def isEtcdSTMClient (V : EtcdView GF) (client : Loc) (pfx : GoString) : IProp GF :=
  iprop(∃ (kv cctx : GoInterfaceOk) (ccs : context.ContextDesc (IProp GF)),
    clientKVAddr client ↦□ GoInterface.ok kv ∗ isEtcdTxnKVU V kv pfx ∗ isEtcdReadTxnKV kv pfx ∗
    structFieldRef go_etcd_io.etcd.client.v3.Client go!"ctx" client ↦□ GoInterface.ok cctx ∗
    context.isContext cctx ccs ∗ metadata.outgoingCtxOkC cctx)

instance isEtcdSTMClient_persistent (V : EtcdView GF) (client : Loc) (pfx : GoString) :
    Persistent (isEtcdSTMClient (GF := GF) V client pfx) := by
  unfold isEtcdSTMClient; infer_instance

/-! ## Reads and writes, in Go -/

/-- **A read's fact** (persistent): etcd's state at the read's revision (under `pfx`, sorted)
has the read key-value for `k` (under `pfx`). -/
def readFact (pfx k : GoString) (e : ReadM) : IProp GF :=
  iprop(∃ s : List EtcdKv, □ etcdState e.rev pfx s ∗
    ⌜EtcdStateWf pfx s ∧ kvAt s k = e.kv ∧ pfx <+: k⌝)

instance readFact_persistent (pfx k : GoString) (e : ReadM) :
    Persistent (readFact (GF := GF) pfx k e) := by
  unfold readFact; infer_instance

/-- The reads' facts. -/
def readFacts (pfx : GoString) (reads : GMap GoString ReadM) : IProp GF :=
  iprop(□ ∀ (k : GoString) (e : ReadM), ⌜reads !! k = some e⌝ -∗ readFact pfx k e)

instance readFacts_persistent (pfx : GoString) (reads : GMap GoString ReadM) :
    Persistent (readFacts (GF := GF) pfx reads) := by
  unfold readFacts; infer_instance

/-- The `*GetResponse` `p` (not nil, read-only) is the read `e` of `k`: its header has revision
`e.hdr`, its `Kvs` are the read key-value (if any), and `readFact`. -/
def readRespAt (pfx k : GoString) (p : Loc) (e : ReadM) : IProp GF :=
  iprop(⌜p ≠ null⌝ ∗ readFact pfx k e ∗
    (∃ h : Loc, structFieldRef go_etcd_io.etcd.client.v3.GetResponse go!"Header" p ↦□ h ∗
      ⌜h ≠ null⌝ ∗ structFieldRef etcdserverpb.ResponseHeader go!"Revision" h ↦□ e.hdr) ∗
    (∃ (sl : GoSlice) (ps : List Loc),
      structFieldRef go_etcd_io.etcd.client.v3.GetResponse go!"Kvs" p ↦□ sl ∗ sl ↦*□ ps ∗
      kvPtrsAt ps e.kv.toList))

instance readRespAt_persistent (pfx k : GoString) (p : Loc) (e : ReadM) :
    Persistent (readRespAt (GF := GF) pfx k p e) := by
  unfold readRespAt; infer_instance

/-- The `*pb.ResponseOp` `p` (not nil, read-only) holds a range response that is the read `e` of
`k` (what `ResponseOp.GetResponseRange` returns: `rs.add`'s entries). -/
def respOpReadAt (pfx k : GoString) (p : Loc) (e : ReadM) : IProp GF :=
  iprop(⌜p ≠ null⌝ ∗ ∃ (w rr : Loc),
    structFieldRef etcdserverpb.ResponseOp go!"Response" p ↦□
      interface.mkOk (go.GoType.PointerType etcdserverpb.ResponseOp_ResponseRange.ty) #w ∗
    structFieldRef etcdserverpb.ResponseOp_ResponseRange go!"ResponseRange" w ↦□ rr ∗
    readRespAt pfx k rr e)

instance respOpReadAt_persistent (pfx k : GoString) (p : Loc) (e : ReadM) :
    Persistent (respOpReadAt (GF := GF) pfx k p e) := by
  unfold respOpReadAt; infer_instance

/-- The map `rsMap` (key ↦ `*GetResponse`) holds the reads `reads`: the same keys, each
response its read (persistent). -/
def readsAt (pfx : GoString) (rsMap : GMap GoString Loc) (reads : GMap GoString ReadM) :
    IProp GF :=
  iprop(⌜∀ k, (rsMap !! k).isSome = (reads !! k).isSome⌝ ∗
    □ ∀ (k : GoString) (p : Loc) (e : ReadM), ⌜rsMap !! k = some p⌝ -∗ ⌜reads !! k = some e⌝ -∗
      readRespAt pfx k p e)

instance readsAt_persistent (pfx : GoString) (rsMap : GMap GoString Loc)
    (reads : GMap GoString ReadM) : Persistent (readsAt (GF := GF) pfx rsMap reads) := by
  unfold readsAt; infer_instance

/-- The `stmPut` value `sp` is the write `w` of `k` (under `pfx`): its value is `w`'s, its `Op`
the operation of `w` (persistent). -/
def writeAt (pfx k : GoString) (sp : stmPut) (w : WriteM) : IProp GF :=
  iprop(⌜sp.val' = w.val ∧ pfx <+: k⌝ ∗ ∃ o : OpFull, opFullAt sp.op' o ∗ ⌜txnOpOf o = some (w.op k)⌝)

instance writeAt_persistent (pfx k : GoString) (sp : stmPut) (w : WriteM) :
    Persistent (writeAt (GF := GF) pfx k sp w) := by
  unfold writeAt; infer_instance

/-- The map `wsMap` (key ↦ `stmPut`) holds the writes `writes` (persistent). -/
def writesAt (pfx : GoString) (wsMap : GMap GoString stmPut) (writes : GMap GoString WriteM) :
    IProp GF :=
  iprop(⌜∀ k, (wsMap !! k).isSome = (writes !! k).isSome⌝ ∗
    □ ∀ (k : GoString) (sp : stmPut) (w : WriteM), ⌜wsMap !! k = some sp⌝ -∗
      ⌜writes !! k = some w⌝ -∗ writeAt pfx k sp w)

instance writesAt_persistent (pfx : GoString) (wsMap : GMap GoString stmPut)
    (writes : GMap GoString WriteM) : Persistent (writesAt (GF := GF) pfx wsMap writes) := by
  unfold writesAt; infer_instance

/-! ## The fields of an STM -/

/-- The `stm` (struct) at `b`: its client and context (read-only), the client's contract for
`pfx` (persistent).
The context has no outgoing metadata (`metadata.outgoingCtxOkC`). -/
def stmEnv (V : EtcdView GF) (pfx : GoString) (b : Loc) : IProp GF :=
  iprop(∃ (c : Loc) (ctx : GoInterfaceOk) (cs : context.ContextDesc (IProp GF)),
    structFieldRef stm go!"client" b ↦□ c ∗ isEtcdSTMClient V c pfx ∗
    structFieldRef stm go!"ctx" b ↦□ GoInterface.ok ctx ∗ context.isContext ctx cs ∗
    metadata.outgoingCtxOkC ctx)

instance stmEnv_persistent (V : EtcdView GF) (pfx : GoString) (b : Loc) : Persistent (stmEnv (GF := GF) V pfx b) := by
  unfold stmEnv; infer_instance

/-- The read set of the `stm` at `b` (its field and its map, owned) holds `reads`. -/
def stmRsetOwn (pfx : GoString) (b : Loc) (reads : GMap GoString ReadM) : IProp GF :=
  iprop(∃ (m : Loc) (rsMap : GMap GoString Loc), structFieldRef stm go!"rset" b ↦ m ∗
    m ↦$ rsMap ∗ readsAt pfx rsMap reads)

/-- The write set of the `stm` at `b` (its field and its map, owned) holds `writes`. -/
def stmWsetOwn (pfx : GoString) (b : Loc) (writes : GMap GoString WriteM) : IProp GF :=
  iprop(∃ (m : Loc) (wsMap : GMap GoString stmPut), structFieldRef stm go!"wset" b ↦ m ∗
    m ↦$ wsMap ∗ writesAt pfx wsMap writes)

/-- The get options of the `stm` at `b` (the field owned) are closures with transformers `gs`. -/
def stmOptsOwn (b : Loc) (gs : List (OpFull → OpFull)) : IProp GF :=
  iprop(∃ sl : GoSlice, structFieldRef stm go!"getOpts" b ↦ sl ∗ optsAt sl gs)

/-- **The conflicts closure** `f` of level `lvl` for the `stm` at `b`: called with the read and
write sets, it returns their comparisons (`ConflictsOk`) and leaves them. -/
def conflictsSpec (lvl : w64) (pfx : GoString) (b : Loc) (f : GoFunc) : IProp GF :=
  iprop(□ ∀ (reads : GMap GoString ReadM) (writes : GMap GoString WriteM),
    {{ stmRsetOwn pfx b reads ∗ stmWsetOwn pfx b writes }} (App (Val #f) (Val #()))
    {{ (sl : GoSlice), RET #sl; stmRsetOwn pfx b reads ∗ stmWsetOwn pfx b writes ∗
        ∃ ms : List CmpModel, cmpsAt sl ms ∗ ⌜ConflictsOk lvl reads writes ms⌝ }})

instance conflictsSpec_persistent (lvl : w64) (pfx : GoString) (b : Loc) (f : GoFunc) :
    Persistent (conflictsSpec (GF := GF) lvl pfx b f) := by
  unfold conflictsSpec; infer_instance

/-- The conflicts field of the `stm` at `b` holds, for good, a conflicts closure of level `lvl`. -/
def stmConflictsAt (lvl : w64) (pfx : GoString) (b : Loc) : IProp GF :=
  iprop(∃ f : GoFunc, structFieldRef stm go!"conflicts" b ↦□ f ∗ conflictsSpec lvl pfx b f)

instance stmConflictsAt_persistent (lvl : w64) (pfx : GoString) (b : Loc) :
    Persistent (stmConflictsAt (GF := GF) lvl pfx b) := by
  unfold stmConflictsAt; infer_instance

/-- The prefetched reads of the `*stmSerializable` `p` (the field and its map, owned) are `pre`,
reads of some keys, as the read set's (`readsAt`). -/
def stmPreOwn (pfx : GoString) (p : Loc) (pre : GMap GoString ReadM) : IProp GF :=
  iprop(∃ (m : Loc) (preMap : GMap GoString Loc),
    structFieldRef stmSerializable go!"prefetch" p ↦ m ∗ m ↦$ preMap ∗ readsAt pfx preMap pre)

/-- A key both read and prefetched is written (`Get` moves the prefetched reads of its keys to the
read set unless one of them is written, and `Rev` fetches a key whose `Get` returned its write):
so moving a prefetched read never replaces a read. -/
def PreOk (st : STMSt) (pre : GMap GoString ReadM) : Prop :=
  ∀ k, (st.reads !! k).isSome → (pre !! k).isSome → (st.writes !! k).isSome

/-- **The STM's state** (exclusive): the STM `p` of level `lvl`, for the client's prefix `pfx`,
holds the attempt `st` (its read and write sets), get options of its level, its conflicts
closure, and (serializable levels) prefetched reads (`PreOk`). -/
def stmState (V : EtcdView GF) (lvl : w64) (pfx : GoString) (p : Loc) (st : STMSt) : IProp GF :=
  iprop(stmEnv V pfx (stmBase lvl p) ∗ stmRsetOwn pfx (stmBase lvl p) st.reads ∗
    stmWsetOwn pfx (stmBase lvl p) st.writes ∗
    (∃ gs : List (OpFull → OpFull), stmOptsOwn (stmBase lvl p) gs ∗ ⌜GetOptsOk lvl gs⌝) ∗
    stmConflictsAt lvl pfx (stmBase lvl p) ∗
    (if isoSer lvl then iprop(∃ pre, stmPreOwn pfx p pre ∗ ⌜PreOk st pre⌝) else iprop(True)) ∗
    ⌜STMStOk V.lease st⌝)

/-- **The STM's state before `reset`**: as `stmState`, but the read and write set fields hold
anything (nil maps after `mkSTM`; the prefetch map after a failed serializable commit). -/
def stmStale (V : EtcdView GF) (lvl : w64) (pfx : GoString) (p : Loc) : IProp GF :=
  iprop(stmEnv V pfx (stmBase lvl p) ∗
    (∃ m : Loc, structFieldRef stm go!"rset" (stmBase lvl p) ↦ m) ∗
    (∃ m : Loc, structFieldRef stm go!"wset" (stmBase lvl p) ↦ m) ∗
    (∃ gs : List (OpFull → OpFull), stmOptsOwn (stmBase lvl p) gs ∗ ⌜GetOptsOk lvl gs⌝) ∗
    stmConflictsAt lvl pfx (stmBase lvl p) ∗
    (if isoSer lvl then iprop(∃ pre, stmPreOwn pfx p pre) else iprop(True)))

/-! ## A committed attempt -/

/-- **What etcd does committing the attempt `st`** of level `lvl`, when it writes: at revision `R`,
from `s` to `s'` (`STMCommitted`: all levels but `ReadCommitted`, on a state that agrees with the
attempt's reads). The caller's update runs on it (`etcdUpdate`). -/
def stmStep (pfx : GoString) (lvl lo : w64) (st : STMSt) (R : w64) (s s' : List EtcdKv) : IProp GF :=
  iprop(⌜∃ ops : List TxnOp, STMCommitted pfx lvl lo st R s s' ops ∧
    txnWrote (runOps R s ops).2 = true⌝)

/-- **The caller's update for a transaction** whose attempts satisfy `Q` (persistent: one per
attempt): from `Pre` to `Post st`, for the attempt `st` that commits. -/
def stmUpdate (V : EtcdView GF) (pfx : GoString) (lvl lo : w64) (Q : STMSt → Prop) (Pre : IProp GF)
    (Post : STMSt → w64 → List EtcdKv → List EtcdKv → IProp GF) : IProp GF :=
  iprop(□ ∀ st : STMSt, ⌜Q st⌝ -∗ etcdUpdate V Pre (stmStep pfx lvl lo st) (Post st))

instance stmUpdate_persistent (V : EtcdView GF) (pfx : GoString) (lvl lo : w64) (Q : STMSt → Prop)
    (Pre : IProp GF) (Post : STMSt → w64 → List EtcdKv → List EtcdKv → IProp GF) :
    Persistent (stmUpdate V pfx lvl lo Q Pre Post) := by
  unfold stmUpdate; infer_instance

/-- **What a successful commit gives**, for the attempt `st` of level `lvl`, called
knowing that etcd has reached `lo`, with the update from `Pre` to `Post`: a revision `R`, the state
`s` the transaction ran on and the
state `s'` it left (`txnStates`: if it wrote, etcd's states at `R - 1` and `R`; otherwise `s = s'`
is etcd's state at `R`), the operations `ops` of the write set, `STMCommitted`, the reads' facts,
the response (`resp`'s header revision `R`, `Succeeded`, the puts' responses), and `Post` if it
wrote, `Pre` back otherwise. -/
def stmOutcome (pfx : GoString) (lvl lo : w64) (st : STMSt) (Pre : IProp GF)
    (Post : w64 → List EtcdKv → List EtcdKv → IProp GF) (resp : Loc) : IProp GF :=
  iprop(∃ (R : w64) (s s' : List EtcdKv) (ops : List TxnOp),
    txnStates pfx R s s' (txnWrote (runOps R s ops).2) ∗ etcdReached R ∗
    readFacts pfx st.reads ∗ ⌜STMCommitted pfx lvl lo st R s s' ops⌝ ∗
    txnRespAt resp R true ops (runOps R s ops).2 ∗
    (if txnWrote (runOps R s ops).2 then Post R s s' else Pre))

instance stmOutcome_persistent (pfx : GoString) (lvl lo : w64) (st : STMSt) (Pre : IProp GF)
    (Post : w64 → List EtcdKv → List EtcdKv → IProp GF) (resp : Loc) [Persistent Pre]
    [∀ R s s', Persistent (Post R s s')] :
    Persistent (stmOutcome (GF := GF) pfx lvl lo st Pre Post resp) := by
  have h (b : Bool) (R : w64) (s s' : List EtcdKv) :
      Persistent (if b then Post R s s' else Pre) := by cases b <;> infer_instance
  unfold stmOutcome; infer_instance

/-- **What `NewSTM` (and `runSTM`) return**, called with the update from `Pre` to `Post`: an error
(the attempt may have committed, with the caller's update); or `nil` with a committed attempt whose
state `st` satisfies the closure's `Q`. -/
def stmResult (pfx : GoString) (lvl lo : w64) (Q : STMSt → Prop) (Pre : IProp GF)
    (Post : STMSt → w64 → List EtcdKv → List EtcdKv → IProp GF) (resp : Loc)
    (err : GoInterface) : IProp GF :=
  iprop(⌜err ≠ GoInterface.nil⌝ ∨
    (⌜err = GoInterface.nil⌝ ∗ ∃ st : STMSt, ⌜Q st⌝ ∗ stmOutcome pfx lvl lo st Pre (Post st) resp))

instance stmResult_persistent (pfx : GoString) (lvl lo : w64) (Q : STMSt → Prop) (Pre : IProp GF)
    (Post : STMSt → w64 → List EtcdKv → List EtcdKv → IProp GF) (resp : Loc) (err : GoInterface)
    [Persistent Pre] [∀ st R s s', Persistent (Post st R s s')] :
    Persistent (stmResult (GF := GF) pfx lvl lo Q Pre Post resp err) := by
  unfold stmResult; infer_instance

/-! ## The interface's methods and the closure -/

/-- **An STM operation's outcome** `r`: a return `#x` with `Q x`, or the STM's abort
(`stmAborted`: a client error made `fetch` or a commit panic). -/
def stmRet {V : Type} (r : val) (Q : V → IProp GF) : IProp GF :=
  iprop((∃ x : V, ⌜r = #x⌝ ∗ Q x) ∨ ⌜stmAborted r⌝)

theorem stmRet_ret {V : Type} (x : V) (Q : V → IProp GF) : Q x ⊢ stmRet #x Q := by
  iintro H
  unfold stmRet
  ileft
  iexists x
  iframe H
  ipureintro; rfl

theorem stmRet_abort {V : Type} (err : GoInterface) (h : err ≠ GoInterface.nil)
    (Q : V → IProp GF) :
    ⊢ stmRet (PanicV #(interface.mkOk stmError.ty #(stmError.mk err))) Q := by
  unfold stmRet
  iright
  ipureintro
  exact ⟨err, h, rfl⟩

/-- **The STM's methods** (persistent): the triples of the `STM` interface's methods on the STM
`p` of level `lvl` (`stmIface`), over its state. `Get(keys...)` (keys under `pfx`): `GetPost`;
`Put(k, v, opts...)`, attaching a lease the client's view admits (`0`: none): the write set gets the put; `Rev(k)`: `RevPost`; `Del(k)`: the write set
gets the delete; `commit()`, with the caller's update of the committed attempt's step (`stmStep`):
`nil` (failed: the update did not run) or a response with `stmOutcome`, leaving the state stale; `reset()`: from a stale state, a fresh attempt. A client error aborts `Get`, `Rev` and
`commit` (`stmRet`: the panic `runSTM` recovers). Each of `Get`, `Put`, `Rev`, `Del` takes a call
that fits the attempt (`STMCallOk`: keys and values within `stmKeyMax`, the count within
`stmCallMax`) and advances the count by the keys it names. `Get`, `Rev` and `commit` call the
connection: they take a level-0 thread token and give it back (decision 1b, 2026-11-24). -/
def stmMethods (V : EtcdView GF) (lvl : w64) (pfx : GoString) (p : Loc) : IProp GF :=
  iprop(
    (□ ∀ (st : STMSt) (sl : GoSlice) (ks : List GoString),
      {{ levelTok 0 ∗ stmState V lvl pfx p st ∗ sl ↦*□ ks ∗ ⌜∀ k ∈ ks, pfx <+: k⌝ ∗
          ⌜STMCallOk st ks []⌝ }}
        (App (Val #(methods (stmIface lvl p).ty go!"Get" (stmIface lvl p).v)) (Val #sl))
      {{ (r : val), RET r; levelTok 0 ∗ stmRet r fun v : GoString => iprop(
          ∃ st', stmState V lvl pfx p st' ∗ ⌜GetPost ks st v st'⌝) }}) ∗
    (□ ∀ (st : STMSt) (k v : GoString) (sl : GoSlice) (gs : List (OpFull → OpFull)),
      {{ stmState V lvl pfx p st ∗ optsAt sl gs ∗ ⌜pfx <+: k ∧ PutOptsOk k v gs⌝ ∗
          ⌜STMCallOk st [k] [v] ∧ V.lease (opPutModel k v gs).leaseID⌝ }}
        (App (App (App (Val #(methods (stmIface lvl p).ty go!"Put" (stmIface lvl p).v))
          (Val #k)) (Val #v)) (Val #sl))
      {{ RET #(); stmState V lvl pfx p
          { st with writes := GMap.insert k (.put v (opPutModel k v gs).leaseID) st.writes,
                    n := st.n + 1 } }}) ∗
    (□ ∀ (st : STMSt) (k : GoString),
      {{ levelTok 0 ∗ stmState V lvl pfx p st ∗ ⌜pfx <+: k⌝ ∗ ⌜STMCallOk st [k] []⌝ }}
        (App (Val #(methods (stmIface lvl p).ty go!"Rev" (stmIface lvl p).v)) (Val #k))
      {{ (r : val), RET r; levelTok 0 ∗ stmRet r fun rev : w64 => iprop(
          ∃ st', stmState V lvl pfx p st' ∗ ⌜RevPost k st rev st'⌝) }}) ∗
    (□ ∀ (st : STMSt) (k : GoString),
      {{ stmState V lvl pfx p st ∗ ⌜pfx <+: k⌝ ∗ ⌜STMCallOk st [k] []⌝ }}
        (App (Val #(methods (stmIface lvl p).ty go!"Del" (stmIface lvl p).v)) (Val #k))
      {{ RET #(); stmState V lvl pfx p
          { st with writes := GMap.insert k .del st.writes, n := st.n + 1 } }}) ∗
    (□ ∀ (st : STMSt) (lo : w64) (Pre : IProp GF)
        (Post : w64 → List EtcdKv → List EtcdKv → IProp GF),
      {{ levelTok 0 ∗ stmState V lvl pfx p st ∗ etcdReached lo ∗
          Pre ∗ etcdUpdate V Pre (stmStep pfx lvl lo st) Post }}
        (App (Val #(methods (stmIface lvl p).ty go!"commit" (stmIface lvl p).v)) (Val #()))
      {{ (r : val), RET r; levelTok 0 ∗ stmRet r fun resp : Loc => iprop(stmStale V lvl pfx p ∗
          (⌜resp = null⌝ ∗ Pre ∨ ⌜resp ≠ null⌝ ∗ stmOutcome pfx lvl lo st Pre Post resp)) }}) ∗
    (□ {{ stmStale V lvl pfx p }}
        (App (Val #(methods (stmIface lvl p).ty go!"reset" (stmIface lvl p).v)) (Val #()))
      {{ RET #(); stmState V lvl pfx p STMSt.empty }}))

instance stmMethods_persistent (V : EtcdView GF) (lvl : w64) (pfx : GoString) (p : Loc) :
    Persistent (stmMethods (GF := GF) (hG := hG) V lvl pfx p) := by
  unfold stmMethods; infer_instance

/-- **The user's closure** `apply` (`func(STM) error`; persistent: `runSTM` calls it once per
attempt): on any STM with the methods' triples, from any state, it returns an error or `nil`, in
some state, and `nil` means the attempt's reads and writes satisfy `Q`; or it aborts, by a
method's abort (`stmRet`), which it does not recover. It may only use the STM through `Get`,
`Put`, `Rev`, `Del` (it has no triple of `commit`/`reset`). It starts from an attempt whose count is
at most `P` (`NewSTM`'s `WithPrefetch` keys are fetched in the attempt before the closure runs).
It is lent the caller's level-0 thread token, for the methods (decision 1b, 2026-11-24). -/
def applySpec (V : EtcdView GF) (pfx : GoString) (P : Nat) (apply : GoFunc) (Q : STMSt → Prop) : IProp GF :=
  iprop(□ ∀ (lvl : w64) (p : Loc) (st : STMSt), stmMethods V lvl pfx p -∗
    {{ levelTok 0 ∗ stmState V lvl pfx p st ∗ ⌜st.n ≤ P⌝ }}
      (App (Val #apply) (Val #(GoInterface.ok (stmIface lvl p))))
    {{ (r : val), RET r; levelTok 0 ∗ stmRet r fun err : GoInterface => iprop(
        ∃ st', stmState V lvl pfx p st' ∗ ⌜err = GoInterface.nil → Q st'⌝) }})

instance applySpec_persistent (V : EtcdView GF) (pfx : GoString) (P : Nat) (apply : GoFunc) (Q : STMSt → Prop) :
    Persistent (applySpec (GF := GF) (hG := hG) V pfx P apply Q) := by
  unfold applySpec; infer_instance

end defs

/-! ## The attempt's sizes (pure, 2026-10-30) -/

theorem STMSizeOk_empty : STMSizeOk STMSt.empty :=
  ⟨by simp [STMSt.empty, stmCallMax], [], [], by simp [STMSt.empty],
    by simp [STMSt.empty], by simp [STMSt.empty], by simp, by simp, by simp [STMSt.empty]⟩

/-- Reads by a call naming `ks` (the reads grow by keys of `ks` only). -/
theorem STMSizeOk_reads {st : STMSt} {ks : List GoString} {reads' : GMap GoString ReadM}
    (hsz : STMSizeOk st) (hc : STMCallOk st ks []) (hg : ReadsGrow st.reads reads' ks) :
    STMSizeOk { reads := reads', writes := st.writes, n := st.n + ks.length } := by
  obtain ⟨-, rk, wk, hl, hr, hw, hrk, hwk, hv⟩ := hsz
  obtain ⟨hn, hks, -⟩ := hc
  refine ⟨hn, rk ++ ks, wk, ?_, ?_, hw, ?_, hwk, hv⟩
  · simp only [List.length_append]; omega
  · intro k hk
    rcases hg.2 k hk with h | h
    · exact List.mem_append_left _ (hr k h)
    · exact List.mem_append_right _ h
  · intro k hk
    rcases List.mem_append.1 hk with h | h
    · exact hrk k h
    · exact hks k h

/-- A write of `k` by a call naming it. -/
theorem STMSizeOk_write {st : STMSt} {k : GoString} {w : WriteM} (hsz : STMSizeOk st)
    (hn : st.n + 1 ≤ stmCallMax) (hk : k.length ≤ stmKeyMax) (hv : w.val.length ≤ stmKeyMax) :
    STMSizeOk { st with writes := GMap.insert k w st.writes, n := st.n + 1 } := by
  obtain ⟨-, rk, wk, hl, hr, hw, hrk, hwk, hvs⟩ := hsz
  refine ⟨hn, rk, k :: wk, ?_, hr, ?_, hrk, ?_, ?_⟩
  · simp only [List.length_cons]; omega
  · intro k' hk'
    by_cases h : k' = k
    · subst h; exact List.mem_cons_self ..
    · rw [GMap.lookup_insert_ne _ _ (Ne.symm h)] at hk'
      exact List.mem_cons_of_mem _ (hw k' hk')
  · intro k' hk'
    rcases List.mem_cons.1 hk' with h | h
    · subst h; exact hk
    · exact hwk k' h
  · intro k' w' hk'
    by_cases h : k' = k
    · subst h; rw [GMap.lookup_insert] at hk'; cases hk'; exact hv
    · rw [GMap.lookup_insert_ne _ _ (Ne.symm h)] at hk'; exact hvs k' w' hk'

/-- `Put`'s write, by a call that fits. -/
theorem STMSizeOk_put {st : STMSt} {k v : GoString} (l : w64) (hsz : STMSizeOk st)
    (hc : STMCallOk st [k] [v]) :
    STMSizeOk { st with writes := GMap.insert k (.put v l) st.writes, n := st.n + 1 } :=
  STMSizeOk_write hsz (by simpa using hc.1) (hc.2.1 k (List.mem_singleton_self _))
    (hc.2.2 v (List.mem_singleton_self _))

/-- `Del`'s write, by a call that fits. -/
theorem STMSizeOk_del {st : STMSt} {k : GoString} (hsz : STMSizeOk st)
    (hc : STMCallOk st [k] []) :
    STMSizeOk { st with writes := GMap.insert k .del st.writes, n := st.n + 1 } :=
  STMSizeOk_write hsz (by simpa using hc.1) (hc.2.1 k (List.mem_singleton_self _))
    (by simp [WriteM.val])

theorem STMStOk_empty (P : w64 → Prop) : STMStOk P STMSt.empty :=
  ⟨STMSizeOk_empty, fun k v l h => by
    rw [show STMSt.empty.writes = (∅ : GMap GoString WriteM) from rfl, GMap.lookup_empty] at h; cases h⟩

theorem STMStOk_reads {P : w64 → Prop} {st : STMSt} {ks : List GoString} {reads' : GMap GoString ReadM}
    (h : STMStOk P st) (hc : STMCallOk st ks []) (hg : ReadsGrow st.reads reads' ks) :
    STMStOk P { reads := reads', writes := st.writes, n := st.n + ks.length } :=
  ⟨STMSizeOk_reads h.1 hc hg, h.2⟩

theorem STMStOk_put {P : w64 → Prop} {st : STMSt} {k v : GoString} {l : w64} (h : STMStOk P st)
    (hc : STMCallOk st [k] [v]) (hl : P l) :
    STMStOk P { st with writes := GMap.insert k (.put v l) st.writes, n := st.n + 1 } := by
  refine ⟨STMSizeOk_put l h.1 hc, fun k' v' l' h' => ?_⟩
  by_cases hk : k = k'
  · subst hk
    rw [GMap.lookup_insert] at h'
    cases h'; exact hl
  · rw [GMap.lookup_insert_ne _ _ hk] at h'
    exact h.2 _ _ _ h'

theorem STMStOk_del {P : w64 → Prop} {st : STMSt} {k : GoString} (h : STMStOk P st) (hc : STMCallOk st [k] []) :
    STMStOk P { st with writes := GMap.insert k .del st.writes, n := st.n + 1 } := by
  refine ⟨STMSizeOk_del h.1 hc, fun k' v' l' h' => ?_⟩
  by_cases hk : k = k'
  · subst hk
    rw [GMap.lookup_insert] at h'
    cases h'
  · rw [GMap.lookup_insert_ne _ _ hk] at h'
    exact h.2 _ _ _ h'

/-- A sum over a list, each term at most `B`. -/
theorem sum_map_le_mul {α : Type _} (l : List α) (f : α → Nat) (B : Nat)
    (h : ∀ x ∈ l, f x ≤ B) : (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have := h a (List.mem_cons_self ..)
    have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

/-- A sum over a `filterMap`, each term of an element's image at most `B`. -/
theorem sum_filterMap_le_mul {α β : Type _} (l : List α) (g : α → Option β) (f : β → Nat)
    (B : Nat) (h : ∀ x ∈ l, ∀ y, g x = some y → f y ≤ B) :
    ((l.filterMap g).map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.filterMap_cons, List.length_cons, Nat.succ_mul]
    cases hg : g a with
    | none => simp only; omega
    | some y =>
      simp only [List.map_cons, List.sum_cons]
      have := h a (List.mem_cons_self ..) y hg
      omega

/-- The keys of a map in the domain of the attempt's keys: no more of them. -/
theorem mapKeys_length_le {V : Type} {m : GMap GoString V} {ks rk : List GoString}
    (hm : MapKeysList m ks) (h : ∀ k, (m !! k).isSome → k ∈ rk) : ks.length ≤ rk.length :=
  List.Nodup.length_le_of_subset hm.1 (fun k hk => h k ((hm.2 k).1 hk))

/-- A comparison of `readCmp` or `writeCmp`. -/
theorem cmpWireLen_readCmp (k : GoString) (e : ReadM) :
    cmpWireLen (readCmp k e) = k.length + wireSlack := by
  simp [cmpWireLen, readCmp, compareM, cmpKeyM]

theorem cmpWireLen_writeCmp (rev : w64) (k : GoString) :
    cmpWireLen (writeCmp rev k) = k.length + wireSlack := by
  simp [cmpWireLen, writeCmp, compareM, cmpKeyM]

theorem wireLen_writeOp (k : GoString) (w : WriteM) :
    (w.op k).wireLen ≤ k.length + w.val.length + wireSlack := by
  cases w with
  | put v l => simp [WriteM.op, WriteM.val, TxnOp.wireLen]
  | del =>
    simp [WriteM.op, WriteM.val, TxnOp.wireLen, opWireLen, opDeleteModel, opFold,
      OpFull.deleteInit, OpFull.newOp, OpModel.zero]

theorem wireLen_keyOp (k : GoString) : (TxnOp.get (keyOp k)).wireLen = k.length + wireSlack := by
  simp [TxnOp.wireLen, opWireLen, keyOp, opGetModel, opFold, OpFull.getInit, OpFull.newOp,
    OpModel.zero]

/-- **The commit's request fits a gRPC message**: the conflicts' comparisons, the write set's
operations and (serializable levels) a get per read key, for an attempt within its sizes. -/
theorem stmCommit_size {lvl : w64} {st : STMSt} {ms : List CmpModel} {ops es : List TxnOp}
    (hsz : STMSizeOk st) (hms : ConflictsOk lvl st.reads st.writes ms)
    (hops : WriteOpsOk st.writes ops)
    (hes : es = [] ∨ ∃ ks, MapKeysList st.reads ks ∧ es = (ks.map keyOp).map TxnOp.get) :
    txnSizeOk { cmps := ms, thenOps := ops, elseOps := es } := by
  obtain ⟨hn, rk, wk, hl, hr, hw, hrk, hwk, hv⟩ := hsz
  have hN : stmKeyMax = 2 ^ 20 := rfl
  have hM : stmCallMax = 2 ^ 8 := rfl
  have hS : wireSlack = 256 := rfl
  -- the read keys' comparisons
  have hR : ∀ m1, ReadCmpsOk st.reads m1 → (m1.map cmpWireLen).sum ≤ rk.length * (stmKeyMax + wireSlack) := by
    rintro m1 ⟨ks1, hk1, rfl⟩
    have h1 := sum_filterMap_le_mul ks1 (fun k => (st.reads !! k).map (readCmp k)) cmpWireLen (stmKeyMax + wireSlack) (by
      intro k hk c hc
      obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hc
      rw [cmpWireLen_readCmp]
      have := hrk k (hr k (by rw [he]; rfl)); omega)
    have := mapKeys_length_le hk1 hr
    exact Nat.le_trans h1 (Nat.mul_le_mul_right _ this)
  have hW : ∀ rev m2, WriteCmpsOk st.writes rev m2 → (m2.map cmpWireLen).sum ≤ wk.length * (stmKeyMax + wireSlack) := by
    rintro rev m2 ⟨ks2, hk2, rfl⟩
    rw [List.map_map]
    have h1 := sum_map_le_mul ks2 (cmpWireLen ∘ writeCmp rev) (stmKeyMax + wireSlack) (by
      intro k hk
      simp only [Function.comp, cmpWireLen_writeCmp]
      have := hwk k (hw k ((hk2.2 k).1 hk)); omega)
    have := mapKeys_length_le hk2 hw
    exact Nat.le_trans h1 (Nat.mul_le_mul_right _ this)
  have hC : (ms.map cmpWireLen).sum ≤ (rk.length + wk.length) * (stmKeyMax + wireSlack) := by
    rw [Nat.add_mul]
    rcases hms with ⟨-, f, m1, m2, -, h1, h2, rfl⟩ | ⟨-, h1⟩ | ⟨-, rfl⟩
    · rw [List.map_append, List.sum_append]
      have := hR m1 h1; have := hW _ m2 h2; omega
    · have := hR ms h1; omega
    · simp
  have hO : (ops.map TxnOp.wireLen).sum ≤ wk.length * (2 * stmKeyMax + wireSlack) := by
    obtain ⟨ks2, hk2, rfl⟩ := hops
    have h1 := sum_filterMap_le_mul ks2 (fun k => (st.writes !! k).map (WriteM.op k)) TxnOp.wireLen (2 * stmKeyMax + wireSlack) (by
      intro k hk o ho
      obtain ⟨w, hw', rfl⟩ := Option.map_eq_some_iff.1 ho
      have := wireLen_writeOp k w
      have := hwk k (hw k (by rw [hw']; rfl))
      have := hv k w hw'
      omega)
    have := mapKeys_length_le hk2 hw
    exact Nat.le_trans h1 (Nat.mul_le_mul_right _ this)
  have hE : (es.map TxnOp.wireLen).sum ≤ rk.length * (stmKeyMax + wireSlack) := by
    rcases hes with rfl | ⟨ks, hk, rfl⟩
    · simp
    · rw [List.map_map, List.map_map]
      have h1 := sum_map_le_mul ks (TxnOp.wireLen ∘ TxnOp.get ∘ keyOp) (stmKeyMax + wireSlack) (by
        intro k hk'
        simp only [Function.comp, wireLen_keyOp]
        have := hrk k (hr k ((hk.2 k).1 hk')); omega)
      have := mapKeys_length_le hk hr
      exact Nat.le_trans h1 (Nat.mul_le_mul_right _ this)
  unfold txnSizeOk txnWireLen
  simp only
  have hn' : rk.length + wk.length ≤ 2 ^ 8 := by omega
  rw [hN, hS] at hC hO hE
  have h3 : rk.length * (2 ^ 20 + 256) + (rk.length + wk.length) * (2 ^ 20 + 256) +
      wk.length * (2 * 2 ^ 20 + 256) ≤ (rk.length + wk.length) * (3 * 2 ^ 20 + 512) := by
    rw [Nat.add_mul (rk.length) (wk.length)]
    simp only [Nat.mul_add, Nat.add_mul]
    omega
  have h4 : (rk.length + wk.length) * (3 * 2 ^ 20 + 512) ≤ 2 ^ 8 * (3 * 2 ^ 20 + 512) :=
    Nat.mul_le_mul_right _ hn'
  omega

/-- **A read transaction's request fits** (`stm.fetch`'s gets of `ks`, at most `stmCallMax` keys
within `stmKeyMax`). -/
theorem fetchTxn_size {ks : List GoString} {gs : List (OpFull → OpFull)}
    (hf : ∀ k, (opGetModel k gs).key = k ∧ (opGetModel k gs).base.rangeEnd = [] ∧
      (opGetModel k gs).val = [])
    (hn : ks.length ≤ stmCallMax) (hk : ∀ k ∈ ks, k.length ≤ stmKeyMax) :
    txnSizeOk (readTxn (ks.map fun k => opGetModel k gs)) := by
  unfold txnSizeOk txnWireLen readTxn
  simp only [List.map_nil, List.sum_nil, Nat.zero_add, Nat.add_zero, List.map_map]
  have h1 := sum_map_le_mul ks (TxnOp.wireLen ∘ TxnOp.get ∘ fun k => opGetModel k gs)
    (stmKeyMax + wireSlack) (by
      intro k hk'
      obtain ⟨h1, h2, h3⟩ := hf k
      simp only [Function.comp, TxnOp.wireLen, opWireLen, h1, h2, h3, List.length_nil]
      have := hk k hk'; omega)
  have h2 : ks.length * (stmKeyMax + wireSlack) ≤ stmCallMax * (stmKeyMax + wireSlack) :=
    Nat.mul_le_mul_right _ hn
  have : stmCallMax * (stmKeyMax + wireSlack) ≤ 2 ^ 30 := by decide
  omega

section lemmas
open Iris.ProofMode
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [EM : EtcdModel GF]
variable [sem : go.Semantics]

/-- The STM's state keeps the attempt's sizes and its puts' leases. -/
theorem stmState_sizeOk (V : EtcdView GF) (lvl : w64) (pfx : GoString) (p : Loc) (st : STMSt) :
    stmState (GF := GF) V lvl pfx p st ⊢ stmState V lvl pfx p st ∗ ⌜STMStOk V.lease st⌝ := by
  unfold stmState
  iintro ⟨H1, H2, H3, H4, H5, H6, %Hsz⟩
  iframe
  ipureintro; exact ⟨Hsz, Hsz⟩

/-- **Any client** whose `KV` answers transactions (`isEtcdTxnKV`) is an STM's client, with callers
that own nothing of the current state. -/
theorem isEtcdSTMClient_of_txnKV (client : Loc) (pfx : GoString) (kv cctx : GoInterfaceOk)
    (ccs : context.ContextDesc (IProp GF)) :
    clientKVAddr client ↦□ GoInterface.ok kv ∗ isEtcdTxnKV kv pfx ∗ isEtcdReadTxnKV kv pfx ∗
      structFieldRef go_etcd_io.etcd.client.v3.Client go!"ctx" client ↦□ GoInterface.ok cctx ∗
      context.isContext cctx ccs ∗ metadata.outgoingCtxOkC cctx ⊢
    isEtcdSTMClient EtcdView.blind client pfx := by
  iintro ⟨#Hkv, #Htxn, #Hrtxn, #Hcf, #Hcc, #HccC⟩
  ihave #Htxn' := isEtcdTxnKVU_of_txnKV kv pfx $$ Htxn
  unfold isEtcdSTMClient
  iexists kv, cctx, ccs
  iframe #

/-- Their update: none. -/
theorem stmUpdate_blind (pfx : GoString) (lvl lo : w64) (Q : STMSt → Prop) :
    ⊢ stmUpdate (GF := GF) EtcdView.blind pfx lvl lo Q iprop(True) (fun _ _ _ _ => iprop(True)) := by
  unfold stmUpdate
  imodintro
  iintro %st -
  iapply etcdUpdate_blind

/-- A read added to the read set. -/
theorem readsAt_insert (pfx k : GoString) (rsMap : GMap GoString Loc)
    (reads : GMap GoString ReadM) (p : Loc) (e : ReadM) :
    readsAt (GF := GF) pfx rsMap reads ∗ readRespAt pfx k p e ⊢
      readsAt pfx (GMap.insert k p rsMap) (GMap.insert k e reads) := by
  unfold readsAt
  iintro ⟨⟨%Hdom, #Hall⟩, #Hr⟩
  isplitr
  · ipureintro
    intro k'
    by_cases h : k' = k
    · subst h; simp
    · rw [GMap.lookup_insert_ne _ _ (Ne.symm h), GMap.lookup_insert_ne _ _ (Ne.symm h)]
      exact Hdom k'
  imodintro
  iintro %k' %p' %e' %Hp %He
  by_cases h : k' = k
  · subst h
    rw [GMap.lookup_insert] at Hp He
    cases Hp; cases He
    iexact Hr
  · rw [GMap.lookup_insert_ne _ _ (Ne.symm h)] at Hp He
    iapply Hall $$ %k' %p' %e' %Hp %He

end lemmas

end concurrency
end EtcdGrove
end Perennial
